import P13.MCFGRun
import P13.CompletionWeight

/-! An epsilon-free linear-state NFA for letters and independently
tested positive slots. On the final letter of a slot, the NFA may
advance to the next atom, with a fresh type accumulator. -/
namespace P13.Completion
open P11.FixedTyping P13.MCFG

namespace SlotNFA

variable {A X Y : Type*}

/-- Stay in the current atom or consume its last letter. The latter
case is represented separately so a slot cannot accept an empty word. -/
inductive Finishes (stay : X → A → X → Prop) (last : X → A → Prop) : X → List A → Prop
  | last {x a} : last x a → Finishes stay last x [a]
  | next {x y a w} : stay x a y → Finishes stay last y w → Finishes stay last x (a::w)

def join (stay : X → A → X → Prop) (last : X → A → Prop) (tail : Y → A → Y → Prop)
    (enter : Y) : (X ⊕ Y) → A → (X ⊕ Y) → Prop
  | .inl x, a, .inl y => stay x a y
  | .inl x, a, .inr y => last x a ∧ y=enter
  | .inr x, a, .inr y => tail x a y
  | .inr _, _, .inl _ => False

section JoinRun
variable {stay : X → A → X → Prop} {last : X → A → Prop}
variable {tail : Y → A → Y → Prop} {enter : Y}

private theorem tail_lift {x y : Y} {w : List A} (h : Path tail x w y) :
    Path (join stay last tail enter) (.inr x) w (.inr y) := by
  induction h with
  | nil => exact .nil _
  | @cons _ r _ _ _ he _ ih => exact .cons (r:=Sum.inr r) he ih

private theorem path_from_tail {x : Y} {y : X ⊕ Y} {w : List A}
    (h : Path (join stay last tail enter) (.inr x) w y) :
    ∃ z, y=.inr z ∧ Path tail x w z := by
  induction w generalizing x with
  | nil => cases h; exact ⟨x,rfl,.nil _⟩
  | cons a w ih =>
    cases h with
    | @cons _ r _ _ _ he hp =>
      cases r with
      | inl r => exact False.elim he
      | inr r =>
        obtain ⟨z,rfl,hz⟩ := ih hp
        exact ⟨z,rfl,.cons he hz⟩

private theorem join_path {x : X} {y : Y} {w : List A} :
    Path (join stay last tail enter) (.inl x) w (.inr y) ↔
      ∃ u v, w=u++v ∧ Finishes stay last x u ∧ Path tail enter v y := by
  constructor
  · intro h
    induction w generalizing x with
    | nil => cases h
    | cons a w ih =>
      cases h with
      | @cons _ r _ _ _ he hp =>
        cases r with
        | inl r =>
          obtain ⟨u,v,rfl,hu,hv⟩ := ih hp
          exact ⟨a::u,v,rfl,.next he hu,hv⟩
        | inr r =>
          change last x a ∧ r=enter at he
          obtain ⟨he,rfl⟩ := he
          obtain ⟨z,hz,hv⟩ := path_from_tail hp
          cases hz
          exact ⟨[a],w,rfl,.last he,hv⟩
  · rintro ⟨u,v,rfl,hu,hv⟩
    induction hu with
    | last he => exact .cons (r:=Sum.inr enter) ⟨he,rfl⟩ (tail_lift hv)
    | @next _ r _ _ he _ ih => exact .cons (r:=Sum.inl r) he ih

end JoinRun

universe v
variable {V : Type v} [Semigroup V]

def State : List (Atom A V) → Type v
  | [] => PUnit
  | _ :: p => WithOne V ⊕ State p

private instance [Fintype V] : Fintype (WithOne V) := inferInstanceAs (Fintype (Option V))

instance [Fintype V] (p : List (Atom A V)) : Fintype (State p) := by
  induction p with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons a p ih =>
    change Fintype (WithOne V ⊕ State p)
    infer_instance

def start : (p : List (Atom A V)) → State p
  | [] => PUnit.unit
  | _ :: _ => .inl 1

def final : (p : List (Atom A V)) → State p
  | [] => PUnit.unit
  | _ :: p => .inr (final p)

def stay (t : PosWord A →ₙ* V) (b : Atom A V) (q : WithOne V) (a : A) (r : WithOne V) : Prop :=
  match b with
  | .letter _ => False
  | .slot _ => r=q*extendTyping t (FreeMonoid.of a)

def last (t : PosWord A →ₙ* V) (b : Atom A V) (q : WithOne V) (a : A) : Prop :=
  match b with
  | .letter c => q=1 ∧ a=c
  | .slot B => ∃ x∈B, q*extendTyping t (FreeMonoid.of a)=(x : WithOne V)

def edge (t : PosWord A →ₙ* V) :
    (p : List (Atom A V)) → State p → A → State p → Prop
  | [], _, _, _ => False
  | b::p, x, a, y => join (stay t b) (last t b) (edge t p) (start p) x a y

private theorem slot_run (t : PosWord A →ₙ* V) (B : Set V) (q : WithOne V) (w : List A) :
    Finishes (stay t (.slot B)) (last t (.slot B)) q w ↔
      w≠[] ∧ ∃ x∈B, q*extendTyping t (FreeMonoid.ofList w)=(x : WithOne V) := by
  induction w generalizing q with
  | nil =>
    constructor
    · intro h; cases h
    · exact fun h => (h.1 rfl).elim
  | cons a w ih =>
    have hmap : extendTyping t (FreeMonoid.ofList (a::w))=
        extendTyping t (FreeMonoid.of a)*extendTyping t (FreeMonoid.ofList w) :=
      by rw [FreeMonoid.ofList_cons,map_mul]
    constructor
    · intro h
      refine ⟨List.cons_ne_nil _ _,?_⟩
      cases h with
      | last he =>
        simpa only [FreeMonoid.ofList_singleton] using he
      | next he hh =>
        have hr := (ih _).mp hh
        change _ = q * extendTyping t (FreeMonoid.of a) at he
        rw [he,mul_assoc,←hmap] at hr
        exact hr.2
    · rintro ⟨_,h⟩
      cases w with
      | nil =>
        apply Finishes.last
        simpa only [FreeMonoid.ofList_singleton] using h
      | cons b w =>
        refine .next (y:=q*extendTyping t (FreeMonoid.of a)) rfl ((ih _).mpr ⟨List.cons_ne_nil _ _,?_⟩)
        rw [hmap,←mul_assoc] at h
        exact h

private theorem letter_run (t : PosWord A →ₙ* V) (c : A) (w : List A) :
    Finishes (stay t (.letter c)) (last t (.letter c)) 1 w ↔ w=[c] := by
  constructor
  · intro h
    cases h with
    | last he => exact congrArg (fun a => [a]) he.2
    | next he _ => exact False.elim he
  · rintro rfl
    exact .last ⟨rfl,rfl⟩

private theorem atom_slot (t : PosWord A →ₙ* V) (B : Set V) (u : List A) :
    Finishes (stay t (.slot B)) (last t (.slot B)) 1 u ↔
      passes t B (FreeMonoid.ofList u) := by
  rw [slot_run]
  constructor
  · rintro ⟨hne,x,hx,h⟩
    let z : PosWord A := ⟨FreeMonoid.ofList u,fun he => hne (congrArg FreeMonoid.toList he)⟩
    change 1*extendTyping t z.val=↑x at h
    rw [one_mul,extendTyping_pos] at h
    exact ⟨z,rfl,(WithOne.coe_inj.mp h).symm ▸ hx⟩
  · rintro ⟨z,hz,hB⟩
    refine ⟨?_,t z,hB,?_⟩
    · rintro rfl
      exact z.property hz
    · rw [←hz,one_mul,extendTyping_pos]

/-- The automaton's accepted words are exactly the positive-slot
realizations, with no use of the grammar or of the ambient typing. -/
theorem accepts_iff_realizes (t : PosWord A →ₙ* V) (p : List (Atom A V)) (w : Word A) :
    Path (edge t p) (start p) w.toList (final p) ↔ Realizes t p w := by
  induction p generalizing w with
  | nil =>
    constructor
    · intro h
      cases he : w.toList with
      | nil =>
        rw [←FreeMonoid.ofList_toList w,he]
        exact .nil
      | cons a as =>
        rw [he] at h
        cases h with
        | cons h _ => simp only [edge] at h
    · intro h; cases h; exact .nil _
  | cons b p ih =>
    change Path (join (stay t b) (last t b) (edge t p) (start p)) (.inl 1) w.toList (.inr (final p)) ↔ _
    rw [join_path]
    cases b with
    | letter a =>
      constructor
      · rintro ⟨u,v,he,hA,hP⟩
        have hh := (letter_run t a u).mp hA
        have hW : w=FreeMonoid.of a*FreeMonoid.ofList v := by
          simpa [hh] using congrArg FreeMonoid.ofList he
        rw [hW]
        exact .letter a ((ih (FreeMonoid.ofList v)).mp hP)
      · intro h
        cases h with
        | letter a h =>
          exact ⟨[a],_,rfl,(letter_run t a [a]).mpr rfl,(ih _).mpr h⟩
    | slot B =>
      constructor
      · rintro ⟨u,v,he,hA,hP⟩
        obtain ⟨z,hz,hB⟩ := (atom_slot t B u).mp hA
        have hW : w=z.val*FreeMonoid.ofList v := by
          rw [hz,←FreeMonoid.ofList_append,←he,FreeMonoid.ofList_toList]
        rw [hW]
        exact .slot B z hB ((ih (FreeMonoid.ofList v)).mp hP)
      · intro h
        cases h with
        | slot B z hB h =>
          exact ⟨z.val.toList,_,by simp only [FreeMonoid.toList_mul],
            (atom_slot t B _).mpr ⟨z,FreeMonoid.ofList_toList z.val |>.symm,hB⟩,(ih _).mpr h⟩

omit [Semigroup V] in
theorem card_state [Fintype V] (p : List (Atom A V)) :
    Fintype.card (State p) = 1+p.length*(Fintype.card V+1) := by
  induction p with
  | nil => simp [State,instFintypeState]
  | cons a p ih =>
    change Fintype.card (WithOne V ⊕ State p) = _
    rw [Fintype.card_sum,ih]
    have hh : Fintype.card (WithOne V)=Fintype.card V+1 := Fintype.card_option
    rw [hh,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end SlotNFA
end P13.Completion
