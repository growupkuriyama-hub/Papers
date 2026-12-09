import P11.AlignedBlockEnds
import P11.PositiveTyping
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-! Restrict the operational transducer to its finite state carrier.
The slice grammar is positive, even though deletion and partial
blocks can give silent internal transitions. -/

namespace P11.FixedTyping.AlignedBlocks

open LetterTransducer FreeMonoid

variable {A N S : Type*}

def Live (D : ℕ) (pre tail : List A) : Phase A → Prop
  | .prefix r => r ≠ [] ∧ r <:+ pre
  | .body b => b.length<D
  | .suffix r => r.length<tail.length ∧ r <:+ tail

abbrev State (D : ℕ) (pre tail : List A) := {s : Phase A // Live D pre tail s}

instance [Finite A] {D : ℕ} : Finite (Block A D) := by
  classical
  letI := Fintype.ofFinite A
  exact inferInstanceAs (Finite (List.Vector A D))

private def stateCode [DecidableEq A] {D : ℕ} {pre tail : List A}
    (s : State D pre tail) :
    Sum (↑pre.tails.toFinset) (Sum (Σ k : Fin D, List.Vector A k) (↑tail.tails.toFinset)) := by
  rcases s with ⟨state,h⟩
  cases state with
  | «prefix» r =>
    exact .inl ⟨r,List.mem_toFinset.mpr ((List.mem_tails _ _).mpr h.2)⟩
  | body b => exact .inr (.inl ⟨⟨b.length,h⟩,⟨b,rfl⟩⟩)
  | suffix r =>
    exact .inr (.inr ⟨r,List.mem_toFinset.mpr ((List.mem_tails _ _).mpr h.2)⟩)

private theorem stateCode_injective [DecidableEq A] {D : ℕ} {pre tail : List A} :
    Function.Injective (stateCode (D:=D) (pre:=pre) (tail:=tail)) := by
  let decode : Sum (↑pre.tails.toFinset)
      (Sum (Σ k : Fin D, List.Vector A k) (↑tail.tails.toFinset)) → Phase A
    | .inl p => .prefix p.val
    | .inr (.inl b) => .body b.2.val
    | .inr (.inr q) => .suffix q.val
  intro x y h
  apply Subtype.ext
  have hd (s : State D pre tail) : decode (stateCode s) = s.val := by
    rcases s with ⟨s,hs⟩
    cases s <;> rfl
  simpa only [hd] using congrArg decode h

instance [Finite A] {D : ℕ} {pre tail : List A} :
    Finite (State D pre tail) := by
  classical
  letI := Fintype.ofFinite A
  exact Finite.of_injective _ stateCode_injective

/-- A fixed-width slicer has a fixed state bound. The empty buffer
is the width-zero summand (including for a one-letter block). -/
theorem state_card_bound [Fintype A] (D : ℕ) (pre tail : List A)
    [Fintype (State D pre tail)] :
    Fintype.card (State D pre tail) ≤
      pre.length+1 + (∑ i : Fin D, Fintype.card A^i.val) + (tail.length+1) := by
  classical
  have h := Fintype.card_le_of_injective _ (stateCode_injective (D:=D) (pre:=pre) (tail:=tail))
  have hc (i : Fin D) : Fintype.card (List.Vector A i.val)=Fintype.card A^i.val := by
    rw [Fintype.card_congr (Equiv.vectorEquivFin A i.val),Fintype.card_fun,Fintype.card_fin]
  simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_sigma,hc] at h
  have hp := List.toFinset_card_le pre.tails
  have ht := List.toFinset_card_le tail.tails
  rw [List.length_tails] at hp ht
  exact h.trans (by omega)

theorem step_live {D : ℕ} {pre tail : List A} {p q : Phase A} {a : A} {o}
    (hD : 0<D) (hs : Step D tail p a o q) (hp : Live D pre tail p) :
    Live D pre tail q := by
  cases hs with
  | prefixMore a b rem =>
    exact ⟨by simp,(List.suffix_cons a (b::rem)).trans hp.2⟩
  | prefixLast => exact hD
  | load b a h => exact h
  | complete => exact hD
  | switch a rem h =>
    change rem.length < tail.length ∧ rem <:+ tail
    rw [h]
    exact ⟨by simp,List.suffix_cons a rem⟩
  | erase a rem =>
    exact ⟨(by simp : rem.length < (a::rem).length).trans hp.1,
      (List.suffix_cons a rem).trans hp.2⟩

theorem start_live (D : ℕ) (pre tail : List A) (hD : 0<D) : Live D pre tail (start pre) := by
  cases pre <;> simp [start,Live,hD]

theorem stop_live (D : ℕ) (pre tail : List A) (hD : 0<D) : Live D pre tail (stop tail) := by
  cases tail <;> simp [stop,Live,hD]

def transducer (D : ℕ) (pre tail : List A) :
    LetterTransducer (State D pre tail) A (Block A D) where
  step p a o q := Step D tail p.val a o q.val
  initial := {s | s.val=start pre}
  final := {s | s.val=stop tail}

variable {D : ℕ} {pre tail : List A}

theorem forget_run {p q : State D pre tail} {w : List A} {out : List (Block A D)}
    (h : (transducer D pre tail).Run p w out q) :
    Runs pre tail D p.val w out q.val := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

theorem restore_run (hD : 0<D) {p q : Phase A} {w : List A} {out : List (Block A D)}
    (h : Runs pre tail D p w out q) (hp : Live D pre tail p) :
    ∃ hq : Live D pre tail q,
      (transducer D pre tail).Run ⟨p,hp⟩ w out ⟨q,hq⟩ := by
  induction h with
  | nil => exact ⟨hp,.nil _⟩
  | @cons src mid dst a o xs ys hs _ ih =>
    have hm := step_live hD hs hp
    obtain ⟨hq,hr⟩ := ih hm
    refine ⟨hq,Run.cons (m:=⟨mid,hm⟩) ?_ hr⟩
    exact hs

def sliceGrammar (G : BinaryCFG N A) (D : ℕ) (pre tail : List A) :
    BinaryCFG (Cell N (State D pre tail)) (Block A D) :=
  Product.grammar G (transducer D pre tail)

theorem slice_language (G : BinaryCFG N A) (hD : 0<D) (out : List (Block A D)) :
    ofList out ∈ (sliceGrammar G D pre tail).lang ↔
      out ≠ [] ∧ ofList (pre++expand out++tail) ∈ G.lang := by
  rw [sliceGrammar,Product.lang_iff]
  constructor
  · rintro ⟨hn,X,hX,s,hs,t,ht,p,hr⟩
    have h := forget_run hr
    change s.val=start pre at hs
    change t.val=stop tail at ht
    rw [hs,ht] at h
    have he := (accepting_iff hD _ _).mp h
    exact ⟨hn,X,hX,p,congrArg ofList he⟩
  · rintro ⟨hn,X,hX,p,hp⟩
    have hr := (accepting_iff hD _ out).mpr (ofList.injective hp)
    obtain ⟨ht,hr'⟩ := restore_run hD hr (start_live D pre tail hD)
    exact ⟨hn,X,hX,⟨_,start_live D pre tail hD⟩,rfl,⟨_,ht⟩,rfl,p,hr'⟩

/-- Literal expansion is an injective monoid hom for positive width. -/
def expandHom (A : Type*) (D : ℕ) : FreeMonoid (Block A D) →* FreeMonoid A where
  toFun w := ofList (expand w.toList)
  map_one' := rfl
  map_mul' x y := by change ofList (expand (x.toList++y.toList)) = _
                     rw [expand_append,ofList_append]

theorem expandHom_injective (hD : 0<D) : Function.Injective (expandHom A D) := by
  intro x y h
  exact toList.injective (expand_injective hD (ofList.injective h))

variable (G : BinaryCFG N A)
variable [Semigroup S]
variable (s : PosWord A →ₙ* S)

/-- Type each token by the type of its literal length-D spelling. -/
def sliceTyping (hD : 0<D) : PosWord (Block A D) →ₙ* S where
  toFun w := s ⟨expandHom A D w.val,fun h => w.property (expandHom_injective hD h)⟩
  map_mul' _ _ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (map_mul (expandHom A D) _ _)

theorem slice_substitutable (hD : 0<D) (hsub : PositiveWordSubst G.lang s) :
    PositiveWordSubst (sliceGrammar G D pre tail).lang (sliceTyping s hD) := by
  let ex := expandHom A D
  have hex {w : FreeMonoid (Block A D)} (hn : w≠1) :
      w ∈ (sliceGrammar G D pre tail).lang ↔ ofList pre*ex w*ofList tail ∈ G.lang := by
    have h' := slice_language (pre:=pre) (tail:=tail) G hD w.toList
    rw [ofList_toList] at h'
    have hnon : w.toList ≠ [] := fun h => hn (by simpa using congrArg ofList h)
    exact h'.trans (and_iff_right hnon)
  intro x y ht hw
  have hne (l r : FreeMonoid (Block A D)) (z : PosWord (Block A D)) :
      l*z.val*r ≠ 1 := by
    intro h
    have he := congrArg FreeMonoid.length h
    simp only [length_mul,length_one] at he
    exact z.property (length_eq_zero.mp (by omega))
  obtain ⟨l,r,hx,hy⟩ := hw
  have main := hsub ht ⟨ofList pre*ex l,ex r*ofList tail,
    by simpa only [map_mul,mul_assoc] using (hex (hne l r x)).mp hx,
    by simpa only [map_mul,mul_assoc] using (hex (hne l r y)).mp hy⟩
  intro l' r'
  rw [hex (hne l' r' x),hex (hne l' r' y)]
  simpa only [map_mul,mul_assoc] using main (ofList pre*ex l') (ex r'*ofList tail)

end P11.FixedTyping.AlignedBlocks
