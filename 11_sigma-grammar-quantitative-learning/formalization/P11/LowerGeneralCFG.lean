import P11.GeneralCFG
import P11.LowerEvidenceWitness
import Mathlib.Data.List.Forall2

/-! Embed the literal witnesses into the arbitrary-list CFG model on a
finite label type. The old label of every RHS child stays within the
chosen depth range. This is necessary for the binary representative
lower bound, not just for counting the witness rules. -/

namespace P11.FixedTyping.LowerWitnessGrammar

open FreeMonoid

variable {A : Type*}

abbrev Bounded (n : ℕ) := Bool × Fin (n+1)

def unbound {n : ℕ} : Bounded n → NT
  | (false, i) => .all i.val
  | (true, i) => .required i.val

def cap (n : ℕ) : NT → Bounded n
  | .all i => (false, ⟨min i n, by omega⟩)
  | .required i => (true, ⟨min i n, by omega⟩)

theorem unbound_cap {n : ℕ} {X : NT} (hx : X.depth ≤ n) : unbound (cap n X) = X := by
  cases X <;> simp_all [cap, unbound, NT.depth, min_eq_left]

theorem cap_unbound {n : ℕ} (X : Bounded n) : cap n (unbound X) = X := by
  rcases X with ⟨_ | _, ⟨i, hi⟩⟩ <;>
    simp [cap, unbound, min_eq_left (show i ≤ n by omega)]

private theorem supported {a b xi : FreeMonoid A} {n : ℕ} {r : LitRule A}
    (hr : r ∈ table a b xi n) : r.head.depth ≤ n ∧ ∀ X ∈ r.children, X.depth ≤ n := by
  classical
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
  have h := mem_keys.mp hk
  cases k <;> simp [rule, NT.depth, Key.legal] at * <;> omega

def LitRule.spell (r : LitRule A) (n : ℕ) : List (A ⊕ Bounded n) :=
  r.pre.toList.map .inl ++ r.children.map (fun X => .inr (cap n X)) ++ r.post.toList.map .inl

noncomputable def general (a b xi : FreeMonoid A) (n : ℕ) (start : NT) :
    GeneralCFG (Bounded n) A := by
  classical
  exact ⟨{cap n start}, (table a b xi n).image (fun r => (cap n r.head, r.spell n))⟩

private theorem general_rule {a b xi : FreeMonoid A} {n : ℕ} {start : NT} {r : LitRule A}
    (hr : r ∈ table a b xi n) :
    (cap n r.head, r.spell n) ∈ (general a b xi n start).rules := by
  classical
  exact Finset.mem_image.mpr ⟨r, hr, rfl⟩

private theorem literal_parse (G : GeneralCFG (Bounded n) A) (w : List A) :
    G.Parse (w.map .inl) w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .letter ih

private theorem children_parse (G : GeneralCFG (Bounded n) A) (cs : List NT)
    (f : Fin cs.length → FreeMonoid A)
    (hf : ∀ i : Fin cs.length, G.Parse [.inr (cap n cs[i])] (f i).toList) :
    G.Parse (cs.map fun X => .inr (cap n X)) ((List.ofFn f).prod).toList := by
  induction cs with
  | nil => simpa using (GeneralCFG.Parse.nil : G.Parse [] [])
  | cons X cs ih =>
    have p := hf ⟨0, by simp⟩
    have q := ih (fun i => f i.succ) (fun i => hf i.succ)
    simpa [List.ofFn_succ] using p.append q

private theorem general_encode {a b xi : FreeMonoid A} {n : ℕ} {start X : NT}
    {w : FreeMonoid A} (h : Derives (table a b xi n) X w) :
    (general a b xi n start).Parse [.inr (cap n X)] w.toList := by
  induction h with
  | step r hr f _ ih =>
    have hrhs := ((literal_parse (general a b xi n start) r.pre.toList).append
      (children_parse _ r.children f ih)).append (literal_parse _ r.post.toList)
    have p := GeneralCFG.Parse.step (general_rule (start := start) hr) hrhs .nil
    simpa [FreeMonoid.toList_mul, List.append_assoc] using p

/-- A list is evaluated by choosing one yield at each child and
keeping every literal letter. The split at either end of the child
list is recovered from the relation, not guessed from the yield. -/
private def Slot (T : Finset (LitRule A)) {n : ℕ} (s : A ⊕ Bounded n)
    (w : FreeMonoid A) : Prop :=
  match s with
  | .inl a => w = of a
  | .inr X => Derives T (unbound X) w

private def Eval (T : Finset (LitRule A)) {n : ℕ} (xs : List (A ⊕ Bounded n))
    (w : FreeMonoid A) : Prop :=
  ∃ vs, List.Forall₂ (Slot T) xs vs ∧ vs.prod = w

private theorem forall₂_split {α β : Type*} {R : α → β → Prop}
    {xs ys : List α} {ws : List β} (h : List.Forall₂ R (xs ++ ys) ws) :
    ∃ u v, List.Forall₂ R xs u ∧ List.Forall₂ R ys v ∧ u ++ v = ws := by
  induction xs generalizing ws with
  | nil => exact ⟨[], ws, .nil, h, rfl⟩
  | cons x xs ih =>
    cases h with
    | cons hx h =>
      obtain ⟨u,v,hu,hv,rfl⟩ := ih h
      exact ⟨_ :: u, v, .cons hx hu, hv, rfl⟩

private theorem eval_split {T : Finset (LitRule A)} {n : ℕ} {xs ys : List (A ⊕ Bounded n)}
    {w : FreeMonoid A} (h : Eval T (xs ++ ys) w) :
    ∃ u v, Eval T xs u ∧ Eval T ys v ∧ u*v=w := by
  obtain ⟨ws, hs, hw⟩ := h
  obtain ⟨u, v, hu, hv, rfl⟩ := forall₂_split hs
  exact ⟨u.prod, v.prod, ⟨u,hu,rfl⟩, ⟨v,hv,rfl⟩, by simpa using hw⟩

private theorem eval_literal {T : Finset (LitRule A)} {n : ℕ} {xs : List A} {w : FreeMonoid A}
    (h : Eval T (n := n) (xs.map .inl) w) : w = ofList xs := by
  induction xs generalizing w with
  | nil =>
    obtain ⟨_, h, rfl⟩ := h
    cases h
    rfl
  | cons a xs ih =>
    obtain ⟨_, h, rfl⟩ := h
    cases h with
    | cons ha ht =>
      have h := ih ⟨_, ht, rfl⟩
      simp [Slot] at ha
      simp [ha, h]

private theorem eval_children {T : Finset (LitRule A)} {n : ℕ} {cs : List NT}
    {w : FreeMonoid A} (h : Eval T (cs.map (fun X => .inr (cap n X))) w)
    (hc : ∀ X ∈ cs, X.depth ≤ n) :
    ∃ f : Fin cs.length → FreeMonoid A, (List.ofFn f).prod = w ∧
      ∀ i : Fin cs.length, Derives T cs[i] (f i) := by
  obtain ⟨vs, hv, hw⟩ := h
  have hl : cs.length = vs.length := by simpa using hv.length_eq
  let f : Fin cs.length → FreeMonoid A := fun i => vs[i.cast hl]
  refine ⟨f, ?_, ?_⟩
  · have he : List.ofFn f = vs := by
      apply List.ext_getElem
      · simpa using hl
      · intro i hi hj
        simp [f]
    rw [he, hw]
  · intro i
    have hi : i.val < (cs.map fun X => Sum.inr (α := A) (cap n X)).length := by
      rw [List.length_map]
      exact i.isLt
    have he := hv.get (i := i.val) hi (i.cast hl).isLt
    simp only [List.get_eq_getElem, List.getElem_map, Slot] at he
    have hcap : unbound (cap n cs[i.val]) = cs[i.val] := unbound_cap (hc _ (List.getElem_mem i.isLt))
    rw [hcap] at he
    exact he

set_option maxHeartbeats 800000 in
private theorem general_decode_list {a b xi : FreeMonoid A} {n : ℕ} {start : NT}
    {xs : List (A ⊕ Bounded n)} {w : List A} (p : (general a b xi n start).Parse xs w) :
    Eval (table a b xi n) xs (ofList w) := by
  classical
  induction p with
  | nil => exact ⟨[], .nil, rfl⟩
  | @letter a' rs v _ ih =>
    obtain ⟨vs, hv, he⟩ := ih
    exact ⟨of a' :: vs, .cons rfl hv, by simp [he]⟩
  | @step X rhs rs u v hr _ _ ihu ihv =>
    obtain ⟨r, hmem, he⟩ := Finset.mem_image.mp hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨bc,z,hbc,hz,he⟩ := eval_split ihu
    obtain ⟨x,y,hx,hy,hxy⟩ := eval_split hbc
    obtain ⟨f,hf,hd⟩ := eval_children hy (supported hmem).2
    obtain ⟨vs,hvs,hev⟩ := ihv
    have dx := eval_literal hx
    have dz := eval_literal hz
    simp only [ofList_toList] at dx dz
    have hp : Derives (table a b xi n) r.head (ofList u) := by
      rw [← he, ← hxy, dx, dz, ← hf]
      exact .step r hmem f hd
    refine ⟨ofList u :: vs, .cons ?_ hvs, by simp [hev]⟩
    simpa [Slot, unbound_cap (supported hmem).1] using hp

private theorem general_decode {a b xi : FreeMonoid A} {n : ℕ} {start : NT}
    {X : Bounded n} {w : List A} (p : (general a b xi n start).Parse [.inr X] w) :
    Derives (table a b xi n) (unbound X) (ofList w) := by
  obtain ⟨vs,hv,he⟩ := general_decode_list p
  cases hv with
  | cons h ht =>
    cases ht
    simpa [← he, Slot] using h

theorem general_lang (a b xi : FreeMonoid A) (n : ℕ) (start : NT) (hs : start.depth ≤ n) :
    (general a b xi n start).lang = lang a b xi n start := by
  ext w
  constructor
  · rintro ⟨X,hX,u,p,rfl⟩
    have he : X = cap n start := Finset.mem_singleton.mp hX
    subst X
    simpa only [unbound_cap hs] using general_decode p
  · intro h
    exact ⟨cap n start, Finset.mem_singleton_self _, w.toList, general_encode h, ofList_toList w⟩

theorem general_thickness {a b xi : FreeMonoid A} (h : a.length = b.length) (n : ℕ) (start : NT) :
    (general a b xi n start).HasShort ((2*n+1)*LowerCodeWords.width a xi) := by
  intro X w p
  obtain ⟨v,hv,hl⟩ := thickness_bound h (general_decode p)
  exact ⟨v.toList, by simpa only [cap_unbound] using general_encode (start := start) hv, hl⟩

theorem general_size (a b xi : FreeMonoid A) (n : ℕ) (start : NT) :
    (general a b xi n start).presentationSize ≤ presentationSize a b xi n := by
  classical
  unfold GeneralCFG.presentationSize presentationSize
  change (∑ x ∈ (table a b xi n).image (fun r => (cap n r.head, r.spell n)), (x.2.length+1)) ≤ _
  have hh (r : LitRule A) : (r.spell n).length + 1 = ruleCost r := by
    simp [LitRule.spell, ruleCost, FreeMonoid.length]; omega
  calc
    _ ≤ ∑ r ∈ table a b xi n, ((r.spell n).length+1) :=
      Finset.sum_image_le_of_nonneg
        (g := fun r : LitRule A => (cap n r.head, r.spell n))
        (f := fun r : Bounded n × List (A ⊕ Bounded n) => r.2.length+1)
        (fun _ _ => Nat.zero_le _)
    _ = _ := Finset.sum_congr rfl (fun r _ => hh r)

end P11.FixedTyping.LowerWitnessGrammar
