import P10.MixedTower
import P10.QuotientEmbedding

namespace P10
namespace Quasigroup4

def mult (x y : Fin 4) : Fin 4 :=
  (![![0,1,3,2], ![1,2,0,3], ![3,0,2,1], ![2,3,1,0]] :
    Fin 4 → Fin 4 → Fin 4) x y

abbrev sig : Signature := ⟨Option (Fin 4),fun f => match f with | none => 2 | some _ => 0⟩

def alg : Algebra sig (Fin 4) :=
  ⟨fun f => match f with
    | none => fun v => mult (v 0) (v 1)
    | some x => fun _ => x⟩

theorem commutative : ∀ x y, mult x y = mult y x := by decide

theorem right_translation_injective :
    ∀ c : Fin 4, ∀ x y, mult x c = mult y c → x=y := by decide

theorem cancellative_total : (ObserverCongruence.total alg).Cancellative := by
  intro f i w x y _ he
  cases f with
  | some f => exact Fin.elim0 i
  | none =>
    have hi : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
    change Fin 2 at i
    rcases hi i with h | h <;> subst i
    · have hh : mult x (w 1) = mult y (w 1) := by
        simpa [alg, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using he
      exact right_translation_injective _ _ _ hh
    · have hh : mult (w 0) x = mult (w 0) y := by
        simpa [alg, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] using he
      exact right_translation_injective (w 0) _ _ (by simpa only [commutative (w 0)] using hh)

theorem all_congruences (e : ObserverCongruence alg) :
    (∀ x y, e.eqv.r x y ↔ x=y) ∨ (∀ x y, e.eqv.r x y) := by
  classical
  by_cases he : ∃ x y, e.eqv.r x y ∧ x ≠ y
  · right
    obtain ⟨x,y,hxy,hne⟩ := he
    have reduce : ∀ x y : Fin 4, x ≠ y → ∃ c d : Fin 4,
        mult (mult x c) d = 0 ∧ mult (mult y c) d = 1 := by decide
    have translate (x y c : Fin 4) (h : e.eqv.r x y) :
        e.eqv.r (mult x c) (mult y c) := by
      exact e.compatible none (![x,c] : Fin 2 → Fin 4) ![y,c] (by
        intro i
        have hi : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
        rcases hi i with h0 | h1
        · subst i; exact h
        · subst i; exact e.eqv.refl c)
    obtain ⟨c,d,hx,hy⟩ := reduce x y hne
    have h01 : e.eqv.r 0 1 := by
      rw [← hx,← hy]
      exact translate _ _ d (translate _ _ c hxy)
    have h12 : e.eqv.r 1 2 := translate _ _ 1 h01
    have h23 : e.eqv.r 2 3 := translate _ _ 3 h01
    have h02 := e.eqv.trans h01 h12
    have h03 := e.eqv.trans h02 h23
    have h0 (x : Fin 4) : e.eqv.r 0 x := by
      have hall : ∀ x : Fin 4, x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by decide
      rcases hall x with rfl | rfl | rfl | rfl
      · exact e.eqv.refl 0
      · exact h01
      · exact h02
      · exact h03
    exact fun u v => e.eqv.trans (e.eqv.symm (h0 u)) (h0 v)
  · left
    intro x y
    constructor
    · intro h
      by_cases hh : x=y
      · exact hh
      · exact False.elim (he ⟨x,y,h,hh⟩)
    · rintro rfl
      exact e.eqv.refl x

abbrev FourLeaves := Σ _ : Fin 2, Σ _ : Fin 2, PUnit

def pairPoly : LinearPolynomial sig (Fin 4) (Σ _ : Fin 2, PUnit) :=
  .fork (S := sig) (none : Option (Fin 4)) (fun _ => .hole)

def testPoly : LinearPolynomial sig (Fin 4) FourLeaves :=
  .fork (S := sig) (none : Option (Fin 4)) (fun _ => pairPoly)

def code (x : FourLeaves) : Fin 4 :=
  ⟨2*x.1.val+x.2.1.val,by have := x.1.isLt; have := x.2.1.isLt; omega⟩

def test (v : Fin 4 → Fin 4) : Fin 4 := mult (mult (v 0) (v 1)) (mult (v 2) (v 3))

theorem code_injective : Function.Injective code := by
  intro ⟨i,j,u⟩ ⟨i',j',u'⟩ h
  have he := congrArg Fin.val h
  change 2*i.val+j.val = 2*i'.val+j'.val at he
  have hI : i=i' := Fin.ext (by have := j.isLt; have := j'.isLt; omega)
  subst i'
  have hJ : j=j' := Fin.ext (by omega)
  subst j'
  cases u
  cases u'
  rfl

theorem testPoly_code (v : Fin 4 → Fin 4) :
    testPoly.value alg (fun k => v (code k)) = test v := rfl

def witness (j : Fin 4) : Fin 4 → Fin 4 :=
  (![![0,1,0,3], ![1,0,0,3], ![0,3,0,1], ![0,3,1,0]] :
    Fin 4 → Fin 4 → Fin 4) j

theorem witnesses :
    ∀ j : Fin 4, witness j j = 0 ∧ test (witness j) = test (fun _ => 0) ∧
      test (Function.update (witness j) j 1) ≠ test (Function.update (fun _ => 0) j 1) := by
  decide

theorem not_sequential_total : ¬ (ObserverCongruence.total alg).SequentialAbelian := by
  classical
  intro hs
  have hn : Fintype.card FourLeaves = 4 := by simp [FourLeaves,Fintype.card_sigma]
  obtain ⟨ord,hord⟩ := hs FourLeaves testPoly (fun _ => 0)
  let first := ord.symm ⟨0,by omega⟩
  let j := code first
  have ha (k : FourLeaves) : (ord k).val < 1 ↔ k = first := by
    constructor
    · intro h
      apply ord.injective
      apply Fin.ext
      simpa [first] using (show (ord k).val = 0 by omega)
    · rintro rfl
      simp [first]
  have hb (k : FourLeaves) : (ord k).val < 4 := by simpa [hn] using (ord k).isLt
  have hz (k : FourLeaves) : 1 ≤ (ord k).val ∧ (ord k).val < 4 ↔ k ≠ first := by
    exact ⟨fun h h' => (Nat.not_lt_of_ge h.1) ((ha k).mpr h'),
      fun h => ⟨Nat.le_of_not_gt (fun h' => h ((ha k).mp h')),hb k⟩⟩
  have hw (k : FourLeaves) : code k = j ↔ k=first :=
    ⟨fun he => code_injective he,fun h => congrArg code h⟩
  let z (k : FourLeaves) := Function.update (fun _ : Fin 4 => (0 : Fin 4)) j 1 (code k)
  have hz' (k : FourLeaves) : z k = if k=first then 1 else 0 := by
    simp [z,hw,Function.update_apply]
  have hl : (fun k : FourLeaves => if (ord k).val < 1 then (0 : Fin 4) else z k) =
      (fun _ => 0) := by
    funext k
    by_cases h : k=first <;> simp [ha,h,hz']
  have hr : (fun k : FourLeaves => if (ord k).val < 1 then (0 : Fin 4)
      else if (ord k).val < 4 then witness j (code k) else z k) =
      fun k => witness j (code k) := by
    funext k
    by_cases h : k=first
    · subst k
      simp [ha,j,(witnesses (code first)).1]
    · simp [ha,h,hb]
  have hm :
      (fun k : FourLeaves => if 1 ≤ (ord k).val ∧ (ord k).val < 4 then witness j (code k) else z k) =
        fun k => Function.update (witness j) j 1 (code k) := by
    funext k
    by_cases h : k=first <;> simp [hz,h,hz',hw,Function.update_apply]
  have he := hord 1 4 (fun _ => 0) (fun k => witness j (code k)) z
    (by decide) (by omega) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
  rw [hl,hr,hm] at he
  change testPoly.value alg (fun k => (fun _ : Fin 4 => (0 : Fin 4)) (code k)) = _ → _ at he
  simp only [z,testPoly_code] at he
  exact (witnesses j).2.2 ((he (witnesses j).2.1.symm).symm)

theorem not_sequentially_solvable (s j : Nat) : ¬ SequentialTower sig s (Fin 4) alg j := by
  intro tower
  refine tower.excludes_embedding s j ⟨0,1,by decide⟩ ?_
    ⟨⟨id,fun _ _ h => h,fun _ _ => rfl⟩⟩
  intro e h
  rcases all_congruences e with hid | hall
  · exact fun x y => (hid x y).mp
  · exact False.elim (not_sequential_total
      (ObserverCongruence.seqAbelian_of_same_relation
        (e' := ObserverCongruence.total alg) (fun x y => ⟨fun _ => trivial, fun _ => hall x y⟩) h))

theorem cancellation_le_five : CancellationBound alg 5 := by
  have hinj (f : sig.Symbol) (i : Fin (sig.arity f)) (w : Fin (sig.arity f) → Fin 4) :
      Function.Injective (fun x => alg.op f (Function.update w i x)) :=
    fun x y h => cancellative_total f i w x y trivial h
  have hr (f : sig.Symbol) : sig.arity f ≤ 2 := by cases f <;> simp [sig]
  exact injective_translations_cancellation alg 2 hr (by decide) hinj

end Quasigroup4

namespace NullSemigroup2

abbrev sig : Signature := ⟨Option Bool, fun f => match f with | none => 2 | some _ => 0⟩
def alg : Algebra sig Bool := ⟨fun f _ => f.getD false⟩

theorem linearAbelian (e : ObserverCongruence alg) : e.LinearAbelian := by
  intro H fH dH c U base v v' w w' hv hv' hw hw' he
  cases c with
  | param => rfl
  | fork => rfl
  | hole =>
    change (if PUnit.unit ∈ U then w PUnit.unit else v PUnit.unit) =
      (if PUnit.unit ∈ U then w' PUnit.unit else v PUnit.unit) at he
    change (if PUnit.unit ∈ U then w PUnit.unit else v' PUnit.unit) =
      (if PUnit.unit ∈ U then w' PUnit.unit else v' PUnit.unit)
    by_cases h : PUnit.unit ∈ U
    · simpa only [if_pos h] using he
    · simp only [if_neg h]

theorem no_nontrivial_cancellative_congruence (e : ObserverCongruence alg)
    (h : e.Cancellative) : ∀ x y, e.eqv.r x y → x=y := by
  intro x y he
  exact h none (0 : Fin 2) (fun _ => false) x y he rfl

end NullSemigroup2
end P10
