import P13.DeleteOutputType
import P11.TypedNullableCFG
import P11.GeneralCFG
import Mathlib.Data.Fintype.Prod

/-! Finite context-free closure for deleting a single completed
type: keep the whole typed BUNF table and filter its initial rows.
The empty derivation is not lost when the removed type is positive. -/
namespace P13.DeleteOutputType
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG FreeMonoid

variable {A N M : Type*} [Monoid M] [DecidableEq N] [DecidableEq A] [DecidableEq M] [Fintype M]
variable (R : RuleTable N A) (s : Word A→*M) (m : M)

def typedWithout : RuleTable (N×M) A where
  initial := R.initial ×ˢ (Finset.univ.filter (· ≠ m))
  empty := R.empty.image (fun X => (X,1))
  letter := R.letter.image (fun p => ((p.1,s (of p.2)),p.2))
  unit := (R.unit ×ˢ (Finset.univ : Finset M)).image (fun p => ((p.1.1,p.2),(p.1.2,p.2)))
  pair := (R.pair ×ˢ (Finset.univ : Finset (M×M))).image
    (fun p => ((p.1.1,p.2.1*p.2.2),(p.1.2.1,p.2.1),(p.1.2.2,p.2.2)))

theorem initial_iff (x : N×M) :
    x∈(typedWithout R s m).raw.initial ↔ x.1∈R.raw.initial ∧ x.2≠m := by
  simp [RuleTable.raw,typedWithout]

theorem empty_iff (x : N×M) :
    (typedWithout R s m).raw.empty x ↔ (R.raw.typed s).empty x := by
  rcases x with ⟨X,μ⟩
  simp [RuleTable.raw,NullableBinaryCFG.typed,typedWithout,Prod.mk.injEq,and_assoc,and_left_comm,eq_comm]

theorem leaf_iff (x : N×M) (a : A) :
    (typedWithout R s m).raw.terminal x a ↔ (R.raw.typed s).terminal x a := by
  rcases x with ⟨X,μ⟩
  simp only [RuleTable.raw,NullableBinaryCFG.typed,typedWithout,Finset.mem_image]
  constructor
  · rintro ⟨⟨Y,b⟩,hB,h⟩
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj h |>.imp (fun hh => Prod.mk.inj hh) id
    exact ⟨hB,rfl⟩
  · rintro ⟨hA,rfl⟩
    exact ⟨(X,a),hA,rfl⟩

theorem unit_iff (x y : N×M) :
    (typedWithout R s m).raw.single x y ↔ (R.raw.typed s).single x y := by
  rcases x with ⟨X,μ⟩
  rcases y with ⟨Y,ν⟩
  simp only [RuleTable.raw,NullableBinaryCFG.typed,typedWithout,Finset.mem_image,Finset.mem_product,
    Finset.mem_univ,and_true,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨P,Q⟩,w⟩,hP,⟨hX,hμ⟩,⟨hY,hν⟩⟩
    exact ⟨(show (P,Q)=(X,Y) from Prod.ext hX hY) ▸ hP,hμ.symm.trans hν⟩
  · rintro ⟨hP,rfl⟩
    exact ⟨((X,Y),μ),hP,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem fork_iff (x y z : N×M) :
    (typedWithout R s m).raw.pair x y z ↔ (R.raw.typed s).pair x y z := by
  rcases x with ⟨X,μ⟩
  rcases y with ⟨Y,ν⟩
  rcases z with ⟨Z,ξ⟩
  simp only [RuleTable.raw,NullableBinaryCFG.typed,typedWithout,Finset.mem_image,Finset.mem_product,
    Finset.mem_univ,and_true,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨P,Q,U⟩,⟨a,b⟩⟩,hP,⟨hX,hμ⟩,⟨hY,hν⟩,⟨hZ,hξ⟩⟩
    exact ⟨(show (P,Q,U)=(X,Y,Z) from Prod.ext hX (Prod.ext hY hZ)) ▸ hP,by rw [←hμ,hν,hξ]⟩
  · rintro ⟨hP,rfl⟩
    exact ⟨((X,Y,Z),(ν,ξ)),hP,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def forgetDeletion {x : N×M} (p : (typedWithout R s m).raw.Parse x) : (R.raw.typed s).Parse x :=
  match p with
  | .empty h => .empty ((empty_iff R s m _).mp h)
  | .leaf h => .leaf ((leaf_iff R s m _ _).mp h)
  | .unit h q => .unit ((unit_iff R s m _ _).mp h) (forgetDeletion q)
  | .fork h q r => .fork ((fork_iff R s m _ _ _).mp h) (forgetDeletion q) (forgetDeletion r)

theorem forget_yield {x : N×M} (p : (typedWithout R s m).raw.Parse x) :
    (forgetDeletion R s m p).yield=p.yield := by
  induction p <;> simp [forgetDeletion,Parse.yield, *]

def applyDeletion {x : N×M} (p : (R.raw.typed s).Parse x) : (typedWithout R s m).raw.Parse x :=
  match p with
  | .empty h => .empty ((empty_iff R s m _).mpr h)
  | .leaf h => .leaf ((leaf_iff R s m _ _).mpr h)
  | .unit h q => .unit ((unit_iff R s m _ _).mpr h) (applyDeletion q)
  | .fork h q r => .fork ((fork_iff R s m _ _ _).mpr h) (applyDeletion q) (applyDeletion r)

theorem applied_yield {x : N×M} (p : (R.raw.typed s).Parse x) :
    (applyDeletion R s m p).yield=p.yield := by
  induction p <;> simp [applyDeletion,Parse.yield, *]

theorem deleted_cfg_lang : (typedWithout R s m).raw.lang=deleted s R.raw.lang m := by
  ext w
  constructor
  · rintro ⟨x,hx,p,rfl⟩
    let q := forgetDeletion R s m p
    obtain ⟨hI,hM⟩ := (initial_iff R s m x).mp hx
    have hY := forget_yield R s m p
    refine ⟨⟨x.1,hI,q.eraseTypes,by rw [Parse.eraseTypes_yield,hY]⟩,?_⟩
    change s (ofList p.yield)≠m
    rw [←hY,q.yield_type]
    exact hM
  · rintro ⟨⟨X,hX,p,rfl⟩,hm⟩
    let x := (X,s (ofList p.yield))
    let q := p.annotate (s:=s)
    exact ⟨x,(initial_iff R s m x).mpr ⟨hX,hm⟩,applyDeletion R s m q,
      by rw [applied_yield,Parse.annotate_yield]⟩

end P13.DeleteOutputType
