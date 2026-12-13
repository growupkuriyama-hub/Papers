import P13.SortedWitnessCost

/-! A finite implementation need not use every legal test. The
certified sample works for any selection containing its named tests
and its start, and emitting only passed tests and starts. -/
namespace P13.SortedLearning

universe u v w x z
variable {I : Type u} {O : I→Type v}
variable (M : Signature.{u,v,w,x} O)
variable (c : O M.root→O M.root)

structure Selection (K : Set (O M.root)) where
  start : Set (O M.root)
  rule : ∀ {r src dst}, M.Op r src dst → O dst → ((j : Fin r)→O (src j)) → Prop
  start_checked : ∀ a∈start, c a∈K
  rule_checked : ∀ {r src dst} (p : M.Op r src dst) a ys, rule p a ys →
    M.Test c K a (M.apply p ys)

namespace Selection

variable {M c} {K : Set (O M.root)} (Q : Selection M c K)

inductive Derives : {i : I} → O i → O i → Prop
  | node {n : ℕ} {src : Fin n→I} {dst : I} {p : M.Op n src dst}
      {a : O dst} {names values : (j : Fin n)→O (src j)}
      (legal : Q.rule p a names)
      (kids : ∀ j, Derives (names j) (values j)) :
      Derives a (M.apply p values)

def lang : Set (O M.root) := {w | ∃ x∈Q.start, Q.Derives x w}

theorem derives_sound {i : I} {a b : O i} (h : Q.Derives a b) :
    FromTests M c K a b := by
  induction h with
  | node legal kids ih => exact FromTests.node (Q.rule_checked _ _ _ legal) ih

theorem language_sound : Q.lang⊆TestLanguage M c K := by
  rintro w ⟨x,hX,hw⟩
  exact ⟨x,Q.start_checked x hX,Q.derives_sound hw⟩

end Selection

namespace Grammar

variable {M c} (G : Grammar.{u,v,w,x,z} M)
variable [DecidableEq (O M.root)]

theorem selected_characteristic (D : Names G) (P : FinitePresentation G)
    (hC : M.DataOK c G.lang) (hSub : M.Promise G.lang)
    (productive : ∀ i (X : G.Label i), ∃ w, G.Parses X w)
    (select : ∀ K : Set (O M.root), Selection M c K)
    (starts : ∀ K, (D.witnesses P c : Set (O M.root))⊆K → D.name G.start∈(select K).start)
    (rules : ∀ K, (D.witnesses P c : Set (O M.root))⊆K →
      ∀ i (X : G.Label i) (p : Production M G.Label i), p∈G.rules X →
      (select K).rule p.op (D.name X) (fun j => D.name (p.children j))) :
    P11.CharSample (fun K => (select K).lang) id G.lang (D.witnesses P c : Set (O M.root)) := by
  refine ⟨(D.witnesses P c).finite_toSet,witnesses_subset G D P c hC hSub productive,?_⟩
  intro K _ hW hK
  apply Set.Subset.antisymm ((select K).language_sound.trans (test_language_sound M hK hC hSub))
  have replay {i : I} {X : G.Label i} {w : O i} (h : G.Parses X w) :
      (select K).Derives (D.name X) w := by
    induction h with
    | node hp kids ih => exact Selection.Derives.node (rules K hW _ _ _ hp) ih
  intro w hw
  exact ⟨D.name G.start,starts K hW,replay hw⟩

end Grammar
end P13.SortedLearning
