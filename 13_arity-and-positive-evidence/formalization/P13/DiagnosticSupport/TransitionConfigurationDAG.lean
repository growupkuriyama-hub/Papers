import P13.DiagnosticSupport.TransitionConfigurationTable
import P13.DiagnosticSupport.TransitionDagReductionOutput

/-! The configuration graph itself is acyclic because successful
phase switches strictly increase the control phase and every other
internal transition strictly decreases the countdown. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Config

open Relation
variable {Q A : Type*}

def rank (B : ℕ) : Vertex Q A B → ℕ
  | none => 3*(B+1)+1
  | some none => 0
  | some (some (phase,_,_,fuel)) => 1+phase.val*(B+1)+(B-fuel.val)

theorem edge_increases {d : Q → A → Q} {B : ℕ} {p q : Vertex Q A B}
    (h : Edge d B p q) : rank B p < rank B q := by
  cases h with
  | begin => simp [rank,start,running,full]
  | @read i t cur f g a hg =>
    have hf := f.isLt
    have hg' := g.isLt
    simp only [rank,running]
    omega
  | @first t f =>
    have hf := f.isLt
    change 1+0*(B+1)+(B-f.val)<1+1*(B+1)+(B-B)
    omega
  | @second t f =>
    have hf := f.isLt
    change 1+1*(B+1)+(B-f.val)<1+2*(B+1)+(B-B)
    omega
  | @third t f =>
    change 1+2*(B+1)+(B-f.val)<3*(B+1)+1
    omega

theorem edge_acyclic (d : Q → A → Q) (B : ℕ) (x : Vertex Q A B) :
    ¬ TransGen (Edge d B) x x := by
  have key {x y : Vertex Q A B} (h : TransGen (Edge d B) x y) : rank B x < rank B y := by
    induction h with
    | single h => exact edge_increases h
    | tail _ h ih => exact ih.trans (edge_increases h)
  exact fun h => (Nat.lt_irrefl _) (key h)

variable [DecidableEq Q] [DecidableEq A]

theorem enabled_acyclic (d : Q → A → Q) (L : List A) (hL : ∀ a, a ∈ L) (B : ℕ)
    (x : Vertex Q A B) : ¬ TransGen (fun p q => enabled d L p q=true) x x := by
  intro h
  exact edge_acyclic d B x (h.mono (fun p q he => (enabled_iff d L hL p q).mp he))

theorem condition_iff_dag_nonreach {n m : ℕ} (d : Fin n → Fin m → Fin n)
    (L : List (Fin m)) (hL : ∀ a, a ∈ L) (hn : 0 < n) (K : MinimalIdeal (Generated d)) :
    FibreCondition K (Generated.typing d) ↔
      ¬ ReflTransGen (fun p q : Vertex _ _ (n^2-1) => enabled d L p q=true) start accept := by
  classical
  have e : (ReflTransGen (fun p q : Vertex _ _ (n^2-1) => enabled d L p q=true) start accept) ↔
      ¬ FibreCondition K (Generated.typing d) := by
    have h := (accepts_iff_stream d (n^2-1)).trans (verifies_failure d K hn)
    refine ⟨fun p => h.mp (p.mono (fun x y e => (enabled_iff d L hL x y).mp e)),?_⟩
    exact fun p => (h.mpr p).mono (fun x y e => (enabled_iff d L hL x y).mpr e)
  exact not_not.symm.trans (not_congr e.symm)

end P11.FixedTyping.LabelledGraph.Stream.Config
