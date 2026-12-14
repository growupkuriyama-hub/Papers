import P13.BooleanBlockAutomaton
import P13.MCFGRun

/-! One enriched terminal for every physical input edge; its optional
block index is independent of the consumed symbol. Connect exact
block-counter paths to the existing MCFG run-annotation interface. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.MCFG

variable {A : Type*} {n : ℕ} (u : Fin n→PosWord A)

abbrev EdgeLetter (A : Type*) (n : ℕ) := A × Option (Fin n)

def decoratedEdge (p : BlockState u) (a : EdgeLetter A n) (q : BlockState u) : Prop :=
  BlockStep u p a.1 a.2 q

theorem block_run_to_decorated {p q : BlockState u} {w : List A} {idx : List (Fin n)}
    (h : BlockRun u p w idx q) :
    ∃ z : List (EdgeLetter A n), Path (decoratedEdge u) p z q ∧
      z.map Prod.fst=w ∧ z.filterMap Prod.snd=idx := by
  induction h with
  | nil p => exact ⟨[],.nil p,rfl,rfl⟩
  | @cons p q r a e w idx hE hP ih =>
    obtain ⟨z,hZ,hW,hT⟩ := ih
    refine ⟨(a,e)::z,.cons hE hZ,congrArg (a::·) hW,?_⟩
    cases e <;> simp [hT]

theorem decorated_to_block_run {p q : BlockState u} {z : List (EdgeLetter A n)}
    (h : Path (decoratedEdge u) p z q) :
    BlockRun u p (z.map Prod.fst) (z.filterMap Prod.snd) q := by
  induction h with
  | nil p => exact .nil p
  | @cons p r q a z hE hP ih =>
    rcases a with ⟨a,e⟩
    cases e <;> exact .cons hE ih

theorem decorated_paths_exact (b : Fin (n+1)) (w : List A) (idx : List (Fin n)) :
    (∃ last : Fin (n+1), ∃ z : List (EdgeLetter A n), Path (decoratedEdge u) (.boundary b) z (.boundary last) ∧
      z.map Prod.fst=w ∧ z.filterMap Prod.snd=idx) ↔ SortedFrom b.val idx ∧ w=catBlocks u idx := by
  rw [←block_runs_exact u b]
  constructor
  · rintro ⟨last,z,hP,rfl,rfl⟩
    exact ⟨last,decorated_to_block_run u hP⟩
  · rintro ⟨last,hP⟩
    exact ⟨last,block_run_to_decorated u hP⟩

end P13.BooleanComparison
