import P13.CompletionLength
import P13.CompletionShortestParse

/-! Section 4: combine the normalization, actual height and whole-word
length arguments. The constants are independent of the grammar, the
pattern and the available number of substitutions above f. -/
namespace P13.Completion
open P11.FixedTyping P13.MCFG P13.TupleContext

variable {A S V N : Type*} [Semigroup S] [Semigroup V] {G : Grammar A N}
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S]
variable [DecidableEq V] [Fintype V] [Fintype N]

/-- The explicit bound is polynomial in n, rank, thickness and m
with A, S, V, the uniform power, and fan-out f fixed. Its only powers
have exponents depending on the fixed parameters. -/
noncomputable def multiCompletionBound (A S V : Type*) [Fintype A] [Fintype S] [Fintype V]
    (ρ f n rank thick m : ℕ) : ℕ :=
  let c := blockLength A (S×V)
  let D := c*ρ
  let H := n*(1+m*(Fintype.card V+1))^(2*f)
  m*(1+6*(3*Fintype.card A^c+1)*D)*H*thick*
    (1+rank*completionRecords A S V H thick D f)

/-- The several-hole direction of Theorem 2.4(i)→(iii) at the
positive ordered non-adjacent grammar interface. No assumption on
the slot tests is needed; adjacent slots are allowed. -/
theorem shortest_multi_completion_bound {start : N} (h : G.fan start=1)
    (plan : ShortPlan G) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* V)
    (good : G.Good) (thick f rank upper : ℕ) (hT : ThicknessLE G start thick)
    (hRank : ∀ X (r : Shape A N G.fan X), r∈G.rules X → r.rank≤rank)
    (hFan : ∀ X, G.fan X≤f) (hTwo : 2≤upper) (hUpper : f≤upper)
    (hSub : SubUpTo s (G.positiveLanguage start h) upper)
    (ρ : ℕ) (hρ : 0<ρ) (hs : Uniform s ρ) (ht : Uniform t ρ)
    {p : List (Atom A V)} {w : Word A}
    (hMin : Shortest t (G.positiveLanguage start h) p w) :
    w.length ≤ multiCompletionBound A S V ρ f (Fintype.card N) rank thick p.length := by
  let L := G.positiveLanguage start h
  have hSub2 : SubTwo L s := (subAt_two_iff s L).mp (hSub 2 (by decide) hTwo)
  obtain ⟨ps,hp,hShortest,hSame,hMarks,hOK⟩ := marked_shortest s t hSub2 hρ hs ht hMin
  have ht' : Shortest t L p (markedWord ps) := hShortest
  obtain ⟨tree,hWord,hHeight⟩ := shortest_parse_height h t p (markedWord ps) good f hFan ht'
  let H := Fintype.card N*(1+p.length*(Fintype.card V+1))^(2*f)
  let c := blockLength A (S×V)
  let D := c*ρ
  let C := completionRecords A S V H thick D f
  have hBound := completion_length_bound tree h plan ps s t D H thick f rank upper hHeight
    hT hRank hFan hTwo hUpper hSub (by simpa only [hp] using hShortest) hOK hWord
  rw [←hSame]
  exact hBound.trans (Nat.mul_le_mul_right (1+rank*C)
    (Nat.mul_le_mul_right thick (Nat.mul_le_mul_right H hMarks)))

/-- A uniform bound for every feasible pattern. The common numerical
power is chosen before either the grammar or any pattern. -/
theorem exists_multi_completion_bound (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* V) :
    ∃ ρ : ℕ, 0<ρ ∧ ∀ {G : Grammar A N} {start : N} (h : G.fan start=1)
    (_plan : ShortPlan G) (_good : G.Good) (thick f rank upper : ℕ),
    ThicknessLE G start thick →
    (∀ X (r : Shape A N G.fan X), r∈G.rules X → r.rank≤rank) →
    (∀ X, G.fan X≤f) → 2≤upper → f≤upper →
    SubUpTo s (G.positiveLanguage start h) upper →
    ∀ p : List (Atom A V),
    (∃ u ∈ G.positiveLanguage start h, Realizes t p u) →
    ∃ w ∈ G.positiveLanguage start h, Realizes t p w ∧
      w.length≤multiCompletionBound A S V ρ f (Fintype.card N) rank thick p.length := by
  classical
  obtain ⟨ρ,hρ,hs,ht⟩ := exists_uniform_joint s t
  refine ⟨ρ,hρ,?_⟩
  intro G start h plan good thick f rank upper hT hRank hFan hTwo hUpper hSub p hFeasible
  let L := G.positiveLanguage start h
  let feasible (n : ℕ) := ∃ w ∈ L, Realizes t p w ∧ w.length=n
  have hF : ∃ n, feasible n := by
    obtain ⟨u,hu,hr⟩ := hFeasible
    exact ⟨u.length,u,hu,hr,rfl⟩
  obtain ⟨w,hw,hr,hn⟩ := Nat.find_spec hF
  have hMin : Shortest t L p w := by
    refine ⟨?_,hw,hr,?_⟩
    · obtain ⟨tr,htr⟩ := hw
      exact htr ▸ (tr.eval (Fin.cast h.symm 0)).property
    · intro u _ hu hf
      rw [hn]
      exact Nat.find_min' hF ⟨u,hu,hf,rfl⟩
  exact ⟨w,hw,hr,shortest_multi_completion_bound h plan s t good thick f rank upper hT
    hRank hFan hTwo hUpper hSub ρ hρ hs ht hMin⟩

end P13.Completion
