import P13.TupleRuleTests

/-! Completeness of the finite search for any sparse passing
test whose individual words lie in the chosen bounded language.
The data length controls uncapped rank, not the target presentation. -/
namespace P13.MCFG.TupleLearning.Candidates
open P11.FixedTyping P13.TupleContext

variable {A S : Type*} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S]
variable {f r : ℕ} {src : Fin r→Fin f} {dst : Fin f}

theorem reduced_pass_enumerated
    (s : PosWord A →ₙ* S) (K B : Finset (Word A)) (bounded : Set (Word A))
    (c : Word A→Word A) (keep : ∀ w,(c w).length=w.length) (l : ℕ)
    (hK : ∀ w∈K,w.length≤l) (hB : ∀ w∈bounded, w.length≤l → w∈B)
    (p : Operation A r src dst) (E : TupleContext A (dst.val+1))
    (x : Objects A f dst) (ys : ∀ j, Objects A f (src j))
    (legal : (∀ i (a : A), Sum.inl a∉p.val.body i) ∨ (∀ i,(p.val.body i).length≤1))
    (hE : E.left∈bounded ∧ (∀ i, (E.gaps i).val∈bounded) ∧ E.right∈bounded)
    (hX : ∀ i, (x i).val∈bounded) (hY : ∀ j i,(ys j i).val∈bounded)
    (_ : type s x=type s (p.val.eval ys))
    (_ : c (E.fill x)∈K) (_ : c (E.fill (p.val.eval ys))∈K) :
    r≤l ∧ p.val.body∈TemplateEnumeration.goodRowTable (max 1 (f*r)) ∧
      (x,ys)∈namesTable B s c K p := by
  rename_i ht hx hy
  obtain ⟨hr,hL,hR,hG,hLen,hIn,hOut⟩ :=
    candidate_budget p ys E x c keep (K : Set (Word A)) hK hx hy
  refine ⟨hr,?_,(names_exact B s c K p x ys).mpr ⟨fun i => hB _ (hX i) (hLen i),
    fun j i => hB _ (hY j i) (hIn j i),ht,E,hB _ hE.1 hL,
    fun i => hB _ (hE.2.1 i) (hG i),hB _ hE.2.2 hR,hx,hy⟩⟩
  apply TemplateEnumeration.goodRowTable_complete _ p
  intro i
  rcases legal with hs|hl
  · have h := TemplateEnumeration.sparse_row_length p.val hs i
    have hSum : (∑ j : Fin r, ((src j).val+1))≤(∑ _ : Fin r, f) :=
      Finset.sum_le_sum (fun j _ => (src j).isLt)
    have hn : (∑ j : Fin r, ((src j).val+1))≤r*f := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hSum
    exact h.trans (hn.trans ((Nat.mul_comm r f).le.trans (le_max_right ..)))
  · exact (hl i).trans (le_max_left ..)

end P13.MCFG.TupleLearning.Candidates
