import P13.CompletionActualRecords

/-! The checked actual postorder levels now inject into the finite
set of residue records. This is the per-unmarked-subtree bound
in the proof following Lemma 4.5. -/
namespace P13.Completion
open P11.FixedTyping P13.MCFG P13.MCFG.Record P13.MCFG.TreeFrame P13.TupleContext

variable {A S T N : Type*} [Semigroup S] [Semigroup T] {G : Grammar A N}

private theorem weight_start {start : N} (tree : Tree G start) (h : G.fan start=1) :
    tree.weight=(tree.eval (Fin.cast h.symm 0)).val.length := by
  change (List.ofFn fun i => (tree.eval i).val.length).sum=_
  rw [List.sum_ofFn]
  have same (q : Fin (G.fan start)) : q=Fin.cast h.symm 0 := by
    apply Fin.ext
    have hn : q.val<1 := q.isLt.trans_le h.le
    change q.val=0
    omega
  have he := Finset.sum_congr rfl (fun q (_ : q∈Finset.univ) =>
    congrArg (fun j => (tree.eval j).val.length) (same q))
  have hc : Fintype.card (Fin (G.fan start))=1 := (Fintype.card_fin _).trans h
  rw [Finset.sum_const,Finset.card_univ,hc,one_nsmul] at he
  exact he

theorem AlignedReset.same_weight {start X : N} {orig : Tree G X} {P : ShortPlan G} {M : ℕ}
    (F : TreeFrame G start X) (h : G.fan start=1) {a b : AlignedReset orig P M}
    (he : (a.word F h).length=(b.word F h).length) :
    (a.overlay.material P).weight=(b.overlay.material P).weight := by
  have ha := weight_start (F.plug (a.overlay.material P)) h
  have hb := weight_start (F.plug (b.overlay.material P)) h
  change _=(a.word F h).length at ha
  change _=(b.word F h).length at hb
  have eq := F.plug_balance (a.overlay.material P) (b.overlay.material P)
  rw [ha,hb,he] at eq
  omega

section
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

theorem unmarked_subtree_bound {start X : N} {orig : Tree G X}
    (F : TreeFrame G start X) (h : G.fan start=1) (plan : ShortPlan G)
    (ps : List (MarkedSegment A T)) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (D H thick upper : ℕ)
    (hHeight : orig.height≤H) (hT : ThicknessLE G start thick)
    (hTwo : 2≤upper) (hAr : G.fan X≤upper)
    (hSub : SubUpTo s (G.positiveLanguage start h) upper)
    (hMin : Shortest t (G.positiveLanguage start h) (ps.map MarkedSegment.atom) (markedWord ps))
    (hOK : ∀ z∈ps, z.OK s t D)
    (isOrig : ((F.plug orig).eval (Fin.cast h.symm 0)).val=markedWord ps)
    (avoids : ∀ k, ProtectedAt (ps.flatMap MarkedSegment.pieces) k →
      AvoidsMark orig.eval k (F.tape (Fin.cast h.symm 0))) :
    let M := H*thick
    let p := M+3*D*(M+G.fan X)
    let c := blockLength A (S×T)
    let k := Fintype.card A^c
    orig.weight≤(Nat.card (Collect.Skeleton A c k)*(p+1)^k)^(G.fan X)*thick := by
  classical
  let M := H*thick
  obtain ⟨r,hr⟩ := records_for_unmarked_subtree F h plan ps s t D M upper hTwo hAr
    hSub hMin hOK isOrig avoids
  obtain ⟨os,hWalk,hFront,_,_,hAlign⟩ := actual_postorder_aligned plan hT orig
  let ls := Savings.levels 0 (os.map Prod.snd)
  let levels := ls.toFinset
  have stages (a : ↑levels) : ∃ z : AlignedReset orig plan M,
      a.val+(z.overlay.material plan).weight=orig.weight := by
    have ha : a.val∈ls := List.mem_toFinset.mp a.property
    rcases (hWalk.level_attained 0 a.val).mp ha with h0 | ⟨z,hz,hw⟩
    · refine ⟨⟨.original orig,.untouched orig,by rw [Overlay.mass]; exact Nat.zero_le _⟩,?_⟩
      rw [h0,Nat.zero_add]
      rfl
    · obtain ⟨hz'⟩ := hAlign z hz
      exact ⟨⟨z.1,hz',(hFront z hz).trans (Nat.mul_le_mul_right thick hHeight)⟩,
        by simpa only [Nat.zero_add] using hw⟩
  choose z hz using stages
  have hCount : orig.weight≤levels.card*thick := by
    have hSum : (os.map Prod.snd).sum + plan.τ X=orig.weight := by
      simpa only [ShortPlan.τ,Nat.add_comm] using hWalk.sum_balance.symm
    rw [←hSum]
    exact Savings.length_le_count_mul _ (hWalk.debits_le hT) (plan.τ_le_thickness hT X)
  apply count_from_records levels (fun i => r (z i)) _ hCount
  intro a b he
  have he' := AlignedReset.same_weight F h (hr (z a) (z b) he)
  have ha := hz a
  have hb := hz b
  omega

end
end P13.Completion
