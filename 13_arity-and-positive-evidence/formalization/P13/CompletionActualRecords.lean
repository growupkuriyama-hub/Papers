import P13.CompletionGlobalRecord

/-! Specialize the record comparison to the actual tree frame and
disjoint reset overlays, instead of assuming arbitrary accepted
word rows or a supplied global layout. -/
namespace P13.Completion
open P11.FixedTyping P13.MCFG P13.MCFG.Record P13.MCFG.TreeFrame P13.TupleContext

variable {A S T N : Type*} [Semigroup S] [Semigroup T] {G : Grammar A N}

structure AlignedReset {X : N} (t : Tree G X) (plan : ShortPlan G) (M : ℕ) where
  overlay : Overlay G X
  aligned : Overlay.Aligned G t overlay
  bound : overlay.mass plan ≤ M

def AlignedReset.word {X start : N} {t : Tree G X} {plan : ShortPlan G} {M : ℕ}
    (F : TreeFrame G start X) (h : G.fan start=1) (a : AlignedReset t plan M) : Word A :=
  ((F.plug (a.overlay.material plan)).eval (Fin.cast h.symm 0)).val

private theorem tape_at_start_once {start X : N} (F : TreeFrame G start X) (h : G.fan start=1)
    (j : Fin (G.fan X)) : holeCount j (F.tape (Fin.cast h.symm 0))=1 := by
  have same (q : Fin (G.fan start)) : q=Fin.cast h.symm 0 := by
    apply Fin.ext
    have hn : q.val<1 := q.isLt.trans_le h.le
    change q.val=0
    omega
  have e := Finset.sum_congr rfl (fun q (_ : q∈Finset.univ) =>
    congrArg (fun k => holeCount j (F.tape k)) (same q))
  have card : Fintype.card (Fin (G.fan start))=1 := (Fintype.card_fin _).trans h
  rw [Finset.sum_const,Finset.card_univ,card,one_nsmul,F.tape_one] at e
  exact e.symm

section
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

/-- Lemma 4.5, equal-saving assertion for actual aligned reset
selections of an unmarked subtree of the original completion.
The marks are exactly those of the already constructed shortest
slot refinement. -/
theorem records_for_unmarked_subtree {start X : N} {orig : Tree G X}
    (F : TreeFrame G start X) (h : G.fan start=1) (plan : ShortPlan G)
    (ps : List (MarkedSegment A T)) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (D M upper : ℕ) (hTwo : 2≤upper) (hAr : G.fan X≤upper)
    (hSub : SubUpTo s (G.positiveLanguage start h) upper)
    (hMin : Shortest t (G.positiveLanguage start h) (ps.map MarkedSegment.atom) (markedWord ps))
    (hOK : ∀ z∈ps, z.OK s t D)
    (isOrig : ((F.plug orig).eval (Fin.cast h.symm 0)).val=markedWord ps)
    (avoids : ∀ k, ProtectedAt (ps.flatMap MarkedSegment.pieces) k →
      AvoidsMark orig.eval k (F.tape (Fin.cast h.symm 0))) :
    let p := M+3*D*(M+G.fan X)
    let c := blockLength A (S×T)
    ∃ record : AlignedReset orig plan M → Fin (G.fan X) → ResidueCode A c (Fintype.card A^c) p,
      ∀ a b, record a=record b → (a.word F h).length=(b.word F h).length := by
  let k := Fin.cast h.symm (0 : Fin 1)
  have hSp : markedWord ps=spelling orig.eval (F.tape k) := by
    rw [F.tape_spells,isOrig]
  obtain ⟨P,hP⟩ := group_marked_tape ps (F.tape k) hSp avoids
  have once j : holeCount j P.rows.flatten=1 := by
    rw [hP]
    exact tape_at_start_once F h j
  let y (a : AlignedReset orig plan M) := (a.overlay.material plan).eval
  let sp (a : AlignedReset orig plan M) := SpanFilling.fromAligned a.aligned plan []
  have stageWord (a : AlignedReset orig plan M) : spelling (y a) P.rows.flatten=a.word F h := by
    rw [hP,F.tape_spells]
    rfl
  have mass (a : AlignedReset orig plan M) : (∑ i, spanMass ((sp a).spans i))≤M := by
    have hm := a.aligned.compile_mass plan []
    rw [List.sum_ofFn] at hm
    change (∑ i, spanMass (a.aligned.compile plan [] i))≤M
    rw [hm]
    exact a.bound
  have hAcc (a : AlignedReset orig plan M) : spelling (y a) P.rows.flatten∈G.positiveLanguage start h := by
    rw [stageWord]
    exact Overlay.in_positive_language F h a.overlay
  obtain ⟨r,hr⟩ := global_record_comparison P s t D M upper hSub hTwo (G.fan_pos X) hAr
    hMin (hP.symm ▸ hSp) hOK once y sp mass hAcc
  refine ⟨r,fun a b hb => ?_⟩
  simpa only [stageWord] using hr a b hb

end
end P13.Completion
