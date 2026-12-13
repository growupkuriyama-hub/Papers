import P13.CompletionStageAssembly

/-! Join the original marked spelling, all actual reset stages,
and finite residue records. Comparability is proved in the
shared context; the later reset words need not pass the tests. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG P13.MCFG.Record P13.MCFG.TreeFrame P13.TupleContext

variable {A S T : Type*} {d : ℕ} {x : Tuple A d} [Semigroup S] [Semigroup T]

def TouchedRun.OK (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ)
    (r : TouchedRun x) : Prop :=
  r.block.val.length≤D ∧ s r.block*s r.block=s r.block ∧ t r.block*t r.block=t r.block

private theorem PieceTape.selected_ok {p : MarkedPiece A} (P : PieceTape x p)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) (hp : p.OK s t D) :
    ∀ r∈P.selected, r.OK s t D := by
  cases P with
  | fixed w => simp [selected]
  | run l mid he tail =>
    intro r hr
    by_cases h : headIds mid=[]
    · simp [selected,h] at hr
    · simp only [selected,dif_neg h,List.mem_singleton] at hr
      rw [hr]
      exact hp

private theorem PiecesTape.selected_ok {ps : List (MarkedPiece A)} (P : PiecesTape x ps)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) (H : ∀ p∈ps, p.OK s t D) :
    ∀ r∈P.selected, r.OK s t D := by
  induction P with
  | nil => simp [selected]
  | cons p ps ih =>
    intro r hr
    rcases List.mem_append.mp hr with hx | hy
    · exact p.selected_ok s t D (H _ List.mem_cons_self) r hx
    · exact ih (fun z hz => H z (List.mem_cons_of_mem _ hz)) r hy

theorem SegmentsTape.selected_ok {ps : List (MarkedSegment A T)} (P : SegmentsTape x ps)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) (H : ∀ p∈ps, p.OK s t D) :
    ∀ r∈P.selected, r.OK s t D := by
  induction P with
  | nil => simp [selected]
  | letter p ps ih => exact ih (fun z hz => H z (List.mem_cons_of_mem _ hz))
  | slot p ps ih =>
    intro r hr
    rcases List.mem_append.mp hr with hx | hy
    · exact p.selected_ok s t D (H _ List.mem_cons_self).2 r hx
    · exact ih (fun z hz => H z (List.mem_cons_of_mem _ hz)) r hy

private theorem factor_in_prod {w : Word A} {ls : List (Word A)} (hw : w∈ls) :
    IsFactor w ls.prod := by
  obtain ⟨p,q,he⟩ := List.mem_iff_append.mp hw
  exact ⟨p.prod,q.prod,by rw [he,List.prod_append,List.prod_cons,mul_assoc]⟩

omit [Semigroup T] in
/-- The unchanged four-copy occurrence comes from the original
word. This proof uses the same indexed slot/run catalogue. -/
theorem StageLayout.fourth_factor {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps}
    {n : ℕ} (F : StageLayout P n) (i : Fin (n+1))
    (orig : markedWord ps=spelling x P.rows.flatten) :
    IsFactor ((F.blocks i).val^4) (markedWord ps) := by
  let base := List.ofFn (fun j => (F.entry j).1.raw x*(F.entry j).2)
  let current := (F.entry i).1.raw x*(F.entry i).2
  have f₁ : IsFactor ((F.blocks i).val^4) current :=
    ⟨1,spelling x (F.entry i).1.interior*(F.blocks i).val*(F.entry i).2,by
      change (F.blocks i).val^4*spelling x (F.entry i).1.interior*(F.blocks i).val*(F.entry i).2=_
      simp only [one_mul,mul_assoc]⟩
  have f₂ : IsFactor current base.prod := factor_in_prod (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have f₃ : IsFactor base.prod (markedWord ps) := ⟨F.startWord,1,by
    rw [orig,F.raw,mul_one]⟩
  exact f₁.trans (f₂.trans f₃)

section
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

/-- Given the marked tape of a single original subtree, assign
one finite residue record to each real reset's aligned yields.
Equal records force equal total retained lengths. -/
theorem global_record_comparison {L : Set (Word A)} {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D M upper : ℕ)
    (hSub : SubUpTo s L upper) (hTwo : 2≤upper) (hd : 0<d) (har : d≤upper)
    (hMin : Shortest t L (ps.map MarkedSegment.atom) (markedWord ps))
    (orig : markedWord ps=spelling x P.rows.flatten)
    (ok : ∀ z∈ps, z.OK s t D) (once : ∀ i, holeCount i P.rows.flatten=1)
    {J : Type*} (y : J → Tuple A d) (sp : ∀ j, SpanFilling x (y j))
    (mass : ∀ j, (∑ i, spanMass ((sp j).spans i))≤M)
    (accepts : ∀ j, spelling (y j) P.rows.flatten∈L) :
    let p := M+3*D*(M+d)
    let c := blockLength A (S×T)
    ∃ record : J → Fin d → ResidueCode A c (Fintype.card A^c) p,
      ∀ a b, record a=record b →
        (spelling (y a) P.rows.flatten).length=(spelling (y b) P.rows.flatten).length := by
  classical
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (P.selected_pos hd once).ne'
  obtain ⟨F⟩ := exists_stageLayout P hn
  have use (i : Fin (n+1)) : (F.entry i).1.OK s t D := by
    apply P.selected_ok s t D ok
    rw [←F.names]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have fAr : n+1≤upper := by
    rw [←F.arity]
    exact (P.selected_le once).trans har
  have fFour (i : Fin (n+1)) : ∃ p q : Word A, p*(F.frame.blocks i).val^4*q∈L := by
    obtain ⟨p,q,h⟩ := F.fourth_factor i orig
    exact ⟨p,q,h ▸ hMin.2.1⟩
  have stage (j : J) : ∃ Y : RunStage F.frame,
      Y.raw=spelling (y j) P.rows.flatten ∧
      (∑ i, (Y.residues i).val.length)≤M+3*D*(M+d) ∧
      ∀ i, Y.extra i≤(F.entry i).1.extra+1 := by
    obtain ⟨plans⟩ := F.plans_exist (sp j) D (fun i => (use i).1)
    exact F.stage_exists plans once (mass j)
  choose Y hRaw hb hFit using stage
  have hBound (j : J) (i : Fin d) : ((Y j).residues i).val.length≤M+3*D*(M+d) :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hb j)
  refine ⟨fun j => normalizedCode s t (Y j).residues (hBound j),?_⟩
  intro a b he
  have hh := (normalizedCode_eq_iff s t _ _ _ _).mp he
  obtain ⟨oa⟩ := F.stage_occurrence (Y a) s t D ok (hFit a)
  obtain ⟨ob⟩ := F.stage_occurrence (Y b) s t D ok (hFit b)
  have eq := RunStage.equal_record_equal_raw_length hSub hTwo fAr hMin F.frame
    (fun i => (use i).2.1) (fun i => (use i).2.2) fFour (Y a) (Y b)
    (by rw [hRaw]; exact accepts a) (by rw [hRaw]; exact accepts b) oa ob hh
  rwa [hRaw,hRaw] at eq

end
end P13.Completion
