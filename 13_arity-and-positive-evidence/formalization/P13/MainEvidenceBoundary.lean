import P13.MainEvidenceStatements

/-! Assemble Theorem 2.3 on the actual four uniform obligations.
The same rank-two word defeats any proposed polynomial in each
negative direction; the sufficiency uses the verified compilers. -/
namespace P13.MainEvidence
open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec
open P13.Lower P13.TupleContext P13.Completion P13.Observation P13.MCFG
open P13.MCFG.TupleLearning P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} {S : Type*} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]

local instance mainBoundaryWordEq : DecidableEq (Word A) := wordListDecEq

omit [Fintype A] [DecidableEq A] in
@[simp] theorem no_empty_option (L : Set (Word A)) : withEmpty L false=L := by
  ext
  simp [withEmpty]

omit [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S] in
private theorem root_around {N : Type} (G : CountedMCFG A N)
    (x : Tuple A (G.grammar.fan G.start)) (l r : Word A) :
    (castContext G.rootFan.symm (⟨l,Fin.elim0,r⟩ : TupleContext A 1)).fill x=
      l*(x (startIndex G)).val*r := by
  have he := castContext_fill G.rootFan.symm (⟨l,Fin.elim0,r⟩ : TupleContext A 1)
    (castTuple G.rootFan x)
  rw [castTuple_cancel G.rootFan] at he
  rw [he,fill_one]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
private theorem root_word_equiv {N : Type} (G : CountedMCFG A N) (s : PosWord A →ₙ* S)
    {x y : Tuple A (G.grammar.fan G.start)} (he : typedEquiv s G.lang x y) :
    WordDist G.lang (x (startIndex G)).val (y (startIndex G)).val := by
  intro l r
  let E := castContext G.rootFan.symm (⟨l,Fin.elim0,r⟩ : TupleContext A 1)
  have hs := accept_of_equiv he E
  change E.fill x∈G.lang ↔ E.fill y∈G.lang at hs
  simpa only [E,root_around] using hs

omit [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S] in
private theorem seq_cost_contains {w : Word A} {seq : List (Word A)} (hw : w∈seq) :
    w.length+1≤seqCost seq := by
  induction seq with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp hw with rfl|h
    · exact Nat.le_add_right ..
    · exact (ih h).trans (Nat.le_add_left ..)

omit [Fintype A] [DecidableEq A] [DecidableEq S] in
theorem negative_all [Nonempty S] [Encodable (Word A)] (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (bad : ¬RestrictedFibreCondition Set.univ s) :
    ¬RepBound s 1 1 ∧ ¬CharBound s 1 1 ∧ ¬LockBound s 1 1 ∧ ¬ForceBound s 1 1 := by
  classical
  obtain ⟨K⟩ := MinimalIdeal.exists_of_finite (S:=S)
  have hBad : ¬FibreCondition K s := fun h => bad ((all_tests_iff_paper11 K s).mpr h)
  obtain ⟨e,b,hFam⟩ := diagonal_required_word K s onto hBad
  have hLarge (c d : ℕ) :
      ∃ n>0, c*(b*n)^d<2^n := by
    obtain ⟨n,hn,hBig⟩ := exists_exponential_beats_monomial (c*b^d) d
    exact ⟨n,hn,by simpa only [mul_pow,Nat.mul_assoc] using hBig⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨c,d,hRep⟩
    obtain ⟨n,hn,hBig⟩ := hLarge c d
    obtain ⟨G,T,w,hAdm,_,hN,hw,hType,hLen,hRepOnly,_,_,_⟩ := hFam n hn
    obtain ⟨t,ht⟩ := hw
    obtain ⟨y,hy,hY,hDist⟩ := hRep G T hAdm G.start (type s t.eval) ⟨t,rfl⟩
    let v := y (startIndex G)
    have ht' : (t.eval (startIndex G)).val=w := ht
    have hTV : s v=e := by
      have hV := congrFun hy (startIndex G)
      change s v=s (t.eval (startIndex G)) at hV
      apply WithOne.coe_inj.mp
      rw [hV,←extendTyping_pos,ht',hType]
    have hDV : WordDist G.lang v.val w := ht' ▸ root_word_equiv G s
      (show typedEquiv s G.lang y t.eval from ⟨(hDist t rfl).1.symm,(hDist t rfl).2.symm⟩)
    have he := hRepOnly v hTV hDV
    have hLower := (total_ge_component y (startIndex G)).trans hY
    change v.val.length≤_ at hLower
    rw [he] at hLower
    exact (not_lt_of_ge ((hLen.trans hLower).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN d)))) hBig
  · rintro ⟨op,c,d,hOp⟩
    obtain ⟨n,hn,hBig⟩ := hLarge c d
    obtain ⟨G,T,w,hAdm,_,hN,_,_,hLen,_,hMust,_,_⟩ := hFam n hn
    have hSuccess (L : Set (Word A)) (hL : RankTwoPresentation s L) :
        ∃ F, CharSample (OperatorTexts.setOp op.build) op.lang L F := by
      obtain ⟨N,hN,G,T,hG,_,rfl⟩ := hL
      letI := hN
      obtain ⟨F,hChar,_⟩ := hOp G T false hG
      rw [no_empty_option] at hChar
      exact ⟨F,(OperatorTexts.char_sample_iff _ _).mp hChar⟩
    obtain ⟨F,hChar,hCost⟩ := hOp G T false hAdm
    rw [no_empty_option] at hChar
    have hM : w∈F := hMust (OperatorTexts.setOp op.build) op.lang hSuccess _
      ((OperatorTexts.char_sample_iff _ _).mp hChar)
    have hCostW : w.length+1≤cost F := Finset.single_le_sum
      (f:=fun (w : Word A) => w.length+1) (fun _ _ => Nat.zero_le _) hM
    have hLower := (Nat.le_add_right w.length 1).trans (hCostW.trans hCost)
    exact (not_lt_of_ge ((hLen.trans hLower).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN d)))) hBig
  · rintro ⟨H,hyp,lang,c,d,hOp⟩
    obtain ⟨n,hn,hBig⟩ := hLarge c d
    obtain ⟨G,T,w,hAdm,_,hN,hw,_,hLen,_,_,hMust,_⟩ := hFam n hn
    have hSuccess (L : Set (Word A)) (hL : RankTwoPresentation s L) : TxtExOn hyp lang L := by
      obtain ⟨N,hN,G,T,hG,_,rfl⟩ := hL
      letI := hN
      have hp := OneHole.positive_language_nonempty G hG.2.2.1 hG.2.2.2.2.1
      exact (no_empty_option G.lang) ▸ (hOp G T false hG ((no_empty_option G.lang).symm ▸ hp)).1
    obtain ⟨_,seq,hLock,hCost⟩ := hOp G T false hAdm
      ((no_empty_option G.lang).symm ▸ (show G.lang.Nonempty from ⟨w,hw⟩))
    rw [no_empty_option] at hLock
    have hM := hMust hyp lang hSuccess _ hLock
    have hLower := (Nat.le_add_right w.length 1).trans ((seq_cost_contains hM).trans hCost)
    exact (not_lt_of_ge ((hLen.trans hLower).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN d)))) hBig
  · rintro ⟨c,d,hF⟩
    obtain ⟨n,hn,hBig⟩ := hLarge c d
    obtain ⟨G,T,w,hAdm,_,hN,_,_,hLen,_,_,_,hMust⟩ := hFam n hn
    obtain ⟨F,hSub,hCost,hForce⟩ := hF G T false hAdm
    rw [no_empty_option] at hSub hForce
    have hM : w∈F := hMust F hSub
      (fun L hL hFL => hForce L ((subUpTo_one_iff s L).mpr hL) hFL)
    have hCostW : w.length+1≤cost F := Finset.single_le_sum
      (f:=fun (w : Word A) => w.length+1) (fun _ _ => Nat.zero_le _) hM
    have hLower := (Nat.le_add_right w.length 1).trans (hCostW.trans hCost)
    exact (not_lt_of_ge ((hLen.trans hLower).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN d)))) hBig

theorem evidence_boundary [Nonempty S] [Encodable (Word A)] (s : PosWord A →ₙ* S)
    {f h : ℕ} (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s) :
    let F := 2≤h ∨ RestrictedFibreCondition Set.univ s
    (RepBound s f h ↔ F) ∧ (CharBound s f h ↔ F) ∧
      (LockBound s f h ↔ F) ∧ (ForceBound s f h ↔ F) := by
  classical
  by_cases hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s
  · have hp := positive_all s hf hfh onto hOK
    exact ⟨⟨fun _ => hOK,fun _ => hp.1⟩,⟨fun _ => hOK,fun _ => hp.2.1⟩,
      ⟨fun _ => hOK,fun _ => hp.2.2.1⟩,⟨fun _ => hOK,fun _ => hp.2.2.2⟩⟩
  · have hNot := not_or.mp hOK
    have hOne : h=1 := by omega
    have fOne : f=1 := by omega
    subst h
    subst f
    obtain ⟨hA,hB,hC,hD⟩ := negative_all s onto hNot.2
    exact ⟨⟨fun h => (hA h).elim,fun h => (hOK h).elim⟩,
      ⟨fun h => (hB h).elim,fun h => (hOK h).elim⟩,
      ⟨fun h => (hC h).elim,fun h => (hOK h).elim⟩,
      ⟨fun h => (hD h).elim,fun h => (hOK h).elim⟩⟩

end P13.MainEvidence
