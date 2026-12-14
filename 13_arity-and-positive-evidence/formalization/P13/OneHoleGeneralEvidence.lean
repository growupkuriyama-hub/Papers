import P13.DiagonalDegreeEight
import P13.CountedMCFGSize
import P13.NativeOrdinaryCharacter

/-! The unrestricted one-hole branch uses the actual executable
word learner. Project fan-out one to CFGs without increasing size
or marked thickness. Then add the independent empty datum. -/
namespace P13.OneHole
open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec P11.FixedTyping.NullableBinaryCFG
open P13.Lower P13.MCFG P13.MCFG.FanOneProjection P13.TupleContext P13.Completion
open P13.Observation P13.MCFG.TupleLearning.NativeLearner

variable {A S : Type*} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]
local instance oneHoleWordEq : DecidableEq (Word A) := wordListDecEq
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem positive_language_no_empty {N : Type*} (G : CountedMCFG A N) :
    (1 : Word A)∉G.lang := by
  rintro ⟨t,h⟩
  exact (t.eval (Fin.cast G.rootFan.symm 0)).property h

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem positive_language_nonempty {N : Type*} (G : CountedMCFG A N)
    (hAll : G.UsesAllLabels) {T : ℕ} (hT : ThicknessLE G.grammar G.start T) : G.lang.Nonempty := by
  obtain ⟨r,hr⟩ := hAll G.start
  obtain ⟨t,_,_⟩ := hT G.start r hr
  exact ⟨_,t,rfl⟩

omit [Fintype A] [Fintype S] [DecidableEq S] in
theorem rec_characteristic_with_empty {s : PosWord A →ₙ* S}
    {L : Set (Word A)} (hL : SubUpTo s L 1) (hPos : (1 : Word A)∉L)
    {F : Finset (Word A)} (hF : Characteristic (extendTyping s) L F) (e : Bool) :
    Characteristic (extendTyping s) (withEmpty L e) (if e then insert 1 F else F) := by
  classical
  refine ⟨?_,?_⟩
  · intro w hw
    cases e
    · exact .inl (hF.1 hw)
    · change w∈insert 1 F at hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl (hF.1 hw)
  · intro D hSub hD
    have hg := word_soundness_and_coverage hD
      ((subAt_one_iff s _).mp (withEmpty_promised s e hL 1 (by decide) (by decide)))
    apply Set.Subset.antisymm hg.1
    let K := D.filter (fun w => w≠1)
    have hK : (K : Set (Word A))⊆L := by
      intro w hw
      obtain ⟨hWD,hWE⟩ := Finset.mem_filter.mp hw
      rcases hD hWD with hL|⟨he,_⟩
      · exact hL
      · exact (hWE he).elim
    have hFK : F⊆K := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨?_,?_⟩
      · apply hSub
        cases e
        · exact hw
        · exact Finset.mem_insert_of_mem hw
      · rintro rfl
        exact hPos (hF.1 hw)
    have hRec := hF.2 K hFK hK
    have hMono := monotonicity (s:=extendTyping s)
      (show (K : Set (Word A))⊆D from fun _ h => (Finset.mem_filter.mp h).1)
    rw [hRec] at hMono
    rintro w (hw|⟨rfl,he⟩)
    · exact hMono hw
    · subst e
      exact hg.2 (hSub (Finset.mem_insert_self ..))

theorem one_hole_native_samples [Nonempty S] (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : RestrictedFibreCondition Set.univ s) :
    ∃ c : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool),
      Admitted s G T 1 1 →
      ∃ F : Finset (Word A), Characteristic (extendTyping s) (withEmpty G.lang e) F ∧
        (∑ w∈F,(w.length+1))≤c*G.g^5*T^3+1 := by
  classical
  obtain ⟨K⟩ := MinimalIdeal.exists_of_finite (S:=S)
  obtain ⟨c,hDiag⟩ := diagonal_degree_eight K s onto ((all_tests_iff_paper11 K s).mp hF)
  refine ⟨c,?_⟩
  intro N _ G T e hAdm
  have hFan (X : N) : G.grammar.fan X=1 := Nat.le_antisymm (hAdm.2.1 X) (G.grammar.fan_pos X)
  let C := cfg G hFan
  have hT := cfg_thickness G hFan hAdm.2.2.2.2.1 hAdm.2.2.2.1
  have hSub : PositiveWordSubst G.lang s := (subAt_one_iff s _).mp (hAdm.2.2.2.2.2 1 (by decide) (by decide))
  have hL := positive_language_nonempty G hAdm.2.2.1 hAdm.2.2.2.2.1
  have hEq : C.lang=G.lang := cfg_lang G hFan
  obtain ⟨F,_,hChar,_,_,hc,_⟩ := hDiag C (hEq.symm ▸ hL) (hEq.symm ▸ hSub) hT
  rw [hEq] at hChar
  have hSize := cfg_size G hFan
  have hCost := hc.trans (Nat.mul_le_mul_right (T^3)
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hSize _)))
  refine ⟨if e then insert 1 F else F,rec_characteristic_with_empty hAdm.2.2.2.2.2
    (positive_language_no_empty G) hChar e,?_⟩
  cases e
  · exact hCost.trans (Nat.le_add_right ..)
  · change (∑ w∈insert 1 F,(w.length+1))≤_
    have hNot : (1 : Word A)∉F := fun hw => positive_language_no_empty G (hChar.1 hw)
    rw [Finset.sum_insert hNot,FreeMonoid.length_one]
    exact (Nat.add_le_add_left hCost 1).trans_eq (Nat.add_comm 1 _)

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem rec_forces_inclusion {s : PosWord A →ₙ* S} {L : Set (Word A)}
    {F : Finset (Word A)} (h : Characteristic (extendTyping s) L F) :
    ∀ Q : Set (Word A), SubUpTo s Q 1 → (F : Set (Word A))⊆Q → L⊆Q := by
  intro Q hQ hF
  have hEq := h.2 F Finset.Subset.rfl h.1
  exact hEq ▸ (word_soundness_and_coverage hF
    ((subAt_one_iff s Q).mp (hQ 1 (by decide) (by decide)))).1

omit [Fintype S] in
theorem rec_locks_and_learns {s : PosWord A →ₙ* S} {L : Set (Word A)}
    {F : Finset (Word A)} (hL : SubUpTo s L 1) (hNE : L.Nonempty)
    (h : Characteristic (extendTyping s) L F) :
    TxtExOn (executableMachine (extendTyping s)).hyp (executableMachine (extendTyping s)).lang L ∧
    ∃ seq, SemanticLock (executableMachine (extendTyping s)).hyp (executableMachine (extendTyping s)).lang L seq ∧
      (seq.map fun w => w.length+1).sum≤2*(∑ w∈F,(w.length+1)) := by
  have hSub : PositiveWordSubst L s := (subAt_one_iff s L).mp (hL 1 (by decide) (by decide))
  obtain ⟨a,ha,_,seq,hLock,hCost⟩ := executableMachine_cheapest_lock hNE h
  refine ⟨executableMachine_txtEx (wordSubst_extendTyping hSub) h,seq,hLock,?_⟩
  rw [hCost]
  have hOne : a.length+1≤∑ w∈F,(w.length+1) :=
    Finset.single_le_sum (f:=fun (w : Word A) => w.length+1) (fun _ _ => Nat.zero_le _) ha
  exact (Nat.add_le_add_left hOne _).trans_eq (Nat.two_mul _).symm

end P13.OneHole
