import P13.IndependentGoodMCFGLowerBound
import P13.DeleteOutputType

/-! The diagonal evidence obstruction uses the singleton idempotent
test without pads. The deletion is nonempty, so the locking lower
bound does not invoke any text for the empty language. -/
namespace P13.Lower
open P11 P11.FixedTyping P13.Observation P13.OriginalThickness
open WitnessGrammar SourceParser MCFG FreeMonoid

variable {A S : Type*} [Semigroup S]

namespace TestCode
variable {s : PosWord A →ₙ* S} {C : Tests S} (c : TestCode s C)

def unpadded : TestCode s (Set.univ : Tests S) where
  a := c.a
  b := c.b
  xi := c.xi
  left := 1
  right := 1
  e := c.e
  k := c.k
  test := {c.e}
  test_mem := Set.mem_univ _
  length_eq := c.length_eq
  base_pos := c.base_pos
  distinct := c.distinct
  pad_bound := by
    simp only [length_one,Nat.zero_add]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.pad_bound
  val_a := c.val_a
  val_b := c.val_b
  val_xi := c.val_xi
  idem := c.idem
  below := c.below
  yes := by simp only [map_one,passes_empty,Set.mem_singleton_iff]
  no := by
    simp only [map_one,passes_empty,Set.mem_singleton_iff]
    exact c.below.2.1

theorem unpadded_target (n : ℕ) :
    c.unpadded.target n=(depthGrammar c.a c.b c.xi n).lang := by
  rw [depth_lang,all_grammar_lang]
  simp only [unpadded,target,padded,one_mul,mul_one]

theorem unpadded_pass_iff {n : ℕ} {w : Word A} (hw : w∈c.unpadded.target n) :
    extendTyping s w=(c.e : WithOne S) ↔ w=c.unpadded.exceptional n := by
  have h := c.unpadded.passing_unique hw
  simpa only [unpadded,Set.image_singleton,Set.mem_singleton_iff] using h

theorem unpadded_mem (n : ℕ) : c.unpadded.exceptional n∈c.unpadded.target n :=
  ⟨_,fullWord_mem n,rfl⟩

theorem unpadded_sub (n : ℕ) : SubOne (c.unpadded.target n) s :=
  c.unpadded.subOne_target s n

theorem unpadded_length (n : ℕ) : 2^n ≤ (c.unpadded.exceptional n).length := by
  obtain ⟨_,_,_,h⟩ := c.unpadded.passing_exponential n
  exact h _ (c.unpadded_mem n) ((c.unpadded.passing_unique (c.unpadded_mem n)).mpr rfl)

def diagonalDeletion (n : ℕ) : Set (Word A) :=
  DeleteOutputType.deleted (extendTyping s) (c.unpadded.target n) (c.e : WithOne S)

theorem diagonalDeletion_source (n : ℕ) :
    c.diagonalDeletion n=
      {w | ∃ x, SrcWord n x ∧ .reduced∈x ∧ encode c.a c.b c.xi x=w} := by
  ext w
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hN⟩
    refine ⟨x,hx,?_,by simp [padded,unpadded]⟩
    by_contra hX
    exact hN ((c.unpadded_pass_iff ⟨_,hx,rfl⟩).mpr
      (congrArg c.unpadded.padded ((no_reduced_iff hx).mp hX)))
  · rintro ⟨x,hx,hX,rfl⟩
    have hWord : c.unpadded.padded x=encode c.a c.b c.xi x := by simp [padded,unpadded]
    refine ⟨⟨x,hx,hWord⟩,?_⟩
    have hv := c.unpadded.value x hx.nonempty
    rw [if_pos hX] at hv
    change extendTyping s (encode c.a c.b c.xi x)=(c.k : WithOne S) at hv
    change extendTyping s (encode c.a c.b c.xi x) ≠ (c.e : WithOne S)
    rw [hv]
    exact fun he => c.below.2.1 (Option.some.inj he)

theorem diagonalDeletion_nonempty {n : ℕ} (hn : 0<n) : (c.diagonalDeletion n).Nonempty := by
  rw [c.diagonalDeletion_source n]
  exact ⟨_,reducedWord n,reducedWord_mem n,reducedWord_has_reduced hn,rfl⟩

theorem diagonalDeletion_sub (n : ℕ) : SubOne (c.diagonalDeletion n) s :=
  DeleteOutputType.positiveSubst s _ c.e (c.unpadded_sub n)

theorem diagonalDeletion_cfg (n : ℕ) :
    (general c.a c.b c.xi n (.required n)).lang=c.diagonalDeletion n := by
  rw [general_lang _ _ _ _ _ (by rfl),required_lang,c.diagonalDeletion_source]

theorem forced_representative (n : ℕ) (v : PosWord A)
    (hval : s v=c.e) (hDist : WordDist (c.unpadded.target n) v.val (c.unpadded.exceptional n)) :
    v.val=c.unpadded.exceptional n := by
  apply (c.unpadded_pass_iff ?_).mp
  · rw [extendTyping_pos,hval]
  · simpa only [one_mul,mul_one] using (hDist 1 1).mpr
      (show 1*c.unpadded.exceptional n*1∈c.unpadded.target n from by
        simpa only [one_mul,mul_one] using c.unpadded_mem n)

theorem forced_sample {H : Type*} (n : ℕ)
    {op : Set (Word A)→H} {lang : H→Set (Word A)} {P Q : Set (Word A)}
    (hP : CharSample op lang (c.unpadded.target n) P)
    (hQ : CharSample op lang (c.diagonalDeletion n) Q) :
    c.unpadded.exceptional n∈P := by
  have hm : ∃ w∈c.unpadded.target n, extendTyping s w=(c.e : WithOne S) :=
    ⟨_,c.unpadded_mem n,(c.unpadded_pass_iff (c.unpadded_mem n)).mpr rfl⟩
  obtain ⟨w,hw,hV⟩ := DeleteOutputType.characteristic_forced _ _ _ hm hP hQ
  exact (c.unpadded_pass_iff (hP.2.1 hw)).mp hV ▸ hw

theorem forced_lock [Encodable (Word A)] {H : Type*} {n : ℕ} (hn : 0<n)
    {op : List (Word A)→H} {lang : H→Set (Word A)} {P : List (Word A)}
    (hP : SemanticLock op lang (c.unpadded.target n) P)
    (hQ : TxtExOn op lang (c.diagonalDeletion n)) :
    c.unpadded.exceptional n∈P := by
  have hm : ∃ w∈c.unpadded.target n, extendTyping s w=(c.e : WithOne S) :=
    ⟨_,c.unpadded_mem n,(c.unpadded_pass_iff (c.unpadded_mem n)).mpr rfl⟩
  obtain ⟨w,hw,hV⟩ := DeleteOutputType.lock_forced _ _ _ hm (c.diagonalDeletion_nonempty hn) hP hQ
  exact (c.unpadded_pass_iff (hP.1 w hw)).mp hV ▸ hw

theorem forced_inclusion (n : ℕ) {P : Set (Word A)} (hP : P⊆c.unpadded.target n)
    (hQ : ∀ L, SubOne L s → P⊆L → c.unpadded.target n⊆L) :
    c.unpadded.exceptional n∈P := by
  have hm : ∃ w∈c.unpadded.target n, extendTyping s w=(c.e : WithOne S) :=
    ⟨_,c.unpadded_mem n,(c.unpadded_pass_iff (c.unpadded_mem n)).mpr rfl⟩
  obtain ⟨w,hw,hV⟩ := DeleteOutputType.forcing_inclusion _ _ _ hm hP
    (hQ _ (c.diagonalDeletion_sub n))
  exact (c.unpadded_pass_iff (hP hw)).mp hV ▸ hw

theorem diagonalDeletion_cfg_rank (n : ℕ) :
    RankAtMost (general c.a c.b c.xi n (.required n)) 2 := by
  classical
  intro r hR
  obtain ⟨rule',hRule,rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hRule
  change rhsRank ((rule c.a c.b c.xi k).spell n) ≤ 2
  rw [LitRule.spell,rhsRank_append,rhsRank_append,rhsRank_lit,rhsRank_children,rhsRank_lit]
  cases k <;> simp [rule]

theorem diagonalDeletion_cfg_size (n : ℕ) :
    (general c.a c.b c.xi n (.required n)).presentationSize≤
      (1+5*n)*(2*width c.a c.xi+3) :=
  (general_size c.a c.b c.xi n (.required n)).trans (presentation_bound c.length_eq n)

theorem unpadded_counted_lang (n : ℕ) :
    (c.unpadded.counted n).lang=c.unpadded.target n := c.unpadded.counted_lang n

theorem unpadded_rule_bound :
    ∃ b : ℕ, ∀ n>0,
      (c.unpadded.counted n).g+c.unpadded.thickness n+1 ≤ b*n := by
  exact ⟨_,c.unpadded.counted_linear⟩

private theorem sum_list_lower {x : Word A} {xs : List (Word A)} (h : x∈xs) :
    x.length≤(xs.map (fun w => w.length+1)).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with rfl|h
    · omega
    · have := ih h
      omega

theorem chosen_word_set_cost (n : ℕ) (P : Finset (Word A))
    (hp : c.unpadded.exceptional n∈P) :
    2^n ≤ ∑ w∈P,(w.length+1) := by
  exact (c.unpadded_length n).trans ((Nat.le_succ _).trans
    (Finset.single_le_sum (f:=fun w : Word A => w.length+1) (fun _ _ => Nat.zero_le _) hp))

theorem lock_cost [Encodable (Word A)] {H : Type*} {n : ℕ} (hn : 0<n)
    {op : List (Word A)→H} {lang : H→Set (Word A)} {P : List (Word A)}
    (hP : SemanticLock op lang (c.unpadded.target n) P)
    (hQ : TxtExOn op lang (c.diagonalDeletion n)) :
    2^n ≤ (P.map (fun w => w.length+1)).sum :=
  (c.unpadded_length n).trans (sum_list_lower (c.forced_lock hn hP hQ))

end TestCode

theorem diagonal_hard_code [Finite S] (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (bad : ¬FibreCondition K s) :
    Nonempty (TestCode s (Set.univ : Tests S)) :=
  testCode_exists s onto _ (fun h => bad ((all_tests_iff_paper11 K s).mp h))

end P13.Lower
