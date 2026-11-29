import KuriyamaMathlib.Paper09.DualityClasses
import KuriyamaMathlib.Paper09.TotalKernelLength
import KuriyamaMathlib.Families.MarkSemigroup

/-! The negative side of prop:strict-kernel. The witness is exactly
the manuscript's L_K, on a,b,y,z. The argument uses a uniform bound
on the total lengths of the finite initial kernels and cancellation
of the a/b imbalance. It rules out every finite k. -/
namespace KuriyamaMathlib.KernelWitness
open LeanCfgProject.TCS1
open BracketedDoubling (MarkValue)
open scoped BigOperators
variable {N : Type}

inductive Letter where
  | a | b | y | z
  deriving DecidableEq, Fintype, Repr

open Letter

def apow (m : Nat) : Word Letter := List.replicate m a
def bpow (n : Nat) : Word Letter := List.replicate n b
def block (m n : Nat) : Word Letter := apow m ++ bpow n
def markedBlock (c : Letter) (m n : Nat) : Word Letter :=
  apow m ++ [c] ++ bpow n

def P : Set (Word Letter) := {w | ∃ m n : Nat, m ≠ n ∧ w = block m n}
def Lplus : Set (Word Letter) :=
  {w | ∃ m n : Nat, n < m ∧ w = block m n} ∪
  {w | ∃ m n : Nat, n ≤ m ∧ w = markedBlock z m n}
def Lminus : Set (Word Letter) :=
  {w | ∃ m n : Nat, m < n ∧ w = block m n} ∪
  {w | ∃ m n : Nat, m ≤ n ∧ w = markedBlock y m n}
def LK : Set (Word Letter) := Lplus ∪ Lminus

theorem P_subset_LK : P ⊆ LK := by
  rintro w ⟨m,n,hm,rfl⟩
  by_cases h : n < m
  · exact Or.inl (Or.inl ⟨m,n,h,rfl⟩)
  · exact Or.inr (Or.inl ⟨m,n,by omega,rfl⟩)

def indicatorLetter : Letter → MarkValue
  | a | b => .plain
  | y | z => .marked

def indicatorTyping : FiniteSemigroupTyping Letter MarkValue where
  letter := indicatorLetter
  onto := by
    intro s
    cases s with
    | plain => exact ⟨a,[],rfl⟩
    | marked => exact ⟨y,[],rfl⟩

theorem indicator_fold_plain (w : Word Letter)
    (h : ∀ c ∈ w, indicatorLetter c = MarkValue.plain) :
    w.foldl (fun acc c => acc * indicatorLetter c) MarkValue.plain = MarkValue.plain := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc := h c (by simp)
    change (w.foldl (fun acc c => acc * indicatorLetter c)
      (MarkValue.plain * indicatorLetter c)) = MarkValue.plain
    rw [hc]
    exact ih (fun x hx => h x (by simp [hx]))

theorem indicator_plain_of_letters (w : Word Letter) (hne : w ≠ [])
    (h : ∀ c ∈ w, indicatorLetter c = MarkValue.plain) :
    indicatorTyping.eval w = some MarkValue.plain := by
  cases w with
  | nil => contradiction
  | cons c w =>
    change some (w.foldl (fun acc c => acc * indicatorLetter c) (indicatorLetter c)) =
      some MarkValue.plain
    rw [h c (by simp), indicator_fold_plain w (fun x hx => h x (by simp [hx]))]

theorem block_length (m n : Nat) : (block m n).length = m+n := by
  simp [block,apow,bpow]

theorem block_plain (m n : Nat) (hm : m ≠ n) :
    indicatorTyping.eval (block m n) = some MarkValue.plain := by
  apply indicator_plain_of_letters
  · intro he
    have h := congrArg List.length he
    rw [block_length] at h
    simp at h
    omega
  · intro c hc
    have h : (m ≠ 0 ∧ c = a) ∨ (n ≠ 0 ∧ c = b) := by
      simpa [block,apow,bpow,List.mem_append,List.mem_replicate] using hc
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl

theorem markedBlock_type (c : Letter) (m n : Nat)
    (hc : indicatorLetter c = MarkValue.marked) :
    indicatorTyping.eval (markedBlock c m n) = some MarkValue.marked := by
  unfold markedBlock
  rw [FiniteSemigroupTyping.eval_append,FiniteSemigroupTyping.eval_append]
  have he : indicatorTyping.eval [c] = some MarkValue.marked := congrArg some hc
  rw [he]
  generalize indicatorTyping.eval (apow m) = a₀
  generalize indicatorTyping.eval (bpow n) = b₀
  cases a₀ with
  | none =>
    cases b₀ with
    | none => rfl
    | some b₀ => cases b₀ <;> rfl
  | some a₀ =>
    cases a₀ <;> cases b₀ <;> rfl

theorem LK_plain_subset_P :
    LK ∩ fiber indicatorTyping.eval (some MarkValue.plain) ⊆ P := by
  rintro w ⟨hw,ht⟩
  rcases hw with (⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩) | (⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩)
  · exact ⟨m,n,by omega,rfl⟩
  · change indicatorTyping.eval (markedBlock z m n) = some MarkValue.plain at ht
    rw [markedBlock_type z m n rfl] at ht
    cases ht
  · exact ⟨m,n,by omega,rfl⟩
  · change indicatorTyping.eval (markedBlock y m n) = some MarkValue.plain at ht
    rw [markedBlock_type y m n rfl] at ht
    cases ht

def gap : Word Letter → Int
  | [] => 0
  | a::w => 1 + gap w
  | b::w => -1 + gap w
  | _::w => gap w

theorem gap_append (u v : Word Letter) : gap (u++v) = gap u + gap v := by
  induction u with
  | nil => simp [gap]
  | cons c u ih =>
    cases c <;> simp [gap,ih] <;> omega

theorem gap_apow (m : Nat) : gap (apow m) = (m:Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 1 + gap (apow m) = _
    rw [ih]
    omega

theorem gap_bpow (n : Nat) : gap (bpow n) = -(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change -1 + gap (bpow n) = _
    rw [ih]
    omega

theorem gap_block (m n : Nat) : gap (block m n) = (m:Int)-(n:Int) := by
  rw [block,gap_append,gap_apow,gap_bpow]
  omega

theorem gap_nonzero_of_P {w : Word Letter} (hw : w ∈ P) : gap w ≠ 0 := by
  obtain ⟨m,n,hm,rfl⟩ := hw
  rw [gap_block]
  omega

theorem diagonal_not_LK (n : Nat) : block n n ∉ LK := by
  intro hw
  by_cases hn : n=0
  · subst n
    rcases hw with (⟨m,k,h,he⟩ | ⟨m,k,h,he⟩) | (⟨m,k,h,he⟩ | ⟨m,k,h,he⟩)
    all_goals have hl := congrArg List.length he
    all_goals simp [block,markedBlock,apow,bpow] at hl
    all_goals omega
  · have ht : indicatorTyping.eval (block n n) = some MarkValue.plain := by
      apply indicator_plain_of_letters
      · intro he
        have h := congrArg List.length he
        simp [block_length] at h
        omega
      · intro c hc
        have h : (n ≠ 0 ∧ c=a) ∨ (n ≠ 0 ∧ c=b) := by
          simpa [block,apow,bpow,List.mem_append,List.mem_replicate] using hc
        rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
    have hp := LK_plain_subset_P ⟨hw,ht⟩
    have hh := gap_nonzero_of_P hp
    rw [gap_block] at hh
    exact hh (by omega)

theorem replicate_add' {β : Type} (c : β) (m n : Nat) :
    List.replicate (m+n) c = List.replicate m c ++ List.replicate n c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    change c::List.replicate (m+n) c = c::(List.replicate m c ++ List.replicate n c)
    rw [ih]

theorem append_bpow (m n q : Nat) : block m n ++ bpow q = block m (n+q) := by
  simp only [block,bpow,replicate_add',List.append_assoc]

theorem no_veryWeakKernel [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (τ : N → Option MarkValue)
    (hL : grammarLanguage R I = LK)
    (k : Nat) : ¬ VeryWeakKernel R I indicatorTyping.eval τ k := by
  classical
  rintro ⟨X,hX,hgen⟩
  choose K hcard hHom he using hgen
  let bnd := kernelLength K
  let w := block (bnd+1) 0
  have hwP : w ∈ P := ⟨bnd+1,0,by omega,rfl⟩
  have hwL : w ∈ grammarLanguage R I := by rw [hL]; exact P_subset_LK hwP
  obtain ⟨S,hS,hw⟩ := hwL
  have hx : w ∈ X S := leastClosed_subset R hX.1 S hw
  have hx' : w ∈ typedClosure (grammarLanguage R I) (↑(K S)) indicatorTyping.eval (τ S) := by
    rw [← he S]
    exact hx
  have ht : τ S = some MarkValue.plain := hx'.2.symm.trans (block_plain _ _ (by omega))
  have hK : ∀ e ∈ K S, e ∈ P := by
    intro e hE
    have hT := hHom S hE
    have hC := typedClosure_extensive (grammarLanguage R I) (↑(K S))
      indicatorTyping.eval (τ S) (hHom S) hE
    rw [← he S] at hC
    have hEL := ((spp_iff R I X).mp hX).2 S hS e hC
    rw [hL] at hEL
    rw [ht] at hT
    exact LK_plain_subset_P ⟨hEL,hT⟩
  have hframe : (([],bpow (bnd+1)) : Context Letter) ∈
      frames (grammarLanguage R I) (↑(K S)) := by
    intro e hE
    obtain ⟨m,n,hm,rfl⟩ := hK e hE
    have hlen := kernel_word_charge K S (block m n) hE
    rw [block_length] at hlen
    rw [hL]
    change []++block m n++bpow (bnd+1) ∈ LK
    rw [List.nil_append,append_bpow]
    apply P_subset_LK
    exact ⟨m,n+(bnd+1),by dsimp [bnd]; omega,rfl⟩
  have hbad := hx'.1 _ hframe
  rw [hL] at hbad
  change []++block (bnd+1) 0++bpow (bnd+1) ∈ LK at hbad
  rw [List.nil_append,append_bpow,Nat.zero_add] at hbad
  exact diagonal_not_LK _ hbad

theorem LK_not_fine_veryWeak (k : Nat) :
    LK ∉ LanguageClass indicatorTyping.observation .veryWeakKernel k := by
  rintro ⟨N,hN,R,I,τ,hf,hL,ht,hp⟩
  letI : Fintype N := hN
  exact no_veryWeakKernel R I τ hL k hp

end KuriyamaMathlib.KernelWitness
