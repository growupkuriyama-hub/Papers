import KuriyamaMathlib.Families.FirstMarkTemplates
import KuriyamaMathlib.Families.UnaryFrames

/-! The exact F_n rule relation of 09, with E_i for i<n and a distinct
start S. Index k denotes n=k+1. Production enumeration/count is separate. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

abbrev FrameNT (k : Nat) := Option (Fin (k+1))

def levelLabel (k i : Nat) : FrameNT k :=
  some ⟨i % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩

def lowerFrameRules (k : Nat) (A : Fin (k+1))
    (rhs : List (MixedSymbol (FrameNT k) Letter)) : Prop :=
    (A.val = 0 ∧ rhs = [Sum.inr Letter.leaf]) ∨
    ∃ B : Fin (k+1), A.val = B.val + 1 ∧
      (rhs = [Sum.inr unaryOpen, Sum.inl (some B), Sum.inr unaryClose] ∨
       rhs = [Sum.inr binaryOpen, Sum.inl (some B), Sum.inl (some B), Sum.inr binaryClose])

def frameRules (k : Nat) : MixedRules (FrameNT k) Letter :=
  fun A rhs => match A with
  | none => FirstMarkTemplate (levelLabel k) (k+1) rhs
  | some A => lowerFrameRules k A rhs

def frameFamily (k : Nat) : FrameNT k → Set (Word Letter)
  | none => deletedLanguage (k+1)
  | some A => fullLanguage A.val

theorem frameFamily_levelLabel (k i : Nat) (hi : i < k+1) :
    frameFamily k (levelLabel k i) = fullLanguage i := by
  change fullLanguage (i % (k+1)) = fullLanguage i
  rw [Nat.mod_eq_of_lt hi]

theorem lowerFrameRules_sound (k : Nat) (A : Fin (k+1))
    (rhs : List (MixedSymbol (FrameNT k) Letter)) (w : Word Letter)
    (hr : lowerFrameRules k A rhs) (hw : RhsRealizes (frameFamily k) rhs w) :
    w ∈ fullLanguage A.val := by
  rcases hr with ⟨hA, rfl⟩ | ⟨B, hAB, hR⟩
  · rcases hw with ⟨tail, rfl, ht⟩
    have ht' : tail = [] := ht
    subst tail
    change [Letter.leaf] ∈ fullLanguage A.val
    rw [hA]
    exact ⟨Tree.leaf, rfl⟩
  · rcases hR with rfl | rfl
    · rcases hw with ⟨tail, rfl, ht⟩
      rcases ht with ⟨x, r, rfl, hx, hr⟩
      rcases hr with ⟨e, rfl, he⟩
      have he' : e = [] := he
      subst e
      obtain ⟨t, rfl⟩ := hx
      change (unaryOpen :: (t.serialize ++ [unaryClose])) ∈ fullLanguage A.val
      rw [hAB]
      exact ⟨Tree.unary t, rfl⟩
    · rcases hw with ⟨tail, rfl, ht⟩
      rcases ht with ⟨x, t, rfl, hx, ht⟩
      rcases ht with ⟨y, r, rfl, hy, hr⟩
      rcases hr with ⟨e, rfl, he⟩
      have he' : e = [] := he
      subst e
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := hy
      change (binaryOpen :: (l.serialize ++ (r.serialize ++ [binaryClose]))) ∈
        fullLanguage A.val
      rw [hAB]
      exact ⟨Tree.binary l r, by simp only [Tree.serialize, List.singleton_append, List.cons_append,
        List.nil_append, List.append_assoc]⟩


theorem frameRules_closed (k : Nat) : GrammarClosed (frameRules k) (frameFamily k) := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  cases A with
  | none =>
    exact (show FirstMarkTemplate (levelLabel k) (k+1) rhs from hr).sound
      (frameFamily k) (fun i hi => by rw [frameFamily_levelLabel k i hi]) w hw
  | some A => exact lowerFrameRules_sound k A rhs w hr hw

theorem tree_mem_frameRules (k : Nat) {n : Nat} (t : Tree n) :
    ∀ A : Fin (k + 1), A.val = n →
      t.serialize ∈ LeastClosedLanguage (frameRules k) (some A) := by
  induction t with
  | leaf =>
    intro A hA
    apply leastClosed_closed (frameRules k) (some A)
    exact ⟨[Sum.inr Letter.leaf], Or.inl ⟨hA, rfl⟩, ⟨[], rfl, rfl⟩⟩
  | @unary n t ih =>
    intro A hA
    let B : Fin (k + 1) := ⟨n, by have ha := A.isLt; omega⟩
    have ht := ih B rfl
    apply leastClosed_closed (frameRules k) (some A)
    refine ⟨[Sum.inr unaryOpen, Sum.inl (some B), Sum.inr unaryClose],
      Or.inr ⟨B, hA, Or.inl rfl⟩, ?_⟩
    exact ⟨t.serialize ++ [unaryClose], rfl, t.serialize, [unaryClose],
      rfl, ht, [], rfl, rfl⟩
  | @binary n l r ihl ihr =>
    intro A hA
    let B : Fin (k + 1) := ⟨n, by have ha := A.isLt; omega⟩
    have hl := ihl B rfl
    have hr := ihr B rfl
    apply leastClosed_closed (frameRules k) (some A)
    refine ⟨[Sum.inr binaryOpen, Sum.inl (some B), Sum.inl (some B), Sum.inr binaryClose],
      Or.inr ⟨B, hA, Or.inr rfl⟩, ?_⟩
    refine ⟨l.serialize ++ r.serialize ++ [binaryClose], rfl,
      l.serialize, r.serialize ++ [binaryClose], ?_, hl,
      r.serialize, [binaryClose], rfl, hr, [], rfl, rfl⟩
    exact List.append_assoc _ _ _


theorem frameRules_lower_yield (k : Nat) (A : Fin (k+1)) :
    LeastClosedLanguage (frameRules k) (some A) = fullLanguage A.val := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (frameRules_closed k) (some A)
  · rintro w ⟨t,rfl⟩
    exact tree_mem_frameRules k t A rfl

theorem frameRules_start_yield (k : Nat) :
    LeastClosedLanguage (frameRules k) none = deletedLanguage (k+1) := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (frameRules_closed k) none
  · intro w hw
    obtain ⟨t,ht⟩ := hw.1
    have hm : t.marked = true := t.marked_iff_deleted.mpr (by simpa only [ht] using hw)
    obtain ⟨rhs,hr,hd⟩ := t.firstMark_template (levelLabel k)
      (LeastClosedLanguage (frameRules k))
      (fun i hi => by
        change fullLanguage i ⊆ LeastClosedLanguage (frameRules k)
          (some ⟨i%(k+1),Nat.mod_lt _ (Nat.succ_pos k)⟩)
        rw [frameRules_lower_yield]
        change fullLanguage i ⊆ fullLanguage (i%(k+1))
        rw [Nat.mod_eq_of_lt hi]) hm
    rw [← ht]
    exact leastClosed_closed (frameRules k) none ⟨rhs,hr,hd⟩

theorem frameRules_initial_language (k : Nat) :
    grammarLanguage (frameRules k) {none} = deletedLanguage (k+1) := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    have he : A = none := hA
    subst A
    rw [frameRules_start_yield] at hw
    exact hw
  · intro hw
    refine ⟨none,by simp,?_⟩
    rw [frameRules_start_yield]
    exact hw

theorem frameNT_card (k : Nat) : Fintype.card (FrameNT k) = k+2 := by
  simp [FrameNT]

theorem frameRules_rhs_bound (k : Nat) (A : FrameNT k)
    (rhs : List (MixedSymbol (FrameNT k) Letter)) (h : frameRules k A rhs) :
    rhs.length ≤ max 4 (3*(k+1)) := by
  cases A with
  | none =>
    exact (show FirstMarkTemplate (levelLabel k) (k+1) rhs from h).length_bound.trans
      (Nat.le_max_right _ _)
  | some A =>
    change lowerFrameRules k A rhs at h
    rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl | rfl⟩ <;> simp

theorem frameRules_singleton_frame (k : Nat) (A : FrameNT k) :
    ∃ c : Context Letter, LeastClosedLanguage (frameRules k) A =
      exemplars (grammarLanguage (frameRules k) {none}) {c} ∧
      c.1.length+c.2.length ≤ 2*(k+1) := by
  rw [frameRules_initial_language]
  cases A with
  | none =>
    exact ⟨unaryFrame 0,by rw [frameRules_start_yield,deletedLanguage_root_frame],
      by simp [unaryFrame]⟩
  | some A =>
    have hi := A.isLt
    let d := k+1-A.val-1
    have he : A.val+(d+1)=k+1 := by dsimp [d]; omega
    have hf := deletedLanguage_inner_frame A.val d
    rw [he] at hf
    refine ⟨unaryFrame (d+1),?_ ,?_⟩
    · rw [frameRules_lower_yield,hf]
    · rw [unaryFrame_length]
      dsimp [d]
      omega

/-! Explicit witnesses for manuscript Proposition 4.3. The earlier
existential theorem already proves the semantic result; these declarations
expose the actual contexts in the statement. -/
theorem frameRules_named_lower_frame (k : Nat) (A : Fin (k+1)) :
    LeastClosedLanguage (frameRules k) (some A) =
      exemplars (grammarLanguage (frameRules k) {none})
        {unaryFrame (k+1-A.val)} := by
  have hA := A.isLt
  let d := k - A.val
  have hdepth : d+1 = k+1-A.val := by dsimp [d]; omega
  have hsum : A.val+(d+1)=k+1 := by dsimp [d]; omega
  have hf := deletedLanguage_inner_frame A.val d
  rw [hsum, hdepth] at hf
  rw [frameRules_lower_yield, frameRules_initial_language]
  exact hf.symm

theorem frameRules_named_start_frame (k : Nat) :
    LeastClosedLanguage (frameRules k) none =
      exemplars (grammarLanguage (frameRules k) {none}) {([], [])} := by
  rw [frameRules_start_yield, frameRules_initial_language]
  simpa only [unaryFrame] using (deletedLanguage_root_frame (k+1)).symm

end KuriyamaMathlib.BracketedDoubling
