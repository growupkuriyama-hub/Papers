import P13.AppendixForest

/-! Every heavy node lies on a path to a heavy leaf. The chosen leaf
antichain has an exact replay certificate, with no positivity
assumption on the shortest replacement yields. -/
namespace P13.AppendixForest.Forest

open P11.FixedTyping P13.AppendixHeavy
variable {A N S : Type*} [Semigroup S] {G : GeneralCFG N A}

def prependBranch {L : Type*} (l : L) (xs : List (List L)) : List (List L) :=
  if xs.isEmpty then [[l]] else xs.map (l::·)

noncomputable def heavyPaths (s : PosWord A →ₙ* S) (τ : ℕ) :
    {ss : List (A ⊕ N)} → Forest G ss → List (List (N × WithOne S))
  | _, .nil => []
  | _, .letter _ f => heavyPaths s τ f
  | _, .step (X:=X) _ b t =>
    (if τ<b.yield.length then prependBranch (X,val s b.yield) (heavyPaths s τ b) else []) ++
      heavyPaths s τ t

def quiet : {ss : List (A ⊕ N)} → Forest G ss → List (Token A)
  | _, .nil => []
  | _, .letter a f => .text [a]::f.quiet
  | _, .step _ b t => b.quiet++t.quiet

theorem quiet_valid {ss} (f : Forest G ss) : Valid G ss f.quiet := by
  induction f with
  | nil => exact .nil
  | letter a f ih => exact .letter ih
  | step hr b t ihL ihR => exact .keep hr ihL ihR

theorem quiet_old {ss} (f : Forest G ss) : oldTokens f.quiet=f.yield := by
  induction f with
  | nil => rfl
  | letter a f ih => simp [quiet,yield,old_cons,Token.old,ih]
  | step hr b t ihL ihR => simp [quiet,yield,ihL,ihR]

theorem quiet_count {ss} (f : Forest G ss) : countSites f.quiet=0 := by
  induction f with
  | nil => rfl
  | letter a f ih => simp [quiet,weight,ih]
  | step hr b t ihL ihR => simp [quiet,ihL,ihR]

theorem leaves_certificate (s : PosWord A →ₙ* S) {τ : ℕ} (short : G.HasShort τ)
    {ss} (f : Forest G ss) : ∃ xs,Valid G ss xs ∧ oldTokens xs=f.yield ∧
      countSites xs=(heavyPaths s τ f).length := by
  induction f with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | letter a f ih =>
    obtain ⟨xs,hX,hY,hLen⟩ := ih
    exact ⟨.text [a]::xs,.letter hX,by simp [Token.old,hY,yield],by simp [weight,hLen,heavyPaths]⟩
  | @step X rhs ss hr b t ihL ihR =>
    obtain ⟨ys,hY,hOld,hLen⟩ := ihR
    by_cases hH : τ<b.yield.length
    · by_cases hLeaf : heavyPaths s τ b=[]
      · have hB : G.Parse [.inr X] b.yield := by
          simpa only [yield,List.append_nil] using (Forest.step hr b .nil).parse
        obtain ⟨u,hu,hU⟩ := short hB
        refine ⟨.site b.yield u::ys,.select hB hu (hU.trans_lt hH) hY,?_,?_⟩
        · simp [Token.old,hOld,yield]
        · simp [weight,hLen,heavyPaths,hH,prependBranch,hLeaf,Nat.add_comm]
      · obtain ⟨xs,hX,hB,hCount⟩ := ihL
        refine ⟨xs++ys,.keep hr hX hY,by simp [hB,hOld,yield],?_⟩
        simp [heavyPaths,hH,prependBranch,List.isEmpty_iff.mpr,hLeaf,hCount,hLen]
    · refine ⟨b.quiet++ys,.keep hr b.quiet_valid hY,by simp [hOld,yield,quiet_old],?_⟩
      simp [heavyPaths,hH,quiet_count,hLen]

theorem branch_members {L : Type*} {l : L} {xs : List (List L)} {p : List L}
    (hp : p∈prependBranch l xs) : p=[l] ∨ ∃ q∈xs,p=l::q := by
  cases xs with
  | nil => exact .inl (List.mem_singleton.mp hp)
  | cons x xs =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact .inr ⟨q,hq,rfl⟩

theorem heavyPath_labels (s : PosWord A →ₙ* S) (τ : ℕ) {ss} (f : Forest G ss)
    {p : List (N×WithOne S)} (hp : p∈f.heavyPaths s τ) :
    ∀ y∈p,y∈f.allLabels s := by
  induction f generalizing p with
  | nil => simp [heavyPaths] at hp
  | letter a t ih => exact ih hp
  | @step X rhs ss hr b t ihL ihR =>
    simp only [heavyPaths,List.mem_append] at hp
    intro y hy
    simp only [allLabels,List.mem_cons,List.mem_append]
    rcases hp with hLeft|hRight
    · by_cases hH : τ<b.yield.length
      · rw [if_pos hH] at hLeft
        rcases branch_members hLeft with rfl|⟨q,hq,rfl⟩
        · exact .inl (List.mem_singleton.mp hy)
        · rcases List.mem_cons.mp hy with he|hTail
          · exact .inl he
          · exact .inr (.inl (ihL hq y hTail))
      · simp [hH] at hLeft
    · exact .inr (.inr (ihR hRight y hy))

theorem heavyPath_nodup (s : PosWord A →ₙ* S) (τ : ℕ) {ss} (f : Forest G ss)
    (hOpt : f.Optimal s) {p : List (N×WithOne S)} (hp : p∈f.heavyPaths s τ) : p.Nodup := by
  induction f generalizing p with
  | nil => simp [heavyPaths] at hp
  | letter a t ih => exact ih (opt_tail_letter s a hOpt) hp
  | @step X rhs ss hr b t ihL ihR =>
    simp only [heavyPaths,List.mem_append] at hp
    rcases hp with hLeft|hRight
    · by_cases hH : τ<b.yield.length
      · rw [if_pos hH] at hLeft
        rcases branch_members hLeft with rfl|⟨q,hq,rfl⟩
        · exact List.nodup_singleton _
        · refine List.nodup_cons.mpr ⟨?_,ihL (opt_body s hr hOpt) hq⟩
          exact fun hin => fresh_below s hr hOpt (heavyPath_labels s τ b hq _ hin)
      · simp [hH] at hLeft
    · exact ihR (opt_tail s hr hOpt) hRight

end P13.AppendixForest.Forest
