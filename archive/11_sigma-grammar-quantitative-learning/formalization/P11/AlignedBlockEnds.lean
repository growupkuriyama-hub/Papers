import P11.AlignedBlockRun

/-! Fixed literal ends, exact state-to-state decompositions, and
the length-residue form used to shorten raw CFG witnesses. -/

namespace P11.FixedTyping.AlignedBlocks

open LetterTransducer

variable {A : Type*} {D : ℕ} {pre tail : List A}

theorem make_prefix_run (r : List A) (hr : r ≠ []) :
    Runs pre tail D (.prefix r) r [] (.body []) := by
  induction r with
  | nil => exact (hr rfl).elim
  | cons a as ih =>
    cases as with
    | nil => exact Run.cons (F:=loose D pre tail) (Step.prefixLast a) (.nil _)
    | cons b bs => exact Run.cons (F:=loose D pre tail) (Step.prefixMore a b bs) (ih (by simp))

theorem prefix_run_outside {r w : List A} {q : Phase A} {bs : List (Block A D)}
    (h : Runs pre tail D (.prefix r) w bs q)
    (hq : ∀ rem : List A, q ≠ .prefix rem) :
    ∃ u, w = r++u ∧ Runs pre tail D (.body []) u bs q := by
  induction w generalizing r bs with
  | nil =>
    cases h
    exact (hq _ rfl).elim
  | cons a w ih =>
    cases h with
    | cons step run =>
      change Step D tail _ _ _ _ at step
      cases step with
      | prefixLast => exact ⟨w,rfl,run⟩
      | prefixMore =>
        obtain ⟨u,hu,hr⟩ := ih run
        exact ⟨u,congrArg (List.cons _) hu,hr⟩

theorem staying_prefix {r w s : List A} {out : List (Block A D)}
    (h : Runs pre tail D (.prefix r) w out (.prefix s)) :
    out=[] ∧ r=w++s := by
  induction w generalizing r out with
  | nil => cases h; simp
  | cons a w ih =>
    cases h with
    | cons step run =>
      change Step D tail _ _ _ _ at step
      cases step with
      | prefixMore =>
        obtain ⟨rfl,he⟩ := ih run
        exact ⟨rfl,congrArg (List.cons _) he⟩
      | prefixLast =>
        have no_return {b : List A} {w : List A} {out : List (Block A D)}
            (hr : Runs pre tail D (.body b) w out (.prefix s)) : False := by
          induction w generalizing b out with
          | nil => cases hr
          | cons _ _ ih =>
            cases hr with
            | cons step run =>
              change Step D tail _ _ _ _ at step
              cases step with
              | load => exact ih run
              | complete => exact ih run
              | switch =>
                obtain ⟨_,rem,he,_⟩ := suffix_run run
                cases he
        exact (no_return run).elim

theorem body_to_suffix {b w r : List A} {bs : List (Block A D)}
    (h : Runs pre tail D (.body b) w bs (.suffix r)) :
    ∃ u β, w=u++β ∧ b++u=expand bs ∧ β≠[] ∧ β++r=tail := by
  induction w generalizing b bs with
  | nil => cases h
  | cons a w ih =>
    cases h with
    | cons step run =>
      change Step D tail _ _ _ _ at step
      cases step with
      | load =>
        obtain ⟨u,β,he,hu,hβ,ht⟩ := ih run
        exact ⟨a::u,β,congrArg (List.cons _) he,by simpa [List.append_assoc] using hu,hβ,ht⟩
      | complete =>
        obtain ⟨u,β,he,hu,hβ,ht⟩ := ih run
        exact ⟨a::u,β,congrArg (List.cons _) he,by simp [emit,List.append_assoc,← hu],hβ,ht⟩
      | switch a rem ht =>
        obtain ⟨rfl,r',hq,hrem⟩ := suffix_run run
        injection hq with he
        subst r'
        exact ⟨[],a::w,rfl,rfl,by simp,by simp [ht,hrem]⟩

theorem make_body_to_suffix (hD : 0<D) {b u r β : List A} (hb : b.length<D)
    {bs : List (Block A D)} (h : b++u=expand bs) (hβ : β≠[]) (ht : β++r=tail) :
    Runs pre tail D (.body b) (u++β) bs (.suffix r) := by
  have hcore := make_body_run (pre:=pre) (tail:=tail) hD u b [] bs hb
    (by simpa using hD) (by simpa using h)
  have htail : Runs pre tail D (.body []) β [] (.suffix r) := by
    cases β with
    | nil => exact (hβ rfl).elim
    | cons a as => exact .cons (Step.switch a (as++r) ht.symm) (make_suffix_run as r)
  simpa using hcore.append htail

/-- No assertion of unique switching is needed: exactly the specified
literal tail makes a switching run accepting. -/
theorem accepting_iff (hD : 0<D) (w : List A) (out : List (Block A D)) :
    Runs pre tail D (start pre) w out (stop tail) ↔ w=pre++expand out++tail := by
  have htail (u : List A) :
      Runs pre tail D (.body []) u out (stop tail) ↔ u=expand out++tail := by
    cases ht : tail with
    | nil =>
      simp only [stop,List.append_nil]
      exact ⟨fun h => by simpa using body_run_eq h,
        fun h => make_body_run hD _ _ _ _ (by simpa using hD) (by simpa using hD) (by simpa using h)⟩
    | cons a as =>
      change Runs pre (a::as) D (.body []) u out (.suffix []) ↔ _
      constructor
      · intro h
        obtain ⟨t,β,hu,hbody,_,hβ⟩ := body_to_suffix h
        simp only [List.nil_append,List.append_nil] at hbody hβ
        rw [hu,hbody,hβ]
      · intro h
        rw [h]
        exact make_body_to_suffix hD (by simpa using hD) (by simp) (by simp) (by simp [ht])
  cases pre with
  | nil =>
    simp only [start,List.nil_append]
    simpa only [List.append_assoc] using htail w
  | cons a as =>
    change Runs (a::as) tail D (.prefix (a::as)) w out (stop tail) ↔ _
    constructor
    · intro h
      have hn : ∀ r : List A, stop tail ≠ .prefix r := by
        cases tail <;> simp [stop]
      obtain ⟨u,hu,hbody⟩ := prefix_run_outside h hn
      rw [hu,(htail u).mp hbody,List.append_assoc]
    · intro h
      rw [h,List.append_assoc]
      simpa using (make_prefix_run (pre:=a::as) (tail:=tail) (D:=D) (a::as) (by simp)).append
        ((htail _).mpr rfl)

end P11.FixedTyping.AlignedBlocks
