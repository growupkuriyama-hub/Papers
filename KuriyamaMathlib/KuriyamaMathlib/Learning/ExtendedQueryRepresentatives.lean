import KuriyamaMathlib.Learning.DualStableStage

/-! Query-atom selection in Kanazawa (WoLLIC 2023), section 3.2.
The domain T is the bounded concatenation test domain, not merely E.
The ordering is an explicit parameter; its well-foundedness is used
only for representative existence. This is the query-selection layer,
not yet the complete Algorithm 3. -/
namespace KuriyamaMathlib
universe u
variable {α : Type u}

def contextQuotient (L : Set (Word α)) (c : Context α) : Set (Word α) :=
  exemplars L {c}

def shortWords (α : Type u) (s : Nat) : Set (Word α) :=
  {w | w.length ≤ s}

/-- Σ≤s (E Σ≤s)≤r, with all ranks from zero to r. -/
def extendedTestDomain (E : Set (Word α)) (s : Nat) : Nat → Set (Word α)
  | 0 => shortWords α s
  | r+1 => shortWords α s ∪ wordProduct (shortWords α s)
      (wordProduct E (extendedTestDomain E s r))

theorem extendedTestDomain_mono {E F : Set (Word α)} (h : E ⊆ F)
    (s r : Nat) : extendedTestDomain E s r ⊆ extendedTestDomain F s r := by
  induction r with
  | zero => exact Set.Subset.refl _
  | succ r ih =>
    intro w hw
    rcases hw with hshort | hprod
    · exact Or.inl hshort
    · exact Or.inr (wordProduct_mono (Set.Subset.refl _) (wordProduct_mono h ih) hprod)

theorem extendedTestDomain_contains (E : Set (Word α)) (s r : Nat)
    (hr : 1 ≤ r) : E ⊆ extendedTestDomain E s r := by
  cases r with
  | zero => omega
  | succ r =>
    intro w hw
    have he : ([] : Word α) ∈ extendedTestDomain E s r := by
      cases r with
      | zero => simp [extendedTestDomain,shortWords]
      | succ r => exact Or.inl (by simp [shortWords])
    exact Or.inr ⟨[],by simp [shortWords],w,⟨w,hw,[],he,by simp⟩,rfl⟩

def quotientTest (L T : Set (Word α)) (c : Context α) : Set (Word α) :=
  T ∩ contextQuotient L c

def queryRepresentatives (L : Set (Word α)) (J : Set (Context α))
    (T : Set (Word α)) (lt : Context α → Context α → Prop) : Set (Context α) :=
  {c | c ∈ J ∧ ∀ d ∈ J, lt d c → quotientTest L T d ≠ quotientTest L T c}

theorem quotientTest_restrict (L : Set (Word α)) {T U : Set (Word α)}
    (h : T ⊆ U) {c d : Context α}
    (he : quotientTest L U c = quotientTest L U d) :
    quotientTest L T c = quotientTest L T d := by
  ext w
  constructor
  · intro hw
    have hU : w ∈ quotientTest L U c := ⟨h hw.1,hw.2⟩
    rw [he] at hU
    exact ⟨hw.1,hU.2⟩
  · intro hw
    have hU : w ∈ quotientTest L U d := ⟨h hw.1,hw.2⟩
    rw [← he] at hU
    exact ⟨hw.1,hU.2⟩

theorem queryRepresentatives_mono (L : Set (Word α)) (J : Set (Context α))
    {T U : Set (Word α)} (h : T ⊆ U)
    (lt : Context α → Context α → Prop) :
    queryRepresentatives L J T lt ⊆ queryRepresentatives L J U lt := by
  intro c hc
  exact ⟨hc.1,fun d hd hlt he => hc.2 d hd hlt (quotientTest_restrict L h he)⟩

theorem queryRepresentative_exists (L T : Set (Word α)) (J : Set (Context α))
    (lt : Context α → Context α → Prop) (hWF : WellFounded lt)
    (c : Context α) (hc : c ∈ J) :
    ∃ d ∈ queryRepresentatives L J T lt, quotientTest L T d = quotientTest L T c := by
  classical
  induction c using hWF.induction with
  | h c ih =>
    by_cases h : c ∈ queryRepresentatives L J T lt
    · exact ⟨c,h,rfl⟩
    · have hd : ∃ d ∈ J, lt d c ∧ quotientTest L T d = quotientTest L T c := by
        by_contra hn
        apply h
        exact ⟨hc,fun d hd hlt he => hn ⟨d,hd,hlt,he⟩⟩
      obtain ⟨d,hd,hlt,he⟩ := hd
      obtain ⟨b,hb,hbe⟩ := ih d hlt hd
      exact ⟨b,hb,hbe.trans he⟩

theorem contextQuotient_subset_factors (L : Set (Word α)) (c : Context α) :
    contextQuotient L c ⊆ FactorsOf L := by
  intro w hw
  exact ⟨c.1,c.2,hw c (by simp)⟩

theorem quotientTest_full_of_covers (L T : Set (Word α))
    (h : FactorsOf L ⊆ T) (c : Context α) :
    quotientTest L T c = contextQuotient L c := by
  apply Set.Subset.antisymm
  · exact fun _ hw => hw.2
  · exact fun _ hw => ⟨h (contextQuotient_subset_factors L c hw),hw⟩

/-- At a stabilized query set on a fixed J, complete factor coverage
forces a representative of each true quotient, rather than just each
finite-test equivalence class. -/
theorem stable_queryRepresentative_exact (L : Set (Word α)) (J : Set (Context α))
    (T : Nat → Set (Word α)) (lt : Context α → Context α → Prop)
    (hWF : WellFounded lt) (i : Nat)
    (hstable : ∀ j ≥ i, queryRepresentatives L J (T j) lt =
      queryRepresentatives L J (T i) lt)
    (hcover : ∃ j ≥ i, FactorsOf L ⊆ T j)
    (c : Context α) (hc : c ∈ J) :
    ∃ d ∈ queryRepresentatives L J (T i) lt, contextQuotient L d = contextQuotient L c := by
  obtain ⟨j,hj,hT⟩ := hcover
  obtain ⟨d,hd,he⟩ := queryRepresentative_exists L (T j) J lt hWF c hc
  rw [hstable j hj] at hd
  rw [quotientTest_full_of_covers L _ hT d,quotientTest_full_of_covers L _ hT c] at he
  exact ⟨d,hd,he⟩

end KuriyamaMathlib
