import P13.PhysicalCounting.TwoTrackSequence

/-! A composition cannot return before both components have reached
their designated exits. This converse is used when arbitrary
nondeterministic choices, not just a selected replay, matter. -/
namespace P11.Complexity.WorkTape.TwoTrack

private theorem right_inverse {q r c n k : ℕ} (M : Source q c) (N : Source r c)
    (e₁ : Fin q → Bool) (e₂ : Fin r → Bool) (f : Fin q → Fin r) (input : Fin n → Bool)
    (t : Config r n) (u : Config (q+r) n) (w : List (Fin c))
    (h : FirstExit (link M N e₁ f) input (finalExit e₂) (mapConfig rightPC t) w u)
    (hs : BoundedTrace (link M N e₁ f) input k (mapConfig rightPC t) w) :
    ∃ v, u=mapConfig rightPC v ∧ FirstExit N input e₂ t w v ∧ BoundedTrace N input k t w := by
  induction w generalizing t u with
  | nil =>
    cases h with
    | done he =>
      exact ⟨t,rfl,.done (by simpa using he),(link_second_trace_iff M N e₁ f input t []).mp hs⟩
  | cons a w ih =>
    cases h with
    | more he h =>
      cases hs with
      | cons hk hs =>
        rw [link_second_step] at h hs
        obtain ⟨v,hv,hx,ht⟩ := ih _ _ h hs
        exact ⟨v,hv,.more (by simpa using he) hx,.cons (by simpa using hk) ht⟩

theorem FirstExit.sequential_inverse {q r c n k : ℕ} (M : Source q c) (N : Source r c)
    (e₁ : Fin q → Bool) (e₂ : Fin r → Bool) (f : Fin q → Fin r) (input : Fin n → Bool)
    (p : Config q n) (v : Config (q+r) n) (w : List (Fin c))
    (h : FirstExit (link M N e₁ f) input (finalExit e₂) (mapConfig leftPC p) w v)
    (hs : BoundedTrace (link M N e₁ f) input k (mapConfig leftPC p) w) :
    ∃ u t z a z', w=z++a::z' ∧ v=mapConfig rightPC t ∧
      FirstExit M input e₁ p z u ∧ BoundedTrace M input k p z ∧
      FirstExit N input e₂ (resumeConfig f u) z' t ∧ BoundedTrace N input k (resumeConfig f u) z' := by
  induction w generalizing p v with
  | nil =>
    cases h with
    | done he => simp at he
  | cons a w ih =>
    cases h with
    | more _ h =>
      cases hs with
      | cons hk hs =>
        have hk' : head p≤k := by simpa using hk
        cases he : atExit e₁ p with
        | false =>
          rw [link_first_step M N e₁ f input p a he] at h hs
          obtain ⟨u,t,z,a',z',hw,hv,h₁,hsp,h₂,hsp'⟩ := ih _ _ h hs
          exact ⟨u,t,a::z,a',z',by rw [hw]; rfl,hv,.more he h₁,.cons hk' hsp,h₂,hsp'⟩
        | true =>
          rw [link_switch M N e₁ f input p a he] at h hs
          obtain ⟨t,hv,h₂,hs₂⟩ := right_inverse M N e₁ e₂ f input _ _ _ h hs
          exact ⟨p,t,[],a,w,rfl,hv,.done he,.nil hk',h₂,hs₂⟩

end P11.Complexity.WorkTape.TwoTrack
