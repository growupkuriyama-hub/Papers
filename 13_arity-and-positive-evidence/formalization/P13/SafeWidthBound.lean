import P13.ShorteningFactors

/-! A uniform bound for all disjoint, actually shortenable
safe-ideal factors in a slot that has no test-preserving shortening.
The elementary finite Ramsey constant replaces (and does not verify)
the separately stated sharper factorization-forest cutoff. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

theorem safe_width_bound (t : PosWord A →ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p))
    (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T)) :
    ds.length < homogeneousBudget ((Fintype.card T+1)^2) (2*(Fintype.card T).factorial+2) := by
  by_cases hNE : ds=[]
  · rw [hNE,List.length_nil]
    unfold homogeneousBudget
    let n := (Fintype.card T+1)^2
    let m := (Fintype.card T).factorial
    change 0<starBudget n (n*(2*m+2)+1)
    rw [starBudget]
    omega
  by_contra h
  have hMany : homogeneousBudget ((Fintype.card T+1)^2) (2*(Fintype.card T).factorial+2)≤ds.length+1 :=
    (Nat.le_of_not_gt h).trans (Nat.le_succ _)
  obtain ⟨q,hBounds,hStates⟩ := tape_of_designated t C ds hNE hOrder hSpan hFit hSafe
  obtain ⟨w⟩ := q.safe_chain_of_many t C hStates hMany
  obtain ⟨d,hd,hdPass⟩ := q.shortening_in_slot t C P hP w (hBounds w.i (w.lt.le.trans w.fit)).1
    (hBounds w.j w.fit).2 hFit hOld
  exact (Nat.not_le_of_gt hd) (hMinimal d hdPass)


/-- Any interval longer than its ordinary short-cover bound is
designated by the actual cover replacement. This includes a
whole long subtree once interpreted in its enclosing parse. -/
theorem ShortBlock.nonempty_of_long_interval {l r τ : ℕ}
    (p : Parse G X) (short : ShortChoice G τ) (hr : r≤p.yield.length)
    (hLong : (2*p.height+1)*τ<r-l) :
    Nonempty (ShortBlock p l r) := by
  have h := show 0<r-l from (Nat.zero_le _ : 0≤(2*p.height+1)*τ).trans_lt hLong
  have hlr := Nat.lt_of_sub_pos h
  obtain ⟨d,hLength⟩ := ParseChange.factor_short p short hlr.le hr
  exact ⟨⟨hlr,hr,d,hLength.trans_lt hLong⟩⟩


/-- A member of an antichain is a designated factor whenever
its source yield exceeds the ordinary shortest-yield bound.
No typed shortest representative is used here. -/
theorem ShortBlock.of_long_subtree {Y : N} (b : BatchSite p Y) {τ : ℕ}
    (short : ShortChoice G τ) (hLong : τ<b.before.yield.length) :
    Nonempty (ShortBlock p b.context.prefixWord.length
      (b.context.prefixWord.length+b.before.yield.length)) := by
  classical
  obtain ⟨alt,hAlt⟩ := short b.before
  let l := b.context.prefixWord.length
  let r := l+b.before.yield.length
  let x := BatchSite.location alt 0 b
  have hStart : x.1=l := by simp only [x,BatchSite.location,Nat.zero_add]; rfl
  have hStop : x.1+x.width=r := by rw [hStart]; rfl
  have hFit : r≤p.yield.length := by
    rw [←b.original,b.context.plug_yield,List.length_append,List.length_append]
    exact Nat.le_add_right _ _
  let d : ParseChange p l r :=
    { edits := [x]
      sorted := List.pairwise_singleton _ _
      inside := by
        intro v hv
        have h := List.mem_singleton.mp hv
        subst v
        exact ⟨hStart.ge,hStop.le⟩
      actual := by
        intro v hv
        have h := List.mem_singleton.mp hv
        subst v
        exact ⟨b.context,b.original,hStart⟩ }
  have hStop' : l+x.width=r := by rw [←hStart,hStop]
  have hLen : d.factor.length=alt.yield.length := by
    simp only [d,ParseChange.factor,List.map_cons,List.map_nil,renderEdits,locatedEdit,hStart,hStop' ,
      Nat.sub_self,LocalPeriod.slice,List.take_zero,List.nil_append,List.drop_take_self,List.append_nil]
    rfl
  have hb : l<r := Nat.lt_add_of_pos_right (List.length_pos_iff.mpr b.before.yield_ne_nil)
  refine ⟨⟨hb,hFit,d,?_⟩⟩
  rw [hLen,show r-l=b.before.yield.length by dsimp only [r]; omega]
  exact hAlt.trans_lt hLong

end P13.OneHole
