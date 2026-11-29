import KuriyamaMathlib.Families.FrameCFG

/-! Exact enumeration of first-mark templates. Disjointness comes from
the first two RHS symbols, not from an assumption about the chosen path. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
universe v
variable {N : Type v}

def leftTemplate (E : Nat → N) (i : Nat) (r : List (MixedSymbol N Letter)) :=
  binaryRhs r [Sum.inl (E i)]

def rightTemplate (E : Nat → N) (i : Nat) (r : List (MixedSymbol N Letter)) :=
  binaryRhs [Sum.inl (E i)] r

theorem leftTemplate_injective (E : Nat → N) (i : Nat) :
    Function.Injective (leftTemplate E i) := by
  intro r s h
  unfold leftTemplate binaryRhs at h
  have h' := List.append_cancel_right h
  have h'' := List.append_cancel_right h'
  exact List.append_cancel_left h''

theorem rightTemplate_injective (E : Nat → N) (i : Nat) :
    Function.Injective (rightTemplate E i) := by
  intro r s h
  unfold rightTemplate binaryRhs at h
  have h' : ([Sum.inr binaryOpen,Sum.inl (E i)] : List (MixedSymbol N Letter)) ++ r =
      [Sum.inr binaryOpen,Sum.inl (E i)] ++ s := by
    exact List.append_cancel_right h
  exact List.append_cancel_left h'

theorem FirstMarkTemplate.starts_terminal {E : Nat → N} {n : Nat}
    {r : List (MixedSymbol N Letter)} (h : FirstMarkTemplate E n r) :
    ∃ a : Letter, ∃ t, r = Sum.inr a :: t := by
  cases h with
  | here i => exact ⟨unaryOpen,_,rfl⟩
  | left h => exact ⟨binaryOpen,_,rfl⟩
  | right h => exact ⟨binaryOpen,_,rfl⟩

def templateSet [DecidableEq N] (E : Nat → N) : Nat → Finset (List (MixedSymbol N Letter))
  | 0 => ∅
  | i+1 => {unaryRhs [Sum.inl (E i)]} ∪
      (((templateSet E i).image (leftTemplate E i)) ∪
       ((templateSet E i).image (rightTemplate E i)))

theorem mem_templateSet [DecidableEq N] (E : Nat → N) (n : Nat)
    (r : List (MixedSymbol N Letter)) :
    r ∈ templateSet E n ↔ FirstMarkTemplate E n r := by
  induction n generalizing r with
  | zero =>
    constructor
    · simp [templateSet]
    · intro h
      cases h
  | succ i ih =>
    constructor
    · intro hr
      simp only [templateSet,Finset.mem_union,Finset.mem_singleton,Finset.mem_image] at hr
      rcases hr with rfl | (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
      · exact FirstMarkTemplate.here i
      · exact FirstMarkTemplate.left ((ih s).mp hs)
      · exact FirstMarkTemplate.right ((ih s).mp hs)
    · intro hr
      cases hr with
      | here j => simp [templateSet]
      | left h =>
        apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨_,(ih _).mpr h,rfl⟩
      | right h =>
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨_,(ih _).mpr h,rfl⟩

theorem templateSet_card [DecidableEq N] (E : Nat → N) (n : Nat) :
    (templateSet E n).card = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let L := (templateSet E i).image (leftTemplate E i)
    let R := (templateSet E i).image (rightTemplate E i)
    have hLR : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro r hl hr
      obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hl
      obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp hr
      obtain ⟨a,t,he⟩ := ((mem_templateSet E i x).mp hx).starts_terminal
      have hh : leftTemplate E i x = rightTemplate E i y := hxe.trans hye.symm
      rw [he] at hh
      simp [leftTemplate,rightTemplate,binaryRhs] at hh
    have hroot : Disjoint ({unaryRhs [Sum.inl (E i)]} : Finset _) (L ∪ R) := by
      apply Finset.disjoint_left.mpr
      intro r hr h
      have he : r = unaryRhs [Sum.inl (E i)] := Finset.mem_singleton.mp hr
      subst r
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
        simp [leftTemplate,binaryRhs,unaryRhs] at he
      · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
        simp [rightTemplate,binaryRhs,unaryRhs] at he
    change (({unaryRhs [Sum.inl (E i)]} : Finset _) ∪ (L ∪ R)).card = _
    rw [Finset.card_union_of_disjoint hroot,Finset.card_union_of_disjoint hLR,
      Finset.card_singleton]
    have hl : L.card = (templateSet E i).card :=
      Finset.card_image_of_injective _ (leftTemplate_injective E i)
    have hr : R.card = (templateSet E i).card :=
      Finset.card_image_of_injective _ (rightTemplate_injective E i)
    rw [hl,hr,ih,pow_succ]
    have hp : 0 < (2:Nat)^i := pow_pos (by decide) _
    omega

theorem template_max_attained (E : Nat → N) (k : Nat) :
    ∃ r, FirstMarkTemplate E (k+1) r ∧ r.length = 3*(k+1) := by
  induction k with
  | zero => exact ⟨_,FirstMarkTemplate.here 0,rfl⟩
  | succ k ih =>
    obtain ⟨r,h,hl⟩ := ih
    refine ⟨_,FirstMarkTemplate.left h,?_⟩
    simp [binaryRhs,hl] <;> omega

end KuriyamaMathlib.BracketedDoubling
