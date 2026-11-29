import KuriyamaMathlib.CFG.BoundedMarkerSpine

/-! Localize a positive-weight spine loop to a designated initial
constant-letter block. Edges crossing the block's far boundary
cannot be traversed while more than cap marked letters remain.
The retained spine is on the original derivation path. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def PureWord (s : α) (w : Word α) : Prop :=
  ∀ a∈w, a=s

theorem pureWord_append (s : α) (u v : Word α) :
    PureWord s (u++v) ↔ PureWord s u ∧ PureWord s v := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append.mpr (Or.inl ha)),
      fun a ha => h a (List.mem_append.mpr (Or.inr ha))⟩
  · rintro ⟨hu,hv⟩ a ha
    rcases List.mem_append.mp ha with h | h
    · exact hu a h
    · exact hv a h

theorem pureWord_weight (weight : α → Nat) (s : α) (hs : weight s=1)
    (w : Word α) (hw : PureWord s w) : wordWeight weight w=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he := hw a (by simp)
    subst a
    have hh := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    simp only [wordWeight_cons,hs,hh,List.length_cons]
    omega

theorem replicate_weight (weight : α → Nat) (s : α) (hs : weight s=1)
    (n : Nat) : wordWeight weight (List.replicate n s)=n := by
  rw [pureWord_weight weight s hs _ (fun a ha => List.eq_of_mem_replicate ha)]
  simp

/-- A prefix with weight smaller than the remaining pure block
cannot cross its right boundary, even if other letters have weight 0. -/
theorem pure_prefix_cut (weight : α → Nat) (s : α) (hs : weight s=1)
    (l x tail : Word α) (n : Nat)
    (he : l++x=List.replicate n s++tail)
    (hn : wordWeight weight l<n) :
    PureWord s l ∧ x=List.replicate (n-l.length) s++tail := by
  induction l generalizing n with
  | nil => exact ⟨by intro a ha; simp at ha,by simpa using he⟩
  | cons a l ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he' : a::(l++x)=s::(List.replicate n s++tail) := by
        simpa only [List.cons_append,List.replicate_succ] using he
      obtain ⟨ha,ht⟩ := List.cons.inj he'
      subst a
      have hn' : wordWeight weight l<n := by
        rw [wordWeight_cons,hs] at hn
        omega
      obtain ⟨hl,hx⟩ := ih n ht hn'
      refine ⟨?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · exact h
        · exact hl a h
      · simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub] using hx

def PurePrefixSpinePump (R : MixedRules N α) (I : Set N) (m s : α)
    (weight : α → Nat) (cap : Nat) (u v tail : Word α) : Prop :=
  ∃ A p q l r x y,
    ReachingContext R I A p q ∧ LocalContext R A A l r ∧
    0 < wordWeight weight l ∧ PureWord s p ∧ PureWord s l ∧
    BoundedMarkerSpine R m weight cap A x y ∧
    (∃ n : Nat, 0<n ∧ x=List.replicate n s++tail) ∧
    u=p++l++x ∧ v=y++r++q

theorem pure_prefix_spine_repeat [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N) (m s : α)
    (weight : α → Nat) (hs : weight s=1) (cap : Nat)
    {A : N} {x y : Word α}
    (h : BoundedMarkerSpine R m weight cap A x y) :
    ∀ (p q tail : Word α) (visited : Finset N) (fuel n : Nat),
      visited.card+fuel=Fintype.card N →
      ReachingContext R I A p q →
      LeftSpineHistory R I weight A p q visited →
      PureWord s p → x=List.replicate n s++tail →
      (fuel+1)*cap<n →
      PurePrefixSpinePump R I m s weight cap (p++x) (y++q) tail := by
  induction h with
  | stop A pre post l r hr hl hy hb =>
    intro p q tail visited fuel n hc outer hist hp he hw
    have hh := hb
    rw [he,wordWeight_append,replicate_weight weight s hs] at hh
    have hcap : cap≤(fuel+1)*cap := by rw [Nat.succ_mul]; omega
    omega
  | step A B pre post l r x y hr hl hy hb inner ih =>
    intro p q tail visited fuel n hc outer hist hpure he hw
    by_cases hA : A∈visited
    · obtain ⟨p₀,q₀,l₀,r₀,ho,hi,hpos,hp,hq⟩ := hist A hA
      rw [hp] at hpure
      obtain ⟨hp₀,hl₀⟩ := (pureWord_append s p₀ l₀).mp hpure
      refine ⟨A,p₀,q₀,l₀,r₀,l++x,y++r,ho,hi,hpos,hp₀,hl₀,
        BoundedMarkerSpine.step A B pre post l r x y hr hl hy hb inner,
        ⟨n,by omega,he⟩,?_,?_⟩
      · rw [hp]
        simp only [List.append_assoc]
      · rw [hq]
        simp only [List.append_assoc]
    · have hcap : cap≤(fuel+1)*cap := by rw [Nat.succ_mul]; omega
      obtain ⟨hlpure,hx⟩ := pure_prefix_cut weight s hs l x tail n he (by omega)
      have hlen := pureWord_weight weight s hs l hlpure
      have hp' := (pureWord_append s p l).mpr ⟨hpure,hlpure⟩
      have hedge : LocalContext R A B l r := by
        have hh := ReachingContext.child A B [] [] l r pre post
          (ReachingContext.root A (by simp : A∈({A}:Set N))) hr hl hy
        simpa [LocalContext] using hh
      have hreach := ReachingContext.child A B p q l r pre post outer hr hl hy
      by_cases hpos : 0 < wordWeight weight l
      · cases fuel with
        | zero =>
          have hh : (insert A visited).card≤Fintype.card N := by
            simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
          have hc' : (insert A visited).card=visited.card+1 := by simp [hA]
          omega
        | succ fuel =>
          have hc' : (insert A visited).card=visited.card+1 := by simp [hA]
          have hn : (fuel+1)*cap<n-l.length := by
            rw [Nat.succ_mul] at hw
            omega
          have hh := ih (p++l) (r++q) tail (insert A visited) fuel (n-l.length)
            (by omega) hreach (leftSpineHistory_insert R I weight A B p q l r visited
              outer hist hedge hpos) hp' hx hn
          simpa only [List.append_assoc] using hh
      · have hn : (fuel+1)*cap<n-l.length := by omega
        have hh := ih (p++l) (r++q) tail visited fuel (n-l.length)
          hc hreach (leftSpineHistory_step R I weight A B p q l r visited hist hedge)
          hp' hx hn
        simpa only [List.append_assoc] using hh

theorem pure_prefix_spine_pump [Fintype N] (R : MixedRules N α)
    (I : Set N) (m s : α) (weight : α → Nat) (hs : weight s=1)
    (cap : Nat) (A : N) (n : Nat) (tail y : Word α) (hA : A∈I)
    (h : BoundedMarkerSpine R m weight cap A (List.replicate n s++tail) y)
    (hw : (Fintype.card N+1)*cap<n) :
    PurePrefixSpinePump R I m s weight cap (List.replicate n s++tail) y tail := by
  classical
  have hh := pure_prefix_spine_repeat R I m s weight hs cap h [] [] tail ∅
    (Fintype.card N) n (by simp) (ReachingContext.root A hA)
    (by intro C hC; simp at hC) (by intro a ha; simp at ha) rfl hw
  simpa using hh

end KuriyamaMathlib
