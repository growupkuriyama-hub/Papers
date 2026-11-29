import KuriyamaMathlib.CFG.MarkerSpine

/-! Pigeonhole extraction on one distinguished terminal spine.
The bound is on each left contribution (including the bottom rule).
Only positive-weight edges consume a finite label budget.
The extracted inner spine is retained for subsequent applications. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

inductive BoundedMarkerSpine (R : MixedRules N α) (m : α)
    (weight : α → Nat) (cap : Nat) : N → Word α → Word α → Prop
  | stop (A : N) (pre post : List (MixedSymbol N α)) (l r : Word α)
      (hr : R A (pre++Sum.inr m::post))
      (hl : RhsRealizes (LeastClosedLanguage R) pre l)
      (hy : RhsRealizes (LeastClosedLanguage R) post r)
      (hb : wordWeight weight l ≤ cap) :
      BoundedMarkerSpine R m weight cap A l r
  | step (A B : N) (pre post : List (MixedSymbol N α)) (l r x y : Word α)
      (hr : R A (pre++Sum.inl B::post))
      (hl : RhsRealizes (LeastClosedLanguage R) pre l)
      (hy : RhsRealizes (LeastClosedLanguage R) post r)
      (hb : wordWeight weight l ≤ cap)
      (inner : BoundedMarkerSpine R m weight cap B x y) :
      BoundedMarkerSpine R m weight cap A (l++x) (y++r)

theorem BoundedMarkerSpine.spine {R : MixedRules N α} {m : α}
    {weight : α → Nat} {cap : Nat} {A : N} {x y : Word α}
    (h : BoundedMarkerSpine R m weight cap A x y) : MarkerSpine R m A x y := by
  induction h with
  | stop A pre post l r hr hl hy hb => exact MarkerSpine.stop A pre post l r hr hl hy
  | step A B pre post l r x y hr hl hy hb inner ih =>
    exact MarkerSpine.step A B pre post l r x y hr hl hy ih

def LeftSpineHistory (R : MixedRules N α) (I : Set N) (weight : α → Nat)
    (A : N) (p q : Word α) (visited : Finset N) : Prop :=
  ∀ C∈visited, ∃ p₀ q₀ l r,
    ReachingContext R I C p₀ q₀ ∧ LocalContext R C A l r ∧
    0 < wordWeight weight l ∧ p=p₀++l ∧ q=r++q₀

theorem leftSpineHistory_step (R : MixedRules N α) (I : Set N)
    (weight : α → Nat) (A B : N) (p q l r : Word α)
    (visited : Finset N)
    (hist : LeftSpineHistory R I weight A p q visited)
    (edge : LocalContext R A B l r) :
    LeftSpineHistory R I weight B (p++l) (r++q) visited := by
  intro C hC
  obtain ⟨p₀,q₀,l₀,r₀,ho,hi,hw,hp,hq⟩ := hist C hC
  refine ⟨p₀,q₀,l₀++l,r++r₀,ho,reachingContext_compose R {C} hi edge,?_,?_,?_⟩
  · rw [wordWeight_append]
    omega
  · rw [hp,List.append_assoc]
  · rw [hq,List.append_assoc]

theorem leftSpineHistory_insert [DecidableEq N] (R : MixedRules N α)
    (I : Set N) (weight : α → Nat) (A B : N) (p q l r : Word α)
    (visited : Finset N) (outer : ReachingContext R I A p q)
    (hist : LeftSpineHistory R I weight A p q visited)
    (edge : LocalContext R A B l r) (hw : 0 < wordWeight weight l) :
    LeftSpineHistory R I weight B (p++l) (r++q) (insert A visited) := by
  intro C hC
  rcases Finset.mem_insert.mp hC with he | hc
  · subst C
    exact ⟨p,q,l,r,outer,edge,hw,rfl,rfl⟩
  · exact leftSpineHistory_step R I weight A B p q l r visited hist edge C hc

def LeftSpinePump (R : MixedRules N α) (I : Set N) (m : α)
    (weight : α → Nat) (cap : Nat) (u v : Word α) : Prop :=
  ∃ A p q l r x y,
    ReachingContext R I A p q ∧ LocalContext R A A l r ∧
    0 < wordWeight weight l ∧
    BoundedMarkerSpine R m weight cap A x y ∧
    u=p++l++x ∧ v=y++r++q

theorem left_spine_repeat [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N) (m : α)
    (weight : α → Nat) (cap : Nat)
    {A : N} {x y : Word α}
    (h : BoundedMarkerSpine R m weight cap A x y) :
    ∀ (p q : Word α) (visited : Finset N) (fuel : Nat),
      visited.card+fuel=Fintype.card N →
      ReachingContext R I A p q →
      LeftSpineHistory R I weight A p q visited →
      (fuel+1)*cap < wordWeight weight x →
      LeftSpinePump R I m weight cap (p++x) (y++q) := by
  induction h with
  | stop A pre post l r hr hl hy hb =>
    intro p q visited fuel hc outer hist hw
    have hb' : cap ≤ (fuel+1)*cap := by
      rw [Nat.succ_mul]
      omega
    omega
  | step A B pre post l r x y hr hl hy hb inner ih =>
    intro p q visited fuel hc outer hist hw
    by_cases hA : A∈visited
    · obtain ⟨p₀,q₀,l₀,r₀,ho,hi,hpos,hp,hq⟩ := hist A hA
      refine ⟨A,p₀,q₀,l₀,r₀,l++x,y++r,ho,hi,hpos,
        BoundedMarkerSpine.step A B pre post l r x y hr hl hy hb inner,?_,?_⟩
      · rw [hp,List.append_assoc]
      · rw [hq]
        simp only [List.append_assoc]
    · have hedge : LocalContext R A B l r := by
        have he := ReachingContext.child A B [] [] l r pre post
          (ReachingContext.root A (by simp : A∈({A}:Set N))) hr hl hy
        simpa [LocalContext] using he
      have hreach := ReachingContext.child A B p q l r pre post outer hr hl hy
      by_cases hpos : 0 < wordWeight weight l
      · cases fuel with
        | zero =>
          have hh : (insert A visited).card ≤ Fintype.card N := by
            simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
          have he : (insert A visited).card=visited.card+1 := by simp [hA]
          omega
        | succ fuel =>
          have he : (insert A visited).card=visited.card+1 := by simp [hA]
          have hx : (fuel+1)*cap < wordWeight weight x := by
            rw [wordWeight_append,Nat.succ_mul] at hw
            omega
          have hh := ih (p++l) (r++q) (insert A visited) fuel (by omega)
            hreach (leftSpineHistory_insert R I weight A B p q l r visited
              outer hist hedge hpos) hx
          simpa only [List.append_assoc] using hh
      · have hx : (fuel+1)*cap < wordWeight weight x := by
          rw [wordWeight_append] at hw
          omega
        have hh := ih (p++l) (r++q) visited fuel hc hreach
          (leftSpineHistory_step R I weight A B p q l r visited hist hedge) hx
        simpa only [List.append_assoc] using hh

theorem bounded_marker_spine_pump [Fintype N] (R : MixedRules N α)
    (I : Set N) (m : α) (weight : α → Nat) (cap : Nat)
    (A : N) (x y : Word α) (hA : A∈I)
    (h : BoundedMarkerSpine R m weight cap A x y)
    (hw : (Fintype.card N+1)*cap < wordWeight weight x) :
    LeftSpinePump R I m weight cap x y := by
  classical
  have hh := left_spine_repeat R I m weight cap h [] [] ∅ (Fintype.card N)
    (by simp) (ReachingContext.root A hA) (by intro C hC; simp at hC) hw
  simpa using hh

end KuriyamaMathlib
