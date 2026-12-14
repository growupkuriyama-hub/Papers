import KuriyamaMathlib.Families.WeakFCPPositiveGrammar

/-! Balanced binary words: soundness of Q and a constructive
first-crossing decomposition for completeness. The decomposition
works in either orientation of the two distinct binary letters. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem balanced_nil : ([] : Word Letter)∈Balanced := by simp [Balanced,V0]

theorem balanced_append {x y : Word Letter} (hx : x∈Balanced) (hy : y∈Balanced) :
    x++y∈Balanced := by
  refine ⟨V0_append _ _ hx.1 hy.1,?_⟩
  simp only [List.count_append,hx.2,hy.2]

theorem balanced_wrap {x : Word Letter} (hx : x∈Balanced) :
    (a::(x++[b]))∈Balanced ∧ (b::(x++[a]))∈Balanced := by
  constructor
  · refine ⟨V0_append [a] (x++[b]) (by simp [V0])
      (V0_append x [b] hx.1 (by simp [V0])),?_⟩
    change (a::(x++[b])).count a=(a::(x++[b])).count b
    simp [List.count_append,hx.2,Nat.add_comm]
  · refine ⟨V0_append [b] (x++[a]) (by simp [V0])
      (V0_append x [a] hx.1 (by simp [V0])),?_⟩
    change (b::(x++[a])).count a=(b::(x++[a])).count b
    simp [List.count_append,hx.2,Nat.add_comm]

def balanceOnlyFamily (A : PositiveNT) : Set (Word Letter) :=
  if A=Q then Balanced else Set.univ

theorem balanceOnlyFamily_closed : GrammarClosed positiveRules balanceOnlyFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=Q
  · subst A
    change rhs∈positiveRhs Q at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    change w∈balanceOnlyFamily Q
    change w∈Balanced
    rcases hr with rfl | rfl | rfl
    · have h : w=[] := hw
      rw [h]
      exact balanced_nil
    · obtain ⟨v,rfl,hv⟩ := hw
      obtain ⟨x,y,rfl,hx,hy⟩ := hv
      obtain ⟨z,rfl,hz⟩ := hy
      obtain ⟨u,t,rfl,hu,ht⟩ := hz
      have ht' : t=[] := ht
      subst t
      have hx' : x∈Balanced := by simpa [balanceOnlyFamily] using hx
      have hu' : u∈Balanced := by simpa [balanceOnlyFamily] using hu
      have h := balanced_append (balanced_wrap hx').1 hu'
      simpa only [List.append_nil,List.nil_append,List.cons_append,List.append_assoc] using h
    · obtain ⟨v,rfl,hv⟩ := hw
      obtain ⟨x,y,rfl,hx,hy⟩ := hv
      obtain ⟨z,rfl,hz⟩ := hy
      obtain ⟨u,t,rfl,hu,ht⟩ := hz
      have ht' : t=[] := ht
      subst t
      have hx' : x∈Balanced := by simpa [balanceOnlyFamily] using hx
      have hu' : u∈Balanced := by simpa [balanceOnlyFamily] using hu
      have h := balanced_append (balanced_wrap hx').2 hu'
      simpa only [List.append_nil,List.nil_append,List.cons_append,List.append_assoc] using h
  · simp [balanceOnlyFamily,hA]

theorem positive_Q_sound : LeastClosedLanguage positiveRules Q ⊆ Balanced := by
  intro w hw
  have h := leastClosed_subset positiveRules balanceOnlyFamily_closed Q hw
  simpa [balanceOnlyFamily] using h

/-- If t outnumbers s, split at a t preceded by an equal-count
prefix. The second recursive split is strictly shorter too. -/
theorem binary_first_crossing (s t : Letter) (hne : s≠t)
    (w : Word Letter) (hw : ∀ x∈w, x=s ∨ x=t)
    (hc : w.count s < w.count t) :
    ∃ p q : Word Letter, w=p++[t]++q ∧ p.count s=p.count t := by
  have aux : ∀ n : Nat, ∀ w : Word Letter, w.length=n →
      (∀ x∈w, x=s ∨ x=t) → w.count s < w.count t →
      ∃ p q : Word Letter, w=p++[t]++q ∧ p.count s=p.count t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hw hc
      cases w with
      | nil => simp at hc
      | cons x xs =>
        have hx := hw x (by simp)
        have hxs : ∀ y∈xs, y=s ∨ y=t :=
          fun y hy => hw y (List.mem_cons_of_mem _ hy)
        rcases hx with hxs_eq | hxt_eq
        · subst x
          have hc' : xs.count s < xs.count t := by
            simp [hne,Ne.symm hne] at hc
            omega
          obtain ⟨p,q,he,hp⟩ := ih xs.length (by simp at hlen; omega) xs rfl hxs hc'
          have hq : ∀ y∈q, y=s ∨ y=t := by
            intro y hy
            apply hxs y
            rw [he]
            exact List.mem_append.mpr (Or.inr hy)
          have hcq : q.count s < q.count t := by
            rw [he] at hc
            simp [List.count_append,hne,Ne.symm hne] at hc
            omega
          obtain ⟨p',q',he',hp'⟩ := ih q.length (by
            have hh := congrArg List.length he
            simp only [List.length_append,List.length_singleton] at hh
            simp at hlen
            omega) q rfl hq hcq
          refine ⟨s::(p++[t]++p'),q',?_,?_⟩
          · rw [he,he']
            simp only [List.append_assoc,List.cons_append]
          · simp [List.count_append,hne,Ne.symm hne,hp,hp',Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
        · subst x
          exact ⟨[],xs,rfl,by simp⟩
  exact aux w.length w rfl hw hc

theorem positive_Q_generate (w : Word Letter) (hw : w∈Balanced) :
    w∈LeastClosedLanguage positiveRules Q := by
  have aux : ∀ n : Nat, ∀ w : Word Letter, w.length=n →
      w∈Balanced → w∈LeastClosedLanguage positiveRules Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hw
      cases w with
      | nil => exact derive_literal positiveRules Q [] (by simp [positiveRules,positiveRhs])
      | cons s xs =>
        have hs := hw.1 s (by simp)
        have hx : xs∈V0 := fun y hy => hw.1 y (List.mem_cons_of_mem _ hy)
        rcases hs with rfl | rfl
        · have hc : xs.count a < xs.count b := by
            have h := hw.2
            simp at h
            omega
          obtain ⟨p,q,he,hp⟩ := binary_first_crossing a b (by decide) xs hx hc
          have hp0 : p∈V0 := by
            intro y hy
            apply hx y
            rw [he]
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hy)))
          have hq0 : q∈V0 := by
            intro y hy
            apply hx y
            rw [he]
            exact List.mem_append.mpr (Or.inr hy)
          have hq : q.count a=q.count b := by
            have h := hw.2
            rw [he] at h
            simp [List.count_append,hp] at h
            omega
          have dp := ih p.length (by
            have hh := congrArg List.length he
            simp only [List.length_append,List.length_singleton] at hh
            simp at hlen
            omega) p rfl ⟨hp0,hp⟩
          have dq := ih q.length (by
            have hh := congrArg List.length he
            simp only [List.length_append,List.length_singleton] at hh
            simp at hlen
            omega) q rfl ⟨hq0,hq⟩
          rw [he]
          have hR : RhsRealizes (LeastClosedLanguage positiveRules)
              [Sum.inr a,Sum.inl Q,Sum.inr b,Sum.inl Q] (a::(p++[b]++q)) := by
            exact ⟨p++[b]++q,rfl,⟨p,b::q,by simp [List.append_assoc],dp,
              ⟨q,rfl,⟨q,[],by simp,dq,rfl⟩⟩⟩⟩
          exact leastClosed_closed positiveRules Q ⟨_,by simp [positiveRules,positiveRhs],hR⟩
        · have hc : xs.count b < xs.count a := by
            have h := hw.2
            simp at h
            omega
          obtain ⟨p,q,he,hp⟩ := binary_first_crossing b a (by decide) xs
            (fun y hy => (hx y hy).symm) hc
          have hp0 : p∈V0 := by
            intro y hy
            apply hx y
            rw [he]
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hy)))
          have hq0 : q∈V0 := by
            intro y hy
            apply hx y
            rw [he]
            exact List.mem_append.mpr (Or.inr hy)
          have hq : q.count a=q.count b := by
            have h := hw.2
            rw [he] at h
            simp [List.count_append,hp] at h
            omega
          have dp := ih p.length (by
            have hh := congrArg List.length he
            simp only [List.length_append,List.length_singleton] at hh
            simp at hlen
            omega) p rfl ⟨hp0,hp.symm⟩
          have dq := ih q.length (by
            have hh := congrArg List.length he
            simp only [List.length_append,List.length_singleton] at hh
            simp at hlen
            omega) q rfl ⟨hq0,hq⟩
          rw [he]
          have hR : RhsRealizes (LeastClosedLanguage positiveRules)
              [Sum.inr b,Sum.inl Q,Sum.inr a,Sum.inl Q] (b::(p++[a]++q)) := by
            exact ⟨p++[a]++q,rfl,⟨p,a::q,by simp [List.append_assoc],dp,
              ⟨q,rfl,⟨q,[],by simp,dq,rfl⟩⟩⟩⟩
          exact leastClosed_closed positiveRules Q ⟨_,by simp [positiveRules,positiveRhs],hR⟩
  exact aux w.length w rfl hw

theorem positive_Q_yield : LeastClosedLanguage positiveRules Q=positiveYield Q :=
  Set.Subset.antisymm positive_Q_sound (fun w hw => positive_Q_generate w hw)

end KuriyamaMathlib.WeakFCPWitness
