import KuriyamaMathlib.Families.WeakFCPPositiveF

/-! Shared prefix generation for S2 and S3. The favored letter
may be a or b. Balanced prefixes use Q; strict surplus can
be peeled or split at the opposite first-crossing. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem positive_prepend_nt (A B : PositiveNT) (w x : Word Letter)
    (hr : positiveRules A [Sum.inl B,Sum.inl A])
    (hw : w∈LeastClosedLanguage positiveRules B)
    (hx : x∈LeastClosedLanguage positiveRules A) :
    w++x∈LeastClosedLanguage positiveRules A := by
  have hR : RhsRealizes (LeastClosedLanguage positiveRules)
      [Sum.inl B,Sum.inl A] (w++x) :=
    ⟨w,x,rfl,hw,⟨x,[],by simp,hx,rfl⟩⟩
  exact leastClosed_closed positiveRules A ⟨_,hr,hR⟩

theorem positive_surplus_prefix (A : PositiveNT) (s t : Letter)
    (hne : s≠t) (hs : (s=a ∧ t=b) ∨ (s=b ∧ t=a))
    (hrQ : positiveRules A [Sum.inl Q,Sum.inl A])
    (hrs : positiveRules A (wrapRhs A [s] []))
    (x : Word Letter) (hx : x∈LeastClosedLanguage positiveRules A)
    (w : Word Letter) (hw : ∀ c∈w, c=s ∨ c=t)
    (hc : w.count t≤w.count s) :
    w++x∈LeastClosedLanguage positiveRules A := by
  have aux : ∀ n : Nat, ∀ w : Word Letter, w.length=n →
      (∀ c∈w, c=s ∨ c=t) → w.count t≤w.count s →
      w++x∈LeastClosedLanguage positiveRules A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hw hc
      have hw0 : w∈V0 := by
        intro c h
        rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hw c h
        · exact (hw c h).symm
      by_cases heq : w.count s=w.count t
      · have hbal : w∈Balanced := by
          refine ⟨hw0,?_⟩
          rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact heq
          · exact heq.symm
        exact positive_prepend_nt A Q w x hrQ (positive_Q_generate w hbal) hx
      cases w with
      | nil => exact hx
      | cons c w =>
        have hcw := hw c (by simp)
        have hw' : ∀ d∈w, d=s ∨ d=t := fun d hd => hw d (List.mem_cons_of_mem _ hd)
        rcases hcw with hcs | hct
        · subst c
          have hc' : w.count t≤w.count s := by
            simp [hne,Ne.symm hne] at hc heq
            omega
          have h := ih w.length (by simp at hlen; omega) w rfl hw' hc'
          have h' := derive_wrap positiveRules A A [s] [] _ hrs h
          simpa only [List.singleton_append,List.nil_append,List.append_nil,List.cons_append] using h'
        · subst c
          have hc' : w.count t < w.count s := by
            simp [hne,Ne.symm hne] at hc
            omega
          obtain ⟨p,q,he,hp⟩ := binary_first_crossing t s hne.symm w
            (fun d hd => (hw' d hd).symm) hc'
          have hq : ∀ d∈q, d=s ∨ d=t := by
            intro d hd
            apply hw' d
            rw [he]
            exact List.mem_append.mpr (Or.inr hd)
          have hqc : q.count t≤q.count s := by
            rw [he] at hc
            simp [List.count_append,hne,Ne.symm hne,hp] at hc
            omega
          have hp0 : (t::(p++[s]))∈V0 := by
            intro d hd
            apply hw0 d
            rw [he]
            rcases List.mem_cons.mp hd with h | h
            · exact List.mem_cons.mpr (Or.inl h)
            · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))
          have hbal : (t::(p++[s]))∈Balanced := by
            refine ⟨hp0,?_⟩
            rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
              simp [List.count_append,hp,Nat.add_comm,Nat.add_assoc]
          have h := ih q.length (by
            have hh := congrArg List.length he
            simp only [List.length_append,List.length_singleton] at hh
            simp at hlen
            omega) q rfl hq hqc
          have h' := positive_prepend_nt A Q _ _ hrQ (positive_Q_generate _ hbal) h
          rw [he]
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using h'
  exact aux w.length w rfl hw hc

theorem positive_S2_prefix (w x : Word Letter) (hw : w∈V0)
    (hc : w.count b≤w.count a) (hx : x∈LeastClosedLanguage positiveRules S2) :
    w++x∈LeastClosedLanguage positiveRules S2 :=
  positive_surplus_prefix S2 a b (by decide) (Or.inl ⟨rfl,rfl⟩)
    (by simp [positiveRules,positiveRhs]) (by simp [positiveRules,positiveRhs])
    x hx w hw hc

theorem positive_S3_prefix (w x : Word Letter) (hw : w∈V0)
    (hc : w.count a≤w.count b) (hx : x∈LeastClosedLanguage positiveRules S3) :
    w++x∈LeastClosedLanguage positiveRules S3 :=
  positive_surplus_prefix S3 b a (by decide) (Or.inr ⟨rfl,rfl⟩)
    (by simp [positiveRules,positiveRhs]) (by simp [positiveRules,positiveRhs])
    x hx w (fun d hd => (hw d hd).symm) hc

theorem positive_hash_prefix (A : PositiveNT)
    (hr : positiveRules A [Sum.inl F,Sum.inl A])
    (y x : Word Letter) (hy : y∈HashTail)
    (hx : x∈LeastClosedLanguage positiveRules A) :
    y++x∈LeastClosedLanguage positiveRules A := by
  by_cases he : y=[]
  · simpa [he] using hx
  · obtain ⟨blocks,hblocks,rfl⟩ := hy
    cases blocks with
    | nil => simp at he
    | cons v vs =>
      have hv := V0_subset_V (hblocks v (by simp))
      have htail : (vs.map (fun x => hash::x)).flatten∈V :=
        hashTail_subset_V ⟨vs,fun w hw => hblocks w (List.mem_cons_of_mem _ hw),rfl⟩
      have hF : ((v::vs).map (fun x => hash::x)).flatten∈LeastClosedLanguage positiveRules F := by
        rw [positive_F_yield]
        exact ⟨[],balanced_nil,v++(vs.map (fun x => hash::x)).flatten,
          V_append _ _ hv htail,rfl⟩
      exact positive_prepend_nt A F _ x hr hF hx

end KuriyamaMathlib.WeakFCPWitness
