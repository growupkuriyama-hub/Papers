import KuriyamaMathlib.Families.WeakFCPDiagonal

/-! The frame-shape obligation in KY2017 Lemma 13 follows already
from a single dollar-containing yield. It does not require the two
independent pumping loops. Keep this separate from category shape. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter

theorem V_left_of_append {x y : Word Letter} (h : x++y ∈ V) : x∈V :=
  fun t ht => h t (List.mem_append.mpr (Or.inl ht))

theorem V0_right_of_append {x y : Word Letter} (h : x++y ∈ V0) : y∈V0 :=
  fun t ht => h t (List.mem_append.mpr (Or.inr ht))

theorem eraseHash_reverse_V0 {x : Word Letter} (hx : x∈V) :
    (eraseHash x).reverse∈V0 := by
  intro t ht
  have hm := List.mem_filter.mp (List.mem_reverse.mp ht)
  rcases hx t hm.1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · subst t
    simp at hm

theorem dollar_free_V (x : Word Letter) (hx : x∈V) : dollar∉x :=
  V_excludes hx dollar (by decide) (by decide) (by decide)

theorem dollar_free_V0 (x : Word Letter) (hx : x∈V0) : dollar∉x :=
  dollar_free_V x (V0_subset_V hx)

theorem dollar_free_tail (k l : Nat) : dollar∉percentTail k l := by
  simp [percentTail,powWord,List.mem_append]

def DollarTail (v : Word Letter) : Prop :=
  v∈V0 ∨ ∃ z∈V0, ∃ k l : Nat, v=z++percentTail k l

theorem dollar_free_DollarTail {v : Word Letter} (hv : DollarTail v) : dollar∉v := by
  rcases hv with h | ⟨z,hz,k,l,rfl⟩
  · exact dollar_free_V0 v h
  · simp [List.mem_append,dollar_free_V0 z hz,dollar_free_tail k l]

theorem dollar_word_shape (w : Word Letter) (hw : w∈Lprime) (hd : dollar∈w) :
    ∃ u∈V, ∃ v : Word Letter, DollarTail v ∧ w=u++[dollar]++v := by
  change w ∈ (((L1 ∪ L2) ∪ L3) ∪ L4) ∪ L5 at hw
  rcases hw with (((h | h) | h) | h) | h
  · obtain ⟨u,hu,rfl⟩ := h
    exact ⟨u,hu,(eraseHash u).reverse,Or.inl (eraseHash_reverse_V0 hu),rfl⟩
  · obtain ⟨u,hu,y,hy,z,hz,i,j,_,rfl⟩ := h
    simp [List.mem_append,powWord,dollar_free_V0 u hu,
      dollar_free_V y (hashTail_subset_V hy),dollar_free_V0 z hz] at hd
  · obtain ⟨u,hu,y,hy,z,hz,i,j,_,rfl⟩ := h
    simp [List.mem_append,powWord,dollar_free_V0 u hu,
      dollar_free_V y (hashTail_subset_V hy),dollar_free_V0 z hz] at hd
  · obtain ⟨u,hu,z,hz,k,l,rfl⟩ := h
    exact ⟨u,hu,z++percentTail k l,Or.inr ⟨z,hz,k,l,rfl⟩,
      by simp only [percentTail,List.append_assoc]⟩
  · obtain ⟨u,hu,z,hz,i,j,k,l,_,rfl⟩ := h
    simp [List.mem_append,powWord,dollar_free_V u hu,dollar_free_V0 z hz] at hd

/-- Unique cut at the first occurrence of a separator. -/
theorem separator_split {β : Type*} (m : β) (x y x' y' : List β)
    (hx : m∉x) (hx' : m∉x')
    (he : x++[m]++y=x'++[m]++y') : x=x' ∧ y=y' := by
  induction x generalizing x' with
  | nil =>
    cases x' with
    | nil =>
      exact ⟨rfl,(List.cons.inj he).2⟩
    | cons a xs =>
      have h : m=a := (List.cons.inj he).1
      exact False.elim (hx' (by simp [← h]))
  | cons a xs ih =>
    cases x' with
    | nil =>
      have h : a=m := (List.cons.inj he).1
      exact False.elim (hx (by simp [h]))
    | cons b ys =>
      have h : a=b ∧ xs++[m]++y=ys++[m]++y' := List.cons.inj he
      obtain ⟨hxs,hy⟩ := ih ys
        (fun hm => hx (List.mem_cons_of_mem _ hm))
        (fun hm => hx' (List.mem_cons_of_mem _ hm)) h.2
      exact ⟨by rw [h.1,hxs],hy⟩

theorem tail_drop_V0_prefix (x q : Word Letter) (hx : x∈V0)
    (h : DollarTail (x++q)) : DollarTail q := by
  rcases h with h | ⟨z,hz,k,l,he⟩
  · exact Or.inl (V0_right_of_append h)
  · induction x generalizing z with
    | nil =>
      exact Or.inr ⟨z,hz,k,l,by simpa using he⟩
    | cons a xs ih =>
      cases z with
      | nil =>
        have ha : a=Letter.a ∨ a=Letter.b := hx a (by simp)
        cases k with
        | zero =>
          have e : a=percent := (List.cons.inj (by simpa [percentTail,powWord] using he :
            a::(xs++q)=percent::powWord f l)).1
          rcases ha with h | h <;> cases (h.symm.trans e)
        | succ k =>
          have e : a=c := (List.cons.inj (by simpa [percentTail,powWord,List.replicate_succ] using he :
            a::(xs++q)=c::(powWord c k++[percent]++powWord f l))).1
          rcases ha with h | h <;> cases (h.symm.trans e)
      | cons b zs =>
        have hh : xs++q=zs++percentTail k l := (List.cons.inj he).2
        exact ih (fun a ha => hx a (List.mem_cons_of_mem _ ha)) zs
          (fun a ha => hz a (List.mem_cons_of_mem _ ha)) hh

theorem dollar_yield_frame_shape (K : Set (Word Letter))
    (u z : Word Letter) (hu : u∈V) (hz : z∈V0)
    (hw : u++[dollar]++z∈K) :
    ∀ C∈frames Lprime K, OldFrameShape C := by
  intro C hC
  have hm := hC _ hw
  have hd : dollar∈C.1++(u++[dollar]++z)++C.2 := by
    simp [List.mem_append]
  obtain ⟨v,hv,t,ht,he⟩ := dollar_word_shape _ hm hd
  have he' : (C.1++u)++[dollar]++(z++C.2)=v++[dollar]++t := by
    simpa only [List.append_assoc] using he
  have hc := congrArg (fun w : Word Letter => w.count dollar) he'
  have h0 : v.count dollar=0 := List.count_eq_zero.mpr (dollar_free_V v hv)
  have h1 : t.count dollar=0 := List.count_eq_zero.mpr (dollar_free_DollarTail ht)
  have hcounts : (C.1++u).count dollar + 1 + (z++C.2).count dollar=1 := by
    simpa [List.count_append,h0,h1,Nat.add_assoc] using hc
  have hx : dollar∉C.1++u := List.count_eq_zero.mp (by omega)
  obtain ⟨hp,hq⟩ := separator_split dollar (C.1++u) (z++C.2) v t hx
    (dollar_free_V v hv) he'
  have hp' : C.1++u∈V := hp.symm ▸ hv
  have hq' : DollarTail (z++C.2) := hq.symm ▸ ht
  exact ⟨V_left_of_append hp',tail_drop_V0_prefix z C.2 hz hq'⟩

end KuriyamaMathlib.WeakFCPWitness
