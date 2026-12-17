import P11.CFGIntervalFrontier

/-! The frontier gives an exact, gapless tiling of the old word.
Thus splits at declared cuts yield disjoint independently selectable
groups, even if none of the cuts is a subtree boundary. -/

namespace P11.FixedTyping.BinaryCFG.CutFrontier

variable {N A : Type*} {G : BinaryCFG N A} {T : ℕ}

def Tiles : ℕ → ℕ → List (Located G) → Prop
  | lo, hi, [] => lo=hi
  | lo, hi, x::xs => x.1=lo ∧ Tiles (lo+x.width) hi xs

theorem Tiles.append {l m r : ℕ} {xs ys : List (Located G)}
    (h : Tiles l m xs) (h' : Tiles m r ys) : Tiles l r (xs++ys) := by
  induction xs generalizing l with
  | nil => exact (show l=m from h) ▸ h'
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

theorem Tiles.mem {l r : ℕ} {xs : List (Located G)}
    (h : Tiles l r xs) {x : Located G} (hx : x ∈ xs) :
    l ≤ x.1 ∧ x.1+x.width ≤ r := by
  have le {a b : ℕ} {ys : List (Located G)} (hy : Tiles a b ys) : a ≤ b := by
    induction ys generalizing a with
    | nil => exact (show a=b from hy).le
    | cons y ys ih => exact (Nat.le_add_right _ _).trans (ih hy.2)
  induction xs generalizing l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hxy
    · exact ⟨h.1.ge,by rw [h.1]; exact le h.2⟩
    · obtain ⟨h₁,h₂⟩ := ih h.2 hxy
      exact ⟨by omega,h₂⟩

theorem locations_tile (short : ShortChoice G T) (cuts : Finset ℕ)
    {X : N} (p : Parse G X) (base : ℕ) :
    Tiles base (base+p.yield.length) (locations short cuts p base) := by
  induction p generalizing base with
  | leaf h => exact ⟨rfl,rfl⟩
  | unit h p ih =>
    simp only [locations,Parse.yield]
    split
    · exact ih base
    · exact ⟨rfl,rfl⟩
  | fork h p q ih₁ ih₂ =>
    simp only [locations,Parse.yield,List.length_append]
    split
    · simpa only [Nat.add_assoc] using (ih₁ base).append (ih₂ (base+p.yield.length))
    · refine ⟨rfl,?_⟩
      change base+(p.yield++q.yield).length = base+(p.yield.length+q.yield.length)
      rw [List.length_append]

/-- A cut internal to the whole word, but not internal to a slot,
is exactly a boundary in the tiling. -/
theorem Tiles.split {l r c : ℕ} {xs : List (Located G)}
    (h : Tiles l r xs) (hl : l ≤ c) (hr : c ≤ r)
    (hc : ∀ x ∈ xs, ¬ (x.1<c ∧ c<x.1+x.width)) :
    ∃ as bs, xs=as++bs ∧ Tiles l c as ∧ Tiles c r bs := by
  induction xs generalizing l with
  | nil =>
    have h' : l=r := h
    have hl' : l=c := by omega
    have hr' : c=r := by omega
    exact ⟨[],[],rfl,hl',hr'⟩
  | cons x xs ih =>
    by_cases he : l=c
    · exact ⟨[],x::xs,rfl,he,he ▸ h⟩
    · have hx := hc x (List.mem_cons_self)
      have hxl : x.1=l := h.1
      have hcp : l+x.width ≤ c := by omega
      obtain ⟨as,bs,hab,ha,hb⟩ := ih h.2 hcp (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      exact ⟨x::as,bs,by simp only [List.cons_append,hab],⟨h.1,ha⟩,hb⟩

def spelling (xs : List (Located G)) (b : Bool) : List A := xs.flatMap (fun x => x.2.word b)

theorem spelling_length_le {xs : List (Located G)}
    (h : ∀ x ∈ xs, (x.2.word true).length ≤ T) :
    (spelling xs true).length ≤ xs.length*T := by
  induction xs with
  | nil => simp [spelling]
  | cons x xs ih =>
    have hl := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [spelling,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem location_not_cross_cut (short : ShortChoice G T) {cuts : Finset ℕ} {c : ℕ}
    (hc : c ∈ cuts) {X : N} (p : Parse G X) (base : ℕ) {x : Located G}
    (hx : x ∈ locations short cuts p base) :
    ¬ (x.1<c ∧ c<x.1+x.width) := by
  intro h
  exact (bounds short cuts p base hx).2.2.1
    ⟨c,Finset.mem_filter.mpr ⟨hc,h⟩⟩

/-- Split at both cuts. The middle occupies the specified interval,
and all three parts consist of entire, replaceable subtrees. -/
theorem between_cuts (short : ShortChoice G T) {X : N}
    (p : Parse G X) {base l r : ℕ} (hl : base≤l) (hlr : l≤r)
    (hr : r≤base+p.yield.length) :
    ∃ as bs cs, locations short {l,r} p base=as++bs++cs ∧
      Tiles base l as ∧ Tiles l r bs ∧ Tiles r (base+p.yield.length) cs := by
  let xs := locations short {l,r} p base
  have hall : Tiles base (base+p.yield.length) xs := locations_tile _ _ _ _
  have hn₁ : ∀ x ∈ xs, ¬(x.1<l ∧ l<x.1+x.width) :=
    fun _ hx => location_not_cross_cut short (by simp) p base hx
  have hn₂ : ∀ x ∈ xs, ¬(x.1<r ∧ r<x.1+x.width) :=
    fun _ hx => location_not_cross_cut short (by simp) p base hx
  obtain ⟨as,rt,he,ha,hrt⟩ := hall.split hl (hlr.trans hr) hn₁
  obtain ⟨bs,cs,he',hb,hc⟩ := hrt.split hlr hr (fun x hx =>
    hn₂ x (by rw [he]; exact List.mem_append_right _ hx))
  exact ⟨as,bs,cs,he.trans (by rw [he',List.append_assoc]),ha,hb,hc⟩


theorem Tiles.old_width {l r : ℕ} {xs : List (Located G)}
    (h : Tiles l r xs) : l+(spelling xs false).length=r := by
  induction xs generalizing l with
  | nil => simpa [spelling] using (show l=r from h)
  | cons x xs ih =>
    have hz := ih h.2
    have he : (x.2.word false).length=x.width := rfl
    simp only [spelling,List.flatMap_cons,List.length_append,he]
    simpa only [spelling,Nat.add_assoc] using hz

theorem spelling_eq_of_selection {xs : List (Located G)} (sel : ℕ → Bool) {b : Bool}
    (h : ∀ x ∈ xs, sel x.1=b) :
    (xs.flatMap (fun x => x.2.word (sel x.1)))=spelling xs b :=
  List.flatMap_congr (fun x hx => by rw [h x hx])

/-- Two arbitrary cuts give three independently switchable regions.
If all three regions are replaced, their total length is at most
`(2*height+1)*T`; in particular the same bound holds for the
middle alone, or for both exteriors while keeping the middle intact. -/
theorem replay_between_cuts (short : ShortChoice G T) {X : N}
    (p : Parse G X) {base l r : ℕ} (hl : base≤l) (hlr : l≤r)
    (hr : r≤base+p.yield.length) :
    ∃ as bs cs : List (Located G),
      base+(spelling as false).length=l ∧ l+(spelling bs false).length=r ∧
      r+(spelling cs false).length=base+p.yield.length ∧
      p.yield=spelling as false++spelling bs false++spelling cs false ∧
      (∀ u v w : Bool, ∃ q : Parse G X,
        q.yield=spelling as u++spelling bs v++spelling cs w) ∧
      (spelling as true).length+(spelling bs true).length+(spelling cs true).length ≤
        (2*p.height+1)*T := by
  obtain ⟨as,bs,cs,he,ha,hb,hc⟩ := between_cuts short p hl hlr hr
  refine ⟨as,bs,cs,ha.old_width,hb.old_width,hc.old_width,?_,?_,?_⟩
  · rw [← replay_old short ({l,r} : Finset ℕ) p base, replay_yield, he]
    simp only [spelling,List.flatMap_append]
  · intro u v w
    let test : ℕ → Bool := fun i => if i<l then u else if i<r then v else w
    refine ⟨replay short {l,r} test p base,?_⟩
    rw [replay_yield,he,List.flatMap_append,List.flatMap_append]
    have h₁ : ∀ x ∈ as, test x.1=u := by
      intro x hx
      have hx' := (ha.mem hx).2
      have hpos := x.width_pos
      exact if_pos (by omega)
    have h₂ : ∀ x ∈ bs, test x.1=v := by
      intro x hx
      obtain ⟨hl',hr'⟩ := hb.mem hx
      have hpos := x.width_pos
      exact (if_neg (by omega)).trans (if_pos (by omega))
    have h₃ : ∀ x ∈ cs, test x.1=w := by
      intro x hx
      have hr' := (hc.mem hx).1
      exact (if_neg (by omega)).trans (if_neg (by omega))
    rw [spelling_eq_of_selection test h₁,spelling_eq_of_selection test h₂,
      spelling_eq_of_selection test h₃]
  · have hT : ∀ x ∈ as++bs++cs, (x.2.word true).length ≤ T := by
      intro x hx
      apply (bounds short {l,r} p base (x:=x) ?_).2.2.2
      simpa only [he] using hx
    have hslots := count short ({l,r} : Finset ℕ) p base
    have hcard : (interior {l,r} base p.yield.length).card ≤ 2 := calc
      _ ≤ ({l,r} : Finset ℕ).card := Finset.card_filter_le _ _
      _ ≤ 2 := by
        simpa only [Finset.card_singleton] using
          Finset.card_insert_le l ({r} : Finset ℕ)
    have hs := hslots.trans (Nat.add_le_add_right (Nat.mul_le_mul_right p.height hcard) 1)
    have ht := spelling_length_le hT
    simp only [spelling,List.flatMap_append,List.length_append] at ht
    rw [he,List.length_append,List.length_append] at hs
    exact ht.trans (Nat.mul_le_mul_right T hs)

end P11.FixedTyping.BinaryCFG.CutFrontier
