import P11.CFGIntervalReplay
import P11.CFGReachableTrim

/-! Locating long actual subderivations inside a half-open lot.
A frontier member now returns its original reaching context. -/

namespace P11.FixedTyping.BinaryCFG.CutFrontier

variable {N A : Type*} {G : BinaryCFG N A} {T : ℕ}

theorem location_focus (short : ShortChoice G T) (cuts : Finset ℕ)
    {X : N} (p : Parse G X) (base : ℕ) {x : Located G}
    (h : x ∈ locations short cuts p base) :
    ∃ c : ParseContext G x.2.1 X, c.plug x.2.2.before = p ∧
      x.1 = base+c.prefixWord.length := by
  induction p generalizing base with
  | leaf h₀ =>
    simp only [locations,List.mem_singleton] at h
    subst x
    exact ⟨.hole,rfl,rfl⟩
  | unit h₀ p ih =>
    simp only [locations] at h
    split at h
    · obtain ⟨c,h₁,h₂⟩ := ih base h
      exact ⟨.unit h₀ c,by simp only [ParseContext.plug,h₁],h₂⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨.hole,rfl,rfl⟩
  | fork h₀ p q ih₁ ih₂ =>
    simp only [locations] at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨c,he,hw⟩ := ih₁ base h
        exact ⟨.left h₀ c q,by simp only [ParseContext.plug,he],hw⟩
      · obtain ⟨c,he,hw⟩ := ih₂ (base+p.yield.length) h
        exact ⟨.right h₀ p c,by simp only [ParseContext.plug,he],
          by simpa only [ParseContext.prefixWord,List.length_append,Nat.add_assoc] using hw⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨.hole,rfl,rfl⟩

private theorem ordinary_width_le (xs : List (Located G)) {J : ℕ}
    (h : ∀ x ∈ xs,x.width ≤ J) : (spelling xs false).length ≤ xs.length*J := by
  induction xs with
  | nil => simp [spelling]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hw : (x.2.word false).length=x.width := rfl
    simp only [spelling,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,hw] at *
    omega

theorem exists_large_subtree (short : ShortChoice G T) {X : N}
    (p : Parse G X) {base l r : ℕ} (hl : base≤l) (hlr : l≤r)
    (hr : r≤base+p.yield.length) {J : ℕ} (hlong : (2*p.height+1)*J<r-l) :
    ∃ (Y : N) (q : Parse G Y) (c : ParseContext G Y X),
      c.plug q = p ∧ l≤base+c.prefixWord.length ∧
        base+c.prefixWord.length+q.yield.length≤r ∧ J<q.yield.length := by
  obtain ⟨as,bs,cs,he,ha,hb,hc⟩ := between_cuts short p hl hlr hr
  have hcard : (interior {l,r} base p.yield.length).card ≤ 2 := calc
    _ ≤ ({l,r} : Finset ℕ).card := Finset.card_filter_le _ _
    _ ≤ 2 := by simpa only [Finset.card_singleton] using
      Finset.card_insert_le l ({r} : Finset ℕ)
  have hnum := (count short {l,r} p base).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right p.height hcard) 1)
  simp only [he,List.length_append] at hnum
  have hlim : bs.length≤2*p.height+1 := by omega
  have hw := hb.old_width
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ bs, J<x.width := by
    by_contra hn
    push_neg at hn
    have h := (ordinary_width_le bs hn).trans (Nat.mul_le_mul_right J hlim)
    omega
  have hloc : x ∈ locations short {l,r} p base := by
    rw [he]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  obtain ⟨c,hp,he'⟩ := location_focus short _ p base hloc
  obtain ⟨hb₁,hb₂⟩ := hb.mem hx
  refine ⟨x.2.1,x.2.2.before,c,hp,?_,?_,hx'⟩
  · rwa [← he']
  · rwa [← he']

theorem min_band_subtree {X : N} (p : Parse G X) {J : ℕ}
    (hJ : 0<J) (hp : J<p.yield.length) :
    ∃ (Z : N) (q : Parse G Z) (c : ParseContext G Z X),
      c.plug q=p ∧ J<q.yield.length ∧ q.yield.length≤2*J := by
  induction p with
  | leaf h =>
    simp only [Parse.yield,List.length_singleton] at hp
    omega
  | unit h p ih =>
    obtain ⟨Z,q,c,he,hq,hq'⟩ := ih hp
    exact ⟨Z,q,.unit h c,by simp only [ParseContext.plug,he],hq,hq'⟩
  | @fork X Y Z h p q ih₁ ih₂ =>
    by_cases h₁ : J<p.yield.length
    · obtain ⟨Z',w,c,he,hw,hw'⟩ := ih₁ h₁
      exact ⟨Z',w,.left h c q,by simp only [ParseContext.plug,he],hw,hw'⟩
    · by_cases h₂ : J<q.yield.length
      · obtain ⟨Z',w,c,he,hw,hw'⟩ := ih₂ h₂
        exact ⟨Z',w,.right h p c,by simp only [ParseContext.plug,he],hw,hw'⟩
      · refine ⟨X,.fork h p q,.hole,rfl,hp,?_⟩
        simp only [Parse.yield,List.length_append]
        omega


private theorem compose_prefix {X Y Z : N} (c : ParseContext G Y X)
    (d : ParseContext G Z Y) :
    (c.compose d).prefixWord=c.prefixWord++d.prefixWord := by
  induction c <;> simp [ParseContext.compose,ParseContext.prefixWord,List.append_assoc, *]

private theorem compose_plug {X Y Z : N} (c : ParseContext G Y X)
    (d : ParseContext G Z Y) (p : Parse G Z) :
    (c.compose d).plug p = c.plug (d.plug p) := by
  induction c <;> simp [ParseContext.compose,ParseContext.plug, *]

/-- In a sufficiently long lot, one actual subtree has size in
`(J,2J]` and lies completely inside the lot. -/
theorem exists_band_in_lot (short : ShortChoice G T) {X : N}
    (p : Parse G X) {base l r : ℕ} (hl : base≤l) (hlr : l≤r)
    (hr : r≤base+p.yield.length) {J : ℕ} (hJ : 0<J)
    (hlong : (2*p.height+1)*J<r-l) :
    ∃ (Y : N) (q : Parse G Y) (c : ParseContext G Y X),
      c.plug q = p ∧ l≤base+c.prefixWord.length ∧
        base+c.prefixWord.length+q.yield.length≤r ∧
        J<q.yield.length ∧ q.yield.length≤2*J := by
  obtain ⟨Y,s,c,hc,ha,hb,hs⟩ := exists_large_subtree short p hl hlr hr hlong
  obtain ⟨Z,q,d,he,hq,hq'⟩ := min_band_subtree s hJ hs
  have hw := congrArg List.length ((d.plug_yield q).symm.trans (congrArg Parse.yield he))
  simp only [List.length_append] at hw
  refine ⟨Z,q,c.compose d,by rw [compose_plug,he,hc],?_,?_,hq,hq'⟩
  · rw [compose_prefix,List.length_append]
    omega
  · rw [compose_prefix,List.length_append]
    omega

end P11.FixedTyping.BinaryCFG.CutFrontier
