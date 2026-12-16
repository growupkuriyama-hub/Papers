import P13.WidthSlot
import P13.PrefixPairReturn

/-! Genuine ordinary shortest yields and independently selectable
whole-subtree cover changes for the one-decomposition lemma. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod CutFrontier

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}

def ParseChange.Ordinary {l r : ℕ} (c : ParseChange p l r) : Prop :=
  ∀ x∈c.edits, ∀ q : Parse G x.2.1, x.2.2.after.yield.length≤q.yield.length

theorem ParseChange.Ordinary.append {l m r : ℕ}
    {c : ParseChange p l m} {d : ParseChange p m r}
    (hc : c.Ordinary) (hd : d.Ordinary) (hm : l≤m) (hr : m≤r) :
    (c.append d hm hr).Ordinary := by
  intro x hx q
  exact (List.mem_append.mp hx).elim (fun h => hc x h q) (fun h => hd x h q)

theorem ParseChange.ordinary_unchanged (p : Parse G X) (l r : ℕ) :
    (ParseChange.unchanged p l r).Ordinary := by simp [ParseChange.Ordinary,ParseChange.unchanged]

private theorem exists_shortest {Y : N} (p : Parse G Y) :
    ∃ q : Parse G Y, ∀ u : Parse G Y, q.yield.length≤u.yield.length := by
  classical
  let h : ∃ n : ℕ, ∃ v : Parse G Y, v.yield.length=n := ⟨_,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec h
  exact ⟨q,fun u => hq.trans_le (Nat.find_min' h ⟨u,rfl⟩)⟩

noncomputable def optimalChoice {τ : ℕ} (bound : ShortChoice G τ) : ShortChoice G τ :=
  fun x => ⟨Classical.choose (exists_shortest x),
    (Classical.choose_spec (exists_shortest x) (bound x).val).trans (bound x).property⟩

private theorem optimal_locations {τ : ℕ} (bound : ShortChoice G τ) (cuts : Finset ℕ)
    {Y : N} (q : Parse G Y) (off : ℕ) :
    ∀ x∈locations (optimalChoice bound) cuts q off,
      ∀ w : Parse G x.2.1, x.2.2.after.yield.length≤w.yield.length := by
  induction q generalizing off with
  | leaf h =>
    intro x hx w
    simp only [locations,List.mem_singleton] at hx
    subst x
    exact Classical.choose_spec (exists_shortest (.leaf h)) w
  | unit h q ih =>
    intro x hx w
    simp only [locations] at hx
    split at hx
    · exact ih off x hx w
    · have hq := List.mem_singleton.mp hx
      subst x
      exact Classical.choose_spec (exists_shortest (.unit h q)) w
  | fork h q u ihq ihu =>
    intro x hx w
    simp only [locations] at hx
    split at hx
    · exact (List.mem_append.mp hx).elim (fun h => ihq off x h w)
        (fun h => ihu (off+q.yield.length) x h w)
    · have hq := List.mem_singleton.mp hx
      subst x
      exact Classical.choose_spec (exists_shortest (.fork h q u)) w

theorem ordinary_factor_short {τ l r : ℕ} (p : Parse G X) (bound : ShortChoice G τ)
    (hlr : l≤r) (hr : r≤p.yield.length) :
    ∃ d : ParseChange p l r, d.factor.length≤(2*p.height+1)*τ ∧ d.Ordinary := by
  let short : ShortChoice G τ := fun q => optimalChoice bound q
  obtain ⟨as,bs,cs,hAll,_,tiles,_⟩ :=
    between_cuts short p (base:=0) (Nat.zero_le l) hlr (by omega)
  have inCover (x : Located G) (hx : x∈bs) : x∈locations short {l,r} p 0 := by
    rw [hAll]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  let d : ParseChange p l r :=
    ⟨bs,tiles.ordered,(fun _ hx => tiles.mem hx),fun x hx => by
      obtain ⟨C,hC,hOff⟩ := location_focus short _ p 0 (inCover x hx)
      exact ⟨C,hC,by simpa only [Nat.zero_add] using hOff⟩⟩
  have hc : (interior {l,r} 0 p.yield.length).card≤2 :=
    (Finset.card_filter_le _ _).trans
      (by simpa only [Finset.card_singleton] using Finset.card_insert_le l ({r} : Finset ℕ))
  have hn := (count short {l,r} p 0).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right p.height hc) 1)
  rw [hAll] at hn
  simp only [List.length_append] at hn
  have hbs : bs.length≤2*p.height+1 := by omega
  refine ⟨d,?_,fun x hx => optimal_locations bound {l,r} p 0 x (inCover x hx)⟩
  rw [d.factor_of_cover tiles]
  exact (spelling_length_le fun x hx => (bounds short _ p 0 (inCover x hx)).2.2.2).trans
    (Nat.mul_le_mul_right τ hbs)

namespace ShortChain
variable [Semigroup T]

def Optimal {l r k : ℕ} : ShortChain p l r k → Prop
  | .nil _ => True
  | .cons b tail => b.edit.Ordinary ∧ tail.Optimal

noncomputable def colours {l r k : ℕ} (t : PosWord A →ₙ* T) : ShortChain p l r k → List (WithOne T × WithOne T)
  | .nil _ => []
  | .cons b tail => b.colours t :: tail.colours t

theorem selection {l r k : ℕ} (t : PosWord A →ₙ* T) (v : ShortChain p l r k)
    (h : v.Optimal) {z : WithOne T} {used : Bool}
    (hs : PairSelect (v.colours t) z used) : ∃ d : ParseChange p l r,
      d.Ordinary ∧ extendTyping t (FreeMonoid.ofList d.factor)=z ∧
      d.factor.length≤r-l ∧ (used = true → d.factor.length<r-l) := by
  induction v generalizing used z with
  | nil i =>
    cases hs
    have hz : (ParseChange.unchanged p i i).factor=[] := by
      simp [ParseChange.unchanged,ParseChange.factor,renderEdits]
    exact ⟨_,ParseChange.ordinary_unchanged p i i,by rw [hz]; exact map_one _,
      by simp [hz],by simp⟩
  | @cons l' m' r' n' b v ih =>
    cases hs with
    | keep hs =>
      obtain ⟨d,hd,hz,hLen,hLt⟩ := ih h.2 hs
      let e := b.old.append d b.pos.le v.ordered
      refine ⟨e,(ParseChange.ordinary_unchanged _ _ _).append hd _ _,?_,?_,?_⟩
      · rw [show e.factor=b.old.factor++d.factor from ParseChange.factor_append ..,
          FreeMonoid.ofList_append,map_mul,hz]
        rfl
      · rw [show e.factor=b.old.factor++d.factor from ParseChange.factor_append ..,
          List.length_append,b.old_len]
        have := b.pos
        have := v.ordered
        omega
      · intro hu
        have := hLt hu
        rw [show e.factor=b.old.factor++d.factor from ParseChange.factor_append ..,
          List.length_append,b.old_len]
        have := b.pos
        have := v.ordered
        omega
    | change hs =>
      obtain ⟨d,hd,hz,hLen,_⟩ := ih h.2 hs
      let e := b.edit.append d b.pos.le v.ordered
      have hEq : e.factor=b.edit.factor++d.factor := ParseChange.factor_append ..
      have hS : e.factor.length<r'-l' := by
        rw [hEq,List.length_append]
        have := b.shorter
        have := b.pos
        have := v.ordered
        omega
      refine ⟨e,h.1.append hd _ _,?_,hS.le,fun _ => hS⟩
      rw [hEq,FreeMonoid.ofList_append,map_mul,hz]
      rfl

end ShortChain
end P13.OneHole
