import P13.SiteExactReplay

/-! A change is a list of witnessed disjoint whole-subtree grafts
in the unchanged source parse. It may be empty, and it need not
be length reducing or preserve an observation test. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod CutFrontier

variable {A N : Type*} {G : BinaryCFG N A} {X : N}

structure ParseChange (p : Parse G X) (l r : ℕ) where
  edits : List (Located G)
  sorted : edits.Pairwise (fun x y => x.1+x.width≤y.1)
  inside : ∀ x∈edits, l≤x.1 ∧ x.1+x.width≤r
  actual : ∀ x∈edits, ∃ C : ParseContext G x.2.1 X,
    C.plug x.2.2.before=p ∧ x.1=C.prefixWord.length

namespace ParseChange
variable {p : Parse G X} {l r m : ℕ}

def unchanged (p : Parse G X) (l r : ℕ) : ParseChange p l r :=
  ⟨[],by simp,by simp,by simp⟩

def result (d : ParseChange p l r) : List A :=
  renderLocated p.yield (fun _ => true) d.edits 0 0

theorem derives (d : ParseChange p l r) (short : ShortChoice G T) :
    ∃ q : Parse G X, q.yield=d.result := by
  by_cases h : d.edits=[]
  · exact ⟨p,by simp [result,h,renderLocated]⟩
  obtain ⟨u,hu⟩ := Mark.pack_ordered_locations 0 d.edits h d.sorted (by
    intro x hx
    obtain ⟨C,hC,hL⟩ := d.actual x hx
    exact ⟨C,hC,by simpa only [Nat.zero_add] using hL⟩)
  let plan := u.compile short
  have hSource : plan.layout.seedWord (fun _ => false) 0=p.yield := by
    rw [←Plan.replaySeeds_yield _,Plan.replaySeeds_all_old,u.compile_original]
  have hWord := render_layout plan.layout (fun _ => true)
  rw [hSource,u.compile_locations short,hu] at hWord
  exact ⟨plan.replayMixed (fun _ => false) (fun _ => true) 0,
    (plan.replayMixed_yield (fun _ => false) (fun _ => true) 0).trans hWord.symm⟩

/-- Disjoint source intervals can be changed independently. -/
def append (d : ParseChange p l m) (e : ParseChange p m r) (hl : l≤m) (hr : m≤r) :
    ParseChange p l r where
  edits := d.edits++e.edits
  sorted := List.pairwise_append.mpr ⟨d.sorted,e.sorted,fun x hx y hy =>
    (d.inside x hx).2.trans (e.inside y hy).1⟩
  inside := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(d.inside x hx).1,(d.inside x hx).2.trans hr⟩
    · exact ⟨hl.trans (e.inside x hx).1,(e.inside x hx).2⟩
  actual := by
    intro x hx
    exact (List.mem_append.mp hx).elim (d.actual x) (e.actual x)

/-- An ordinary interval cover produces a real change of length at
most (2h+1) times the ordinary shortest yield bound. -/
theorem short_interval (p : Parse G X) (short : ShortChoice G T)
    {l r : ℕ} (hlr : l≤r) (hr : r≤p.yield.length) :
    ∃ d : ParseChange p l r, (spelling d.edits true).length≤(2*p.height+1)*T ∧
      Tiles l r d.edits := by
  obtain ⟨as,bs,cs,hAll,_,hTile,_⟩ :=
    between_cuts short p (base:=0) (Nat.zero_le l) hlr (by omega)
  have hMem (x : Located G) (hx : x∈bs) : x∈locations short {l,r} p 0 := by
    rw [hAll]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  let d : ParseChange p l r :=
    ⟨bs,hTile.ordered,(fun _ hx => hTile.mem hx),fun x hx => by
      obtain ⟨C,hC,hOff⟩ := location_focus short _ p 0 (hMem x hx)
      exact ⟨C,hC,by simpa only [Nat.zero_add] using hOff⟩⟩
  have hI : (interior {l,r} 0 p.yield.length).card≤2 :=
    (Finset.card_filter_le _ _).trans (by
      simpa only [Finset.card_singleton] using Finset.card_insert_le l ({r} : Finset ℕ))
  have hRoots := (count short {l,r} p 0).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right p.height hI) 1)
  rw [hAll] at hRoots
  simp only [List.length_append] at hRoots
  have hBS : bs.length≤2*p.height+1 := by omega
  exact ⟨d,(spelling_length_le fun x hx => (bounds short _ p 0 (hMem x hx)).2.2.2).trans
    (Nat.mul_le_mul_right T hBS),hTile⟩

end ParseChange
end P13.OneHole
