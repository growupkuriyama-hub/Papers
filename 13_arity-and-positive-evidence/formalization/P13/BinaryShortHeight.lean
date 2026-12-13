import P11.CFGPureHeight

/-! Shortest (not necessarily pure) binary parses have a
longest path without repeated labels after a node-count tie break.
The root label can already carry the NFA's entry/exit states. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N}

structure ParseLengthBest (p : Parse G X) : Prop where
  shortest : ∀ q : Parse G X, p.yield.length≤q.yield.length
  fewest : ∀ q : Parse G X, p.yield.length=q.yield.length → p.nodes≤q.nodes

theorem exists_parse_length_best (p : Parse G X) : ∃ q : Parse G X, ParseLengthBest q := by
  classical
  let Len (n : ℕ) := ∃ p : Parse G X, p.yield.length=n
  have hLen : ∃ n, Len n := ⟨p.yield.length,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hLen
  let Num (n : ℕ) := ∃ q : Parse G X, q.yield.length=Nat.find hLen ∧ q.nodes=n
  have hNum : ∃ n, Num n := ⟨q.nodes,q,hq,rfl⟩
  obtain ⟨r,hR,hN⟩ := Nat.find_spec hNum
  refine ⟨r,⟨fun q => hR ▸ Nat.find_min' hLen ⟨q,rfl⟩,?_⟩⟩
  intro q hLen'
  rw [hN]
  exact Nat.find_min' hNum ⟨q,hLen'.symm.trans hR,rfl⟩

theorem ParseLengthBest.no_smaller {p : Parse G X} (h : ParseLengthBest p)
    (q : Parse G X) (hle : q.yield.length≤p.yield.length) (hlt : q.nodes<p.nodes) : False :=
  (Nat.not_le_of_gt hlt) (h.fewest q (le_antisymm (h.shortest q) hle))

theorem ParseLengthBest.focus (C : ParseContext G Y X) (p : Parse G Y)
    (h : ParseLengthBest (C.plug p)) : ParseLengthBest p := by
  refine ⟨?_,?_⟩
  · intro q
    have hp := h.shortest (C.plug q)
    simp only [ParseContext.plug_yield,List.length_append] at hp
    omega
  · intro q hq
    have he : (C.plug p).yield.length=(C.plug q).yield.length := by
      simp only [ParseContext.plug_yield,List.length_append,hq]
    have hp := h.fewest (C.plug q) he
    simp only [ParseContext.plug_nodes] at hp
    omega

theorem path_label_actual (p : Parse G X) {Y : N} (h : Y∈p.tallestPath) :
    ∃ q : Parse G Y, q.yield.length≤p.yield.length ∧ q.nodes≤p.nodes := by
  induction p with
  | leaf =>
    rename_i X a hLeaf
    have hh := List.mem_singleton.mp h
    subst Y
    exact ⟨.leaf hLeaf,le_rfl,le_rfl⟩
  | @unit X Z rule p ih =>
    rcases List.mem_cons.mp h with he | he
    · subst Y; exact ⟨.unit rule p,le_rfl,le_rfl⟩
    · obtain ⟨r,h1,h2⟩ := ih he
      let C : ParseContext G Z X := .unit rule .hole
      exact ⟨r,h1.trans (C.plug_bounds p).1,h2.trans (C.plug_bounds p).2⟩
  | @fork X L R rule l r ihl ihr =>
    rcases List.mem_cons.mp h with he | he
    · subst Y; exact ⟨.fork rule l r,le_rfl,le_rfl⟩
    · by_cases hh : r.height≤l.height
      · rw [if_pos hh] at he
        obtain ⟨v,h1,h2⟩ := ihl he
        let C : ParseContext G L X := .left rule .hole r
        exact ⟨v,h1.trans (C.plug_bounds l).1,h2.trans (C.plug_bounds l).2⟩
      · rw [if_neg hh] at he
        obtain ⟨v,h1,h2⟩ := ihr he
        let C : ParseContext G R X := .right rule l .hole
        exact ⟨v,h1.trans (C.plug_bounds r).1,h2.trans (C.plug_bounds r).2⟩

theorem ParseLengthBest.tallest_nodup {p : Parse G X} (h : ParseLengthBest p) :
    p.tallestPath.Nodup := by
  induction p with
  | leaf => simp [Parse.tallestPath]
  | @unit X Y rule p ih =>
    let C : ParseContext G Y X := .unit rule .hole
    rw [Parse.tallestPath,List.nodup_cons]
    refine ⟨?_,ih (h.focus C p)⟩
    intro hY
    obtain ⟨r,h1,h2⟩ := path_label_actual p hY
    exact h.no_smaller r (h1.trans (C.plug_bounds p).1) (h2.trans_lt (Nat.lt_succ_self _))
  | @fork X Y Z rule l r ihl ihr =>
    rw [Parse.tallestPath,List.nodup_cons]
    by_cases hh : r.height≤l.height
    · rw [if_pos hh]
      let C : ParseContext G Y X := .left rule .hole r
      refine ⟨?_,ihl (h.focus C l)⟩
      intro hX
      obtain ⟨v,h1,h2⟩ := path_label_actual l hX
      exact h.no_smaller v (h1.trans (C.plug_bounds l).1) (by simp only [Parse.nodes]; omega)
    · rw [if_neg hh]
      let C : ParseContext G Z X := .right rule l .hole
      refine ⟨?_,ihr (h.focus C r)⟩
      intro hX
      obtain ⟨v,h1,h2⟩ := path_label_actual r hX
      exact h.no_smaller v (h1.trans (C.plug_bounds r).1) (by simp only [Parse.nodes]; omega)

theorem ParseLengthBest.height_le [Fintype N] {p : Parse G X} (h : ParseLengthBest p) :
    p.height≤Fintype.card N := by
  classical
  rw [←p.tallestPath_length,←List.toFinset_card_of_nodup h.tallest_nodup]
  exact Finset.card_le_univ _

end P13.OneHole
