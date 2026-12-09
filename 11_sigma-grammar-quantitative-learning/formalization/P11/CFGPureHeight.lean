import P11.BinaryCFG
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card

/-! Height of a shortest pure derivation, with number of nodes
as a secondary minimization criterion. Unit rules are included. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N}

namespace Parse

def Pure (a : A) (p : Parse G X) : Prop := ∀ b ∈ p.yield, b = a

structure PureBest (a : A) (p : Parse G X) : Prop where
  pure : p.Pure a
  shortest : ∀ q : Parse G X, q.Pure a → p.yield.length ≤ q.yield.length
  fewest : ∀ q : Parse G X, q.Pure a → q.yield.length = p.yield.length → p.nodes ≤ q.nodes

theorem exists_pureBest {a : A} (p : Parse G X) (hp : p.Pure a) :
    ∃ q : Parse G X, q.PureBest a := by
  classical
  let L (n : ℕ) := ∃ q : Parse G X, q.Pure a ∧ q.yield.length=n
  have hL : ∃ n, L n := ⟨p.yield.length,p,hp,rfl⟩
  let H (n : ℕ) := ∃ q : Parse G X, q.Pure a ∧ q.yield.length=Nat.find hL ∧ q.nodes=n
  have hH : ∃ n, H n := by
    obtain ⟨q,hq,hl⟩ := Nat.find_spec hL
    exact ⟨q.nodes,q,hq,hl,rfl⟩
  obtain ⟨q,hq,hl,hd⟩ := Nat.find_spec hH
  refine ⟨q,hq,?_,?_⟩
  · intro t ht
    rw [hl]
    exact Nat.find_min' hL ⟨t,ht,rfl⟩
  · intro t ht he
    rw [hd]
    exact Nat.find_min' hH ⟨t,ht,he.trans hl,rfl⟩

theorem PureBest.noSmaller {a : A} {p q : Parse G X} (h : p.PureBest a)
    (hq : q.Pure a) (hlen : q.yield.length ≤ p.yield.length) (hn : q.nodes < p.nodes) :
    False := by
  have he := le_antisymm hlen (h.shortest q hq)
  exact (Nat.not_le_of_lt hn) (h.fewest q hq he)

def tallestPath : {X : N} → Parse G X → List N
  | X, .leaf _ => [X]
  | X, .unit _ p => X :: p.tallestPath
  | X, .fork _ p q => X :: if q.height ≤ p.height then p.tallestPath else q.tallestPath

theorem tallestPath_length (p : Parse G X) : p.tallestPath.length = p.height := by
  induction p with
  | leaf => rfl
  | unit _ _ ih => simp [tallestPath, height, ih]
  | fork _ l r ihl ihr =>
    by_cases h : r.height ≤ l.height
    · simp [tallestPath, height, h, ihl, max_eq_left h]
    · have h' : l.height ≤ r.height := by omega
      simp [tallestPath, height, h, ihr, max_eq_right h']

end Parse

namespace ParseContext

def overhead : {Y : N} → ParseContext G X Y → ℕ
  | _, .hole => 0
  | _, .unit _ c => c.overhead+1
  | _, .left _ c t => c.overhead+t.nodes+1
  | _, .right _ t c => c.overhead+t.nodes+1

theorem plug_nodes (c : ParseContext G X Y) (p : Parse G X) :
    (c.plug p).nodes = c.overhead+p.nodes := by
  induction c <;> simp [plug, overhead, Parse.nodes, *] <;> omega

theorem plug_bounds (c : ParseContext G X Y) (p : Parse G X) :
    p.yield.length ≤ (c.plug p).yield.length ∧ p.nodes ≤ (c.plug p).nodes := by
  rw [plug_yield, plug_nodes]
  simp only [List.length_append]
  omega

theorem pure_focus {a : A} (c : ParseContext G X Y) (p : Parse G X)
    (h : (c.plug p).Pure a) : p.Pure a := by
  intro b hb
  apply h b
  rw [plug_yield]
  exact List.mem_append_left _ (List.mem_append_right _ hb)

theorem pure_replace {a : A} (c : ParseContext G X Y) (p q : Parse G X)
    (h : (c.plug p).Pure a) (hq : q.Pure a) : (c.plug q).Pure a := by
  intro b hb
  rw [plug_yield] at hb
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact h b (by rw [plug_yield]; exact List.mem_append_left _ (List.mem_append_left _ hb))
    · exact hq b hb
  · exact h b (by rw [plug_yield]; exact List.mem_append_right _ hb)

theorem best_focus {a : A} (c : ParseContext G X Y) (p : Parse G X)
    (h : (c.plug p).PureBest a) : p.PureBest a := by
  refine ⟨c.pure_focus p h.pure,?_,?_⟩
  · intro q hq
    have he := h.shortest (c.plug q) (c.pure_replace p q h.pure hq)
    simp only [plug_yield, List.length_append] at he
    omega
  · intro q hq he
    have hy : (c.plug q).yield.length = (c.plug p).yield.length := by
      simp only [plug_yield, List.length_append, he]
    have hw := h.fewest (c.plug q) (c.pure_replace p q h.pure hq) hy
    simp only [plug_nodes] at hw
    omega

end ParseContext

namespace Parse

theorem path_occurs {a : A} (p : Parse G X) (hp : p.Pure a) {Z : N}
    (hz : Z ∈ p.tallestPath) :
    ∃ q : Parse G Z, q.Pure a ∧ q.yield.length ≤ p.yield.length ∧ q.nodes ≤ p.nodes := by
  induction p with
  | @leaf X a h =>
    have he := List.mem_singleton.mp hz
    subst Z
    exact ⟨.leaf h,hp,le_rfl,le_rfl⟩
  | @unit X Y h p ih =>
    rcases List.mem_cons.mp hz with hz | hz
    · subst Z
      exact ⟨.unit h p,hp,le_rfl,le_rfl⟩
    let c : ParseContext G Y X := .unit h .hole
    obtain ⟨q,hq,hl,hn⟩ := ih (c.pure_focus p hp) hz
    exact ⟨q,hq,hl.trans (c.plug_bounds p).1,hn.trans (c.plug_bounds p).2⟩
  | @fork X Y W h p q ihp ihq =>
    rcases List.mem_cons.mp hz with hz | hz
    · subst Z
      exact ⟨.fork h p q,hp,le_rfl,le_rfl⟩
    by_cases he : q.height ≤ p.height
    · simp only [he, if_true] at hz
      let c : ParseContext G Y X := .left h .hole q
      obtain ⟨t,ht,hl,hn⟩ := ihp (c.pure_focus p hp) hz
      exact ⟨t,ht,hl.trans (c.plug_bounds p).1,hn.trans (c.plug_bounds p).2⟩
    · simp only [he, if_false] at hz
      let c : ParseContext G W X := .right h p .hole
      obtain ⟨t,ht,hl,hn⟩ := ihq (c.pure_focus q hp) hz
      exact ⟨t,ht,hl.trans (c.plug_bounds q).1,hn.trans (c.plug_bounds q).2⟩

/-- A repeated label on a tallest path would allow a same-label
subderivation to be used at the first occurrence. It cannot increase
the pure yield, and strictly reduces the number of nodes. -/
theorem PureBest.tallestPath_nodup {a : A} {p : Parse G X} (hp : p.PureBest a) :
    p.tallestPath.Nodup := by
  induction p with
  | leaf => simp [tallestPath]
  | @unit X Y h p ih =>
    let c : ParseContext G Y X := .unit h .hole
    have hb := c.best_focus p hp
    rw [tallestPath,List.nodup_cons]
    refine ⟨?_,ih hb⟩
    intro hX
    obtain ⟨q,hq,hl,hn⟩ := p.path_occurs hb.pure hX
    apply hp.noSmaller hq (hl.trans (c.plug_bounds p).1)
    simp only [nodes]
    omega
  | @fork X Y Z h p q ihp ihq =>
    rw [tallestPath,List.nodup_cons]
    by_cases he : q.height ≤ p.height
    · simp only [he, if_true]
      let c : ParseContext G Y X := .left h .hole q
      have hb := c.best_focus p hp
      refine ⟨?_,ihp hb⟩
      intro hX
      obtain ⟨t,ht,hl,hn⟩ := p.path_occurs hb.pure hX
      apply hp.noSmaller ht (hl.trans (c.plug_bounds p).1)
      simp only [nodes]
      omega
    · simp only [he, if_false]
      let c : ParseContext G Z X := .right h p .hole
      have hb := c.best_focus q hp
      refine ⟨?_,ihq hb⟩
      intro hX
      obtain ⟨t,ht,hl,hn⟩ := q.path_occurs hb.pure hX
      apply hp.noSmaller ht (hl.trans (c.plug_bounds q).1)
      simp only [nodes]
      omega

theorem PureBest.height_le_card [Fintype N] {a : A} {p : Parse G X} (hp : p.PureBest a) :
    p.height ≤ Fintype.card N := by
  classical
  rw [← p.tallestPath_length, ← List.toFinset_card_of_nodup hp.tallestPath_nodup]
  exact Finset.card_le_univ _

end Parse

end P11.FixedTyping.BinaryCFG
