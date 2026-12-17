import P11.CFGPureTable

/-! Height of a shortest typed derivation in the literal extension.
The size of a literal is its expanded length, but each literal is one
node for the secondary minimization. A repeated label/type pair can
be contracted without increasing that expanded length. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid

variable {N A M : Type*} [Monoid M]
variable {G : BinaryCFG N A} {R : Rules N A} {X Y : N}
variable (s : FreeMonoid A →* M)

namespace Deriv

def eval (p : Deriv G R X) : M := s (ofList p.yield)

structure Best (p : Deriv G R X) : Prop where
  shortest : ∀ q : Deriv G R X, q.eval s=p.eval s → p.yield.length≤q.yield.length
  fewest : ∀ q : Deriv G R X, q.eval s=p.eval s →
    q.yield.length=p.yield.length → p.nodes≤q.nodes

theorem exists_best (p : Deriv G R X) :
    ∃ q : Deriv G R X, q.eval s=p.eval s ∧ q.Best s := by
  classical
  let L (n : ℕ) := ∃ q : Deriv G R X, q.eval s=p.eval s ∧ q.yield.length=n
  have hL : ∃ n, L n := ⟨p.yield.length,p,rfl,rfl⟩
  let H (n : ℕ) := ∃ q : Deriv G R X, q.eval s=p.eval s ∧ q.yield.length=Nat.find hL ∧ q.nodes=n
  have hH : ∃ n, H n := by
    obtain ⟨q,hq,hl⟩ := Nat.find_spec hL
    exact ⟨q.nodes,q,hq,hl,rfl⟩
  obtain ⟨q,hq,hl,hd⟩ := Nat.find_spec hH
  refine ⟨q,hq,⟨?_,?_⟩⟩
  · intro t ht
    rw [hl]
    exact Nat.find_min' hL ⟨t,ht.trans hq,rfl⟩
  · intro t ht he
    rw [hd]
    exact Nat.find_min' hH ⟨t,ht.trans hq,he.trans hl,rfl⟩

theorem Best.noSmaller {p q : Deriv G R X} (h : p.Best s)
    (hq : q.eval s=p.eval s) (hlen : q.yield.length≤p.yield.length) (hn : q.nodes<p.nodes) :
    False :=
  (Nat.not_le_of_lt hn) (h.fewest q hq (le_antisymm hlen (h.shortest q hq)))

end Deriv

inductive Context (G : BinaryCFG N A) (R : Rules N A) (X : N) : N → Type _
  | hole : Context G R X X
  | unit {Y Z} : G.single Y Z → Context G R X Z → Context G R X Y
  | left {Y Z V} : G.pair Y Z V → Context G R X Z → Deriv G R V → Context G R X Y
  | right {Y Z V} : G.pair Y Z V → Deriv G R Z → Context G R X V → Context G R X Y

namespace Context

def plug (p : Deriv G R X) : {Y : N} → Context G R X Y → Deriv G R Y
  | _, .hole => p
  | _, .unit h c => .unit h (plug p c)
  | _, .left h c t => .fork h (plug p c) t
  | _, .right h t c => .fork h t (plug p c)

def leftWord : {Y : N} → Context G R X Y → List A
  | _, .hole => []
  | _, .unit _ c | _, .left _ c _ => c.leftWord
  | _, .right _ t c => t.yield++c.leftWord

def rightWord : {Y : N} → Context G R X Y → List A
  | _, .hole => []
  | _, .unit _ c | _, .right _ _ c => c.rightWord
  | _, .left _ c t => c.rightWord++t.yield

theorem plug_yield (c : Context G R X Y) (p : Deriv G R X) :
    (c.plug p).yield = c.leftWord++p.yield++c.rightWord := by
  induction c <;> simp [plug,leftWord,rightWord,Deriv.yield,List.append_assoc, *]

def overhead : {Y : N} → Context G R X Y → ℕ
  | _, .hole => 0
  | _, .unit _ c => c.overhead+1
  | _, .left _ c t | _, .right _ t c => c.overhead+t.nodes+1

theorem plug_nodes (c : Context G R X Y) (p : Deriv G R X) :
    (c.plug p).nodes = c.overhead+p.nodes := by
  induction c <;> simp [plug,overhead,Deriv.nodes, *] <;> omega

theorem plug_type_replace (c : Context G R X Y) {p q : Deriv G R X}
    (h : q.eval s=p.eval s) : (c.plug q).eval s=(c.plug p).eval s := by
  simp only [Deriv.eval,plug_yield,ofList_append,map_mul] at *
  rw [h]

theorem best_focus (c : Context G R X Y) (p : Deriv G R X)
    (h : (c.plug p).Best s) : p.Best s := by
  refine ⟨?_,?_⟩
  · intro q hq
    have he := h.shortest (c.plug q) (c.plug_type_replace s hq)
    simp only [plug_yield,List.length_append] at he
    omega
  · intro q hq he
    have hy : (c.plug q).yield.length=(c.plug p).yield.length := by
      simp only [plug_yield,List.length_append,he]
    have hw := h.fewest (c.plug q) (c.plug_type_replace s hq) hy
    simp only [plug_nodes] at hw
    omega

theorem plug_bounds (c : Context G R X Y) (p : Deriv G R X) :
    p.yield.length≤(c.plug p).yield.length ∧ p.nodes≤(c.plug p).nodes := by
  rw [plug_yield,plug_nodes]
  simp only [List.length_append]
  omega

end Context

namespace Deriv

def keys : {X : N} → Deriv G R X → List (N×M)
  | X, .leaf h => [(X,(Deriv.leaf (R:=R) h).eval s)]
  | X, .lit h hn => [(X,(Deriv.lit (G:=G) h hn).eval s)]
  | X, .unit h p => (X,(Deriv.unit h p).eval s)::keys p
  | X, .fork h p q =>
    (X,(Deriv.fork h p q).eval s)::if q.height≤p.height then keys p else keys q

theorem keys_length (p : Deriv G R X) : (p.keys s).length=p.height := by
  induction p with
  | leaf => rfl
  | lit => rfl
  | unit _ _ ih => simp [keys,height,ih]
  | fork _ p q ihp ihq =>
    by_cases h : q.height≤p.height
    · simp [keys,height,h,ihp,max_eq_left h]
    · have h' : p.height≤q.height := by omega
      simp [keys,height,h,ihq,max_eq_right h']

theorem key_occurs (p : Deriv G R X) {z : N×M} (hz : z ∈ p.keys s) :
    ∃ q : Deriv G R z.1, q.eval s=z.2 ∧ q.yield.length≤p.yield.length ∧ q.nodes≤p.nodes := by
  induction p with
  | leaf h => obtain rfl := List.mem_singleton.mp hz; exact ⟨.leaf h,rfl,le_rfl,le_rfl⟩
  | lit h hn => obtain rfl := List.mem_singleton.mp hz; exact ⟨.lit h hn,rfl,le_rfl,le_rfl⟩
  | unit h p ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨.unit h p,rfl,le_rfl,le_rfl⟩
    · obtain ⟨u,hu,hl,hn⟩ := ih hz
      exact ⟨u,hu,hl,hn.trans (Nat.le_succ _)⟩
  | fork h p q ihp ihq =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨.fork h p q,rfl,le_rfl,le_rfl⟩
    · by_cases he : q.height≤p.height
      · obtain ⟨t,ht,hl,hn⟩ := ihp (by simpa [he] using hz)
        exact ⟨t,ht,hl.trans ((Context.left h .hole q).plug_bounds p).1,
          hn.trans ((Context.left h .hole q).plug_bounds p).2⟩
      · obtain ⟨t,ht,hl,hn⟩ := ihq (by simpa [he] using hz)
        exact ⟨t,ht,hl.trans ((Context.right h p .hole).plug_bounds q).1,
          hn.trans ((Context.right h p .hole).plug_bounds q).2⟩

theorem Best.keys_nodup {p : Deriv G R X} (hp : p.Best s) : (p.keys s).Nodup := by
  induction p with
  | leaf => simp [keys]
  | lit => simp [keys]
  | unit h p ih =>
    let c := Context.unit (R:=R) h .hole
    have hb := c.best_focus s p hp
    rw [keys,List.nodup_cons]
    refine ⟨?_,ih hb⟩
    intro he
    obtain ⟨q,hq,hl,hn⟩ := p.key_occurs s he
    exact hp.noSmaller s hq hl (Nat.lt_succ_of_le hn)
  | fork h p q ihp ihq =>
    rw [keys,List.nodup_cons]
    by_cases he : q.height≤p.height
    · simp only [he,if_true]
      let c := Context.left (R:=R) h .hole q
      refine ⟨?_,ihp (c.best_focus s p hp)⟩
      intro he'
      obtain ⟨t,ht,hl,hn⟩ := p.key_occurs s he'
      exact hp.noSmaller s ht (hl.trans (c.plug_bounds p).1) (by simp only [nodes]; omega)
    · simp only [he,if_false]
      let c := Context.right (R:=R) h p .hole
      refine ⟨?_,ihq (c.best_focus s q hp)⟩
      intro he'
      obtain ⟨t,ht,hl,hn⟩ := q.key_occurs s he'
      exact hp.noSmaller s ht (hl.trans (c.plug_bounds q).1) (by simp only [nodes]; omega)

theorem Best.height_le [Fintype N] [Fintype M] {p : Deriv G R X} (hp : p.Best s) :
    p.height≤Fintype.card N*Fintype.card M := by
  classical
  rw [← p.keys_length s, ← List.toFinset_card_of_nodup (hp.keys_nodup s),← Fintype.card_prod]
  exact Finset.card_le_univ _

end Deriv

namespace PureTable

/-- Any shortest typed pure subtree over an eligible idempotent
letter is short, even if it uses newly added alternatives. -/
theorem best_pure_length_le {s : FreeMonoid A →* M} {eligible : A → Prop} {C : ℕ}
    (t : PureTable G s eligible C) {a : A} (ha : eligible a)
    (he : s (FreeMonoid.of a)*s (FreeMonoid.of a)=s (FreeMonoid.of a))
    (p : Deriv G t.rules X) (hp : p.Best s) (hpa : p.Pure a) :
    p.yield.length≤C := by
  obtain ⟨j,hj,hjC,hr⟩ := t.short_pure_literal ha p hpa
  have pure_eval {w : List A} (hw : AllA a w) (hn : w≠[]) :
      s (ofList w)=s (FreeMonoid.of a) := by
    induction w with
    | nil => exact (hn rfl).elim
    | cons b w ih =>
      have hba : b=a := hw _ (by simp)
      subst b
      cases w with
      | nil => rfl
      | cons b w =>
        rw [ofList_cons,map_mul,ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (by simp),he]
  let q : Deriv G t.rules X := .lit hr (by simp [hj.ne'])
  have hq : q.Pure a := by
    intro b hb
    exact (List.mem_replicate.mp hb).2
  have ht : q.eval s=p.eval s :=
    (pure_eval hq q.yield_ne_nil).trans (pure_eval hpa p.yield_ne_nil).symm
  exact (hp.shortest q ht).trans (by simpa [q,Deriv.yield] using hjC)

end PureTable
end P11.FixedTyping.BinaryCFG.LiteralExtension
