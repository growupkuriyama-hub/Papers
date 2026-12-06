import P10.TemplateDepth
import P10.Thickness

namespace P10
open scoped BigOperators

def RTG.Reachable {S : Signature.{0}} (g : RTG S Q) (p : Q) : Prop :=
  ∃ (z : Q) (c : Context S), g.start z ∧ g.ContextDerives z c p

inductive RTG.MarkedContext {S : Signature.{0}} {Q : Type} (g : RTG S Q) :
    Q → Context S → Q → List Q → Prop
  | hole (q) : MarkedContext g q .hole q [q]
  | step {q f qs j side c p ls} (hr : g.rule q f qs)
      (hs : ∀ i (hi : i ≠ j), g.Derives (qs i) (side i hi))
      (h : MarkedContext g (qs j) c p ls) :
      MarkedContext g q (.step f j side c) p (q::ls)

theorem RTG.ContextDerives.marked {S : Signature.{0}} {g : RTG S Q}
    {q p : Q} {c : Context S} (h : g.ContextDerives q c p) :
    ∃ ls, g.MarkedContext q c p ls := by
  induction h with
  | hole q => exact ⟨[q],.hole q⟩
  | step hr hs _ ih =>
    obtain ⟨ls,hls⟩ := ih
    exact ⟨_::ls,.step hr hs hls⟩

theorem RTG.MarkedContext.forget {S : Signature.{0}} {g : RTG S Q}
    {q p : Q} {c : Context S} {ls : List Q}
    (h : g.MarkedContext q c p ls) : g.ContextDerives q c p := by
  induction h with
  | hole q => exact .hole q
  | step hr hs _ ih => exact .step hr hs ih

theorem RTG.MarkedContext.length_eq {S : Signature.{0}} {g : RTG S Q}
    {q p : Q} {c : Context S} {ls : List Q} (h : g.MarkedContext q c p ls) :
    ls.length = c.holeDepth + 1 := by
  induction h with
  | hole => rfl
  | step _ _ _ ih => simp [Context.holeDepth,ih]

theorem RTG.MarkedContext.suffix {S : Signature.{0}} {g : RTG S Q}
    {q p x : Q} {c : Context S} {ls : List Q}
    (h : g.MarkedContext q c p ls) (hx : x ∈ ls) :
    ∃ d, g.ContextDerives x d p ∧ d.holeDepth ≤ c.holeDepth := by
  induction h with
  | hole q =>
    have he := List.mem_singleton.mp hx
    subst x
    exact ⟨.hole,.hole _,Nat.le_refl _⟩
  | @step q f qs j side c p ls hr hs hw ih =>
    rcases List.mem_cons.mp hx with he | he
    · subst x
      exact ⟨_, .step hr hs hw.forget,Nat.le_refl _⟩
    · obtain ⟨d,hd,hc⟩ := ih he
      exact ⟨d,hd,hc.trans (Nat.le_succ _)⟩

theorem RTG.MarkedContext.nodup_of_shortest {S : Signature.{0}} {g : RTG S Q}
    {q p : Q} {c : Context S} {ls : List Q}
    (h : g.MarkedContext q c p ls)
    (hm : ∀ d, g.ContextDerives q d p → c.holeDepth ≤ d.holeDepth) :
    ls.Nodup := by
  induction h with
  | hole q => simp
  | @step q f qs j side c p ls hr hs hw ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hrep
      obtain ⟨d,hd,hle⟩ := hw.suffix hrep
      have hbad := hm d hd
      simp only [Context.holeDepth] at hbad
      omega
    · apply ih
      intro d hd
      have hp := hm (.step f j side d) (.step hr hs hd)
      simpa only [Context.holeDepth,Nat.add_le_add_iff_right] using hp

theorem RTG.exists_short_reaching_context {S : Signature.{0}} {Q : Type}
    [Fintype Q] (g : RTG S Q) {p : Q} (hp : g.Reachable p) :
    ∃ z c, g.start z ∧ g.ContextDerives z c p ∧ c.holeDepth + 1 ≤ Fintype.card Q := by
  classical
  obtain ⟨z,c,hz,hc⟩ := hp
  have h : ∃ n : Nat, ∃ d, g.ContextDerives z d p ∧ d.holeDepth=n :=
    ⟨c.holeDepth,c,hc,rfl⟩
  obtain ⟨d,hd,he⟩ := Nat.find_spec h
  obtain ⟨ls,hls⟩ := hd.marked
  have hmin (e) (he' : g.ContextDerives z e p) : d.holeDepth ≤ e.holeDepth := by
    rw [he]
    exact Nat.find_min' h ⟨e,he',rfl⟩
  have hnd := hls.nodup_of_shortest hmin
  have hh := Finset.card_le_card (Finset.subset_univ ls.toFinset)
  exact ⟨z,d,hz,hd,by
    rw [← hls.length_eq]
    simpa [List.toFinset_card_of_nodup hnd] using hh⟩

theorem RTG.ContextDerives.reweight {S : Signature.{0}} {g : RTG S Q}
    {q p : Q} {c : Context S} (h : g.ContextDerives q c p)
    (rep : Q → Term S) (hRep : ∀ q, g.Derives q (rep q))
    (r τ : Nat) (hsize : ∀ q, (rep q).nodes ≤ τ)
    (hrank : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    ∃ d, g.ContextDerives q d p ∧ d.holeDepth = c.holeDepth ∧
      d.nodes ≤ d.holeDepth*(1+r*τ) := by
  induction h with
  | hole q => exact ⟨.hole,.hole q,rfl,by simp [Context.nodes,Context.holeDepth]⟩
  | @step q f qs j side c p hr hs hout ih =>
    obtain ⟨d,hd,hde,hds⟩ := ih
    let sides (i : Fin (S.arity f)) (_ : i ≠ j) := rep (qs i)
    refine ⟨.step f j sides d,.step hr (fun i _ => hRep (qs i)) hd,?_,?_⟩
    · simp [Context.holeDepth,hde]
    · have hsum : (∑ i, if h : i=j then 0 else (sides i h).nodes) ≤ r*τ := by
        calc
          _ ≤ ∑ _ : Fin (S.arity f), τ := by
            apply Finset.sum_le_sum
            intro i _
            by_cases h : i=j <;> simp [h,sides,hsize]
          _ = S.arity f * τ := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (hrank _ _ _ hr)
      simp only [Context.nodes,Context.holeDepth,Nat.add_mul,Nat.one_mul]
      omega

end P10
