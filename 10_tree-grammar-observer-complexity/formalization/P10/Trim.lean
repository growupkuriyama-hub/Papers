import P10.Reach
import P10.Recon

namespace P10

def RTG.Useful {S : Signature.{0}} (g : RTG S Q) (q : Q) : Prop :=
  g.productive q ∧ g.Reachable q

abbrev RTG.TrimState {S : Signature.{0}} (g : RTG S Q) := {q // g.Useful q}

noncomputable instance {S : Signature.{0}} (g : RTG S Q) [Finite Q] :
    Fintype g.TrimState := Fintype.ofFinite _

def RTG.trim {S : Signature.{0}} (g : RTG S Q) : RTG S g.TrimState where
  start q := g.start q.val
  rule q f cs := g.rule q.val f (fun i => (cs i).val)

theorem RTG.useful_children {S : Signature.{0}} {g : RTG S Q}
    {q : Q} {f : S.Symbol} {qs : Fin (S.arity f) → Q}
    {ts : Fin (S.arity f) → Term S} (hq : g.Useful q) (hr : g.rule q f qs)
    (hd : ∀ i, g.Derives (qs i) (ts i)) (j : Fin (S.arity f)) :
    g.Useful (qs j) := by
  obtain ⟨s,c,hs,hc⟩ := hq.2
  let d : Context S := .step f j (fun i _ => ts i) .hole
  have hcd : g.ContextDerives q d (qs j) := .step hr (fun i _ => hd i) (.hole _)
  exact ⟨⟨ts j,hd j⟩,s,c.compose d,hs,hc.compose hcd⟩

theorem RTG.trim_derives {S : Signature.{0}} (g : RTG S Q) {q : Q} {t : Term S}
    (h : g.Derives q t) (hq : g.Useful q) : g.trim.Derives ⟨q,hq⟩ t := by
  induction h with
  | @node q f qs ts hr hd ih =>
    let qs' : Fin (S.arity f) → g.TrimState := fun j => ⟨qs j,g.useful_children hq hr hd j⟩
    exact RTG.Derives.node (qs := qs') hr (fun i => ih i (qs' i).property)

theorem RTG.trim_lang {S : Signature.{0}} (g : RTG S Q) : g.trim.lang = g.lang := by
  funext t
  apply propext
  constructor
  · exact g.trim.simulate_lang g Subtype.val (fun _ h => h) (fun _ _ _ h => h)
  · rintro ⟨q,hq,hd⟩
    have hu : g.Useful q := ⟨⟨t,hd⟩,q,.hole,hq,.hole _⟩
    exact ⟨⟨q,hu⟩,hq,g.trim_derives hd hu⟩

theorem RTG.trim_productive {S : Signature.{0}} (g : RTG S Q) (q : g.TrimState) :
    g.trim.productive q := by
  obtain ⟨t,h⟩ := q.property.1
  exact ⟨t,g.trim_derives h q.property⟩

theorem RTG.trim_context {S : Signature.{0}} (g : RTG S Q) {q p : Q}
    {c : Context S} (h : g.ContextDerives q c p) (hq : g.Useful q) (hp : g.Useful p) :
    g.trim.ContextDerives ⟨q,hq⟩ c ⟨p,hp⟩ := by
  induction h with
  | hole q => exact .hole _
  | @step q f qs j side c p hr hs hctx ih =>
    obtain ⟨t,ht⟩ := hp.1
    let ts (i : Fin (S.arity f)) := if he : i=j then c.fill t else side i he
    have hd (i : Fin (S.arity f)) : g.Derives (qs i) (ts i) := by
      by_cases he : i=j
      · subst i
        simpa [ts] using hctx.plug ht
      · simpa [ts,he] using hs i he
    let qs' (i : Fin (S.arity f)) : g.TrimState := ⟨qs i,g.useful_children hq hr hd i⟩
    exact RTG.ContextDerives.step (qs := qs') hr
      (fun i he => g.trim_derives (hs i he) (qs' i).property) (ih (qs' j).property hp)

theorem RTG.trim_reachable {S : Signature.{0}} (g : RTG S Q) (p : g.TrimState) :
    g.trim.Reachable p := by
  obtain ⟨z,c,hz,hc⟩ := p.property.2
  obtain ⟨t,ht⟩ := p.property.1
  have hZ : g.Useful z := ⟨⟨c.fill t,hc.plug ht⟩,z,.hole,hz,.hole _⟩
  exact ⟨⟨z,hZ⟩,c,hz,g.trim_context hc hZ p.property⟩

end P10
