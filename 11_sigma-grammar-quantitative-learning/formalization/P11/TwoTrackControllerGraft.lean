import P11.TwoTrackDriverFirstExit

/-! Reuse a proved local command run inside a larger control table.
The former stop node is now a genuine branch point; grafting
checks that no translated internal node is a global exit. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph

def Snapshot.relabel {C K J n : ℕ} (f : Fin K → Fin J)
    (s : Snapshot C K n) : Snapshot C J n := ⟨f s.pc,s.inputHead,s.rows⟩

theorem Until.graft {C K J c n : ℕ} {D : Driver C K c} {E : Driver C J c}
    {inp : Fin n → Bool} {stop : Fin K → Bool} {done : Fin J → Bool}
    (f : Fin K → Fin J)
    (hstop : ∀ p, stop p=false → done (f p)=false)
    (hstep : ∀ (s t : Snapshot C K n) a, stop s.pc=false →
      nextLive D inp s a=some t →
      nextLive E inp (s.relabel f) a=some (t.relabel f))
    {s t : Snapshot C K n} {u : Snapshot C J n} {as bs : List (Fin c)}
    (h : Until D inp stop s as t) (tail : Until E inp done (t.relabel f) bs u) :
    Until E inp done (s.relabel f) (as++bs) u := by
  induction h with
  | done _ => exact tail
  | more hs hh _ ih => exact .more (hstop _ hs) (hstep _ _ _ hs hh) (ih tail)

theorem nextLive_relabel {C K J c n : ℕ} {D : Driver C K c} {E : Driver C J c}
    {inp : Fin n → Bool} (f : Fin K → Fin J) {s t : Snapshot C K n} {a : Fin c}
    (hc : E.cmd (f s.pc)=D.cmd s.pc)
    (hb : ∀ d, D.branch s.pc ((D.cmd s.pc).effect s.rows).1 (readInput inp s.inputHead) a
        = .next t.pc d →
      E.branch (f s.pc) ((D.cmd s.pc).effect s.rows).1 (readInput inp s.inputHead) a
        = .next (f t.pc) d)
    (h : nextLive D inp s a=some t) :
    nextLive E inp (s.relabel f) a=some (t.relabel f) := by
  obtain ⟨d,he,hm,ht⟩ := next_spec h
  simp only [nextLive,Snapshot.relabel,hc,hb _ he,hm,Option.map_some,ht]; rfl

end P11.Complexity.WorkTape.TwoTrack.Wide
