import P13.PhysicalCounting.ReturnContinuation
import P13.PhysicalInputRead.TwoTrackCounter

/-! Charge a successful callback by its real local first exits.
The last accept is redirected to a live return without adding
an unmetered tape transfer. This is a witness-time interface,
not a bound on arbitrary nonaccepting branches. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop
open P11.FixedTyping.LabelledGraph

inductive MeteredPending {K Q F c n : ℕ} (D : Driver K Q F c) (x : Fin n→Bool)
    (cap : ℕ) (last : Config (K*Q) n) : Fin K→Config Q n→ℕ→Prop
  | final {p s t as a} : FirstExit (D.cmd p) x (D.exit p) s as t →
      BoundedTrace (D.cmd p) x cap s as → resume D x p t a=.accept →
      last=mapConfig (pc p) t → MeteredPending D x cap last p s (as.length+1)
  | next {p s t as a q u k} : FirstExit (D.cmd p) x (D.exit p) s as t →
      BoundedTrace (D.cmd p) x cap s as → resume D x p t a=.regular q u →
      MeteredPending D x cap last q u k → MeteredPending D x cap last p s (as.length+1+k)

theorem MeteredPending.boundary_trace {K Q F c n cap cost : ℕ}
    {D : Driver K Q F c} {x : Fin n→Bool} {last : Config (K*Q) n} {p : Fin K} {s : Config Q n}
    (h : MeteredPending D x cap last p s cost) :
    ∃ ys a, ys.length+1=cost ∧ BoundedTrace (program D) x cap (mapConfig (pc p) s) ys ∧
      read (TwoTrack.step (program D) x) (mapConfig (pc p) s) ys=last ∧
      TwoTrack.step (program D) x last a=none := by
  induction h with
  | @final p s t as a hE hB hRet hLast =>
    obtain ⟨he,hsp⟩ := lift_prefix D x p hE.before hB
    refine ⟨as,a,rfl,hsp,he.trans hLast.symm,?_⟩
    rw [hLast,returned_step D x p t a hE.at_end,hRet]
    rfl
  | @next p s t as a q u k hE hB hRet _ ih =>
    obtain ⟨ys,j,hCost,hY,hRead,hStep⟩ := ih
    obtain ⟨he,hsp⟩ := lift_prefix D x p hE.before hB
    have hNext := returned_step D x p t a hE.at_end
    rw [hRet] at hNext
    change TwoTrack.step (program D) x (mapConfig (pc p) t) a=mapConfig (pc q) u at hNext
    have hTail : BoundedTrace (program D) x cap (mapConfig (pc p) t) (a::ys) :=
      .cons (by rw [←he]; exact last_head hsp) (by rwa [hNext])
    refine ⟨as++a::ys,j,?_,hsp.append (he.symm ▸ hTail),?_,hStep⟩
    · simp only [List.length_append,List.length_cons]; omega
    · rw [read_append,he,read_cons,hNext,hRead]

theorem MeteredPending.first_return {K Q F c n cap cost : ℕ}
    {D : Driver K Q F c} {x : Fin n→Bool} {last : Config (K*Q) n} {p : Fin K} {s : Config Q n}
    (h : MeteredPending D x cap last p s cost) (hLive : last≠none) :
    let M := AcceptReturn.program (program D)
    let S := mapConfig leftPC (mapConfig (pc p) s)
    ∃ ys, ys.length=cost ∧ FirstExit M x AcceptReturn.exit S ys (AcceptReturn.saved last) ∧
      BoundedTrace M x cap S ys := by
  obtain ⟨ys,a,hC,hBound,hRead,hStep⟩ := h.boundary_trace
  obtain ⟨hE,hB⟩ := AcceptReturn.at_accepting_boundary (program D) x _ _ ys a hRead hLive hStep hBound
  exact ⟨ys++[a],by simpa using hC,hE,hB⟩

theorem MeteredPending.compiled_return {K Q F c n cap cost : ℕ}
    {D : Driver K Q F c} {x : Fin n→Bool} {last : Config (K*Q) n} {p : Fin K} {s : Config Q n}
    (h : MeteredPending D x cap last p s cost) (hLive : last≠none) :
    let M := compile (AcceptReturn.program (program D))
    let S := encode (mapConfig leftPC (mapConfig (pc p) s))
    ∃ ys, ys.length=4*cost ∧ Within M x (2*cap+1) S ys ∧
      read (unboundedStep M x) S ys=encode (AcceptReturn.saved last) := by
  obtain ⟨ys,hC,hE,hB⟩ := h.first_return hLive
  refine ⟨expand ys,by rw [Counter.expand_length,hC],hB.expand,?_⟩
  rw [read_expand,hE.before.replay]

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
