import P13.PhysicalCounting.VirtualDriverCapacity
import P13.PhysicalCounting.TwoTrackDeterministicCall

/-! A refinement rule for command-loop programs with deterministic
local packets and nondeterministic handoffs. It covers all-prefix
space, completeness with the exact write-only trace, and soundness
of every physical accepting branch. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop
open P11.FixedTyping.LabelledGraph
open WriteOnlyOutput

inductive ProtocolRun {α : Type*} {c : ℕ}
    (advance : α→Fin c→Option (Option α)) (out : α→Fin c→Option Bool) : α→List Bool→Prop
  | finish {r : α} (a : Fin c) (h : advance r a=none) : ProtocolRun advance out r (out r a).toList
  | more {r s : α} {word : List Bool} (a : Fin c) (h : advance r a=some (some s))
      (tail : ProtocolRun advance out s word) : ProtocolRun advance out r ((out r a).toList++word)

def RefinesReturn {K Q n : ℕ} {α : Type*} (P : Fin K→Config Q n→α→Prop) :
    Option (Option α) → Result K Q n → Prop
  | none,.accept => True
  | some none,.reject => True
  | some (some r),.regular p s => P p s r
  | _,_ => False

structure Protocol {K Q F c n : ℕ} (D : Driver K Q F c) (x : Fin n→Bool) (cap : ℕ)
    {α : Type*} (advance : α→Fin c→Option (Option α)) (out : α→Fin c→Option Bool)
    (emit : Fin K→Fin F→Option Bool) (P : Fin K→Config Q n→α→Prop) : Prop where
  blind : ∀ p v a d, step (D.cmd p) x v a=step (D.cmd p) x v d
  report : ∀ p s r, P p s r → ∃ k i j t f as,
    let u : Config Q n := some (some (k,i,j,t))
    FirstExit (D.cmd p) x (D.exit p) s as u ∧ BoundedTrace (D.cmd p) x cap s as ∧
    D.returned p k=some f ∧
    (∀ a, out r a=emit p f ∧ RefinesReturn P (advance r a) (resume D x p u a))

theorem Protocol.space {K Q F c n cap : ℕ} {D : Driver K Q F c} {x : Fin n→Bool} {α : Type*}
    {a : α→Fin c→Option (Option α)} {o : α→Fin c→Option Bool} {e : Fin K→Fin F→Option Bool}
    {P : Fin K→Config Q n→α→Prop} (h : Protocol D x cap a o e P)
    {p s r} (hp : P p s r) (bs : List (Fin c)) :
    BoundedTrace (program D) x cap (mapConfig (pc p) s) bs := by
  apply all_prefix_bounded D x (fun p s => ∃ r, P p s r) _ p s ⟨r,hp⟩ bs
  intro p s hy
  obtain ⟨r,hy⟩ := hy
  obtain ⟨k,i,j,t,f,as,hE,hS,hTag,hRef⟩ := h.report p s r hy
  refine ⟨_,as,hE,hS,h.blind p,?_⟩
  intro b
  have hr := (hRef b).2
  generalize he : resume D x p (some (some (k,i,j,t))) b=result at hr ⊢
  cases result with
  | accept => trivial
  | reject => trivial
  | regular q u =>
    generalize ha : a r b=next at hr
    rcases next with _|(_|v)
    · cases hr
    · cases hr
    · exact ⟨v,hr⟩

private theorem replay_one {K Q F c n cap : ℕ} (D : Driver K Q F c)
    (x : Fin n→Bool) (emit : Fin K→Fin F→Option Bool) (p : Fin K)
    (s : Config Q n) (k : Fin Q) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol)
    (f : Fin F) (as bs : List (Fin c)) (a : Fin c)
    (hE : FirstExit (D.cmd p) x (D.exit p) s as (some (some (k,i,j,t))))
    (hS : BoundedTrace (D.cmd p) x cap s as) (hTag : D.returned p k=some f)
    (hTail : BoundedTrace (program D) x cap (resume D x p (some (some (k,i,j,t))) a).lower bs) :
    let start := mapConfig (pc p) s
    let rest := (resume D x p (some (some (k,i,j,t))) a).lower
    BoundedTrace (program D) x cap start (as++a::bs) ∧
      read (step (program D) x) start (as++a::bs)=read (step (program D) x) rest bs ∧
      emission (step (program D) x) ((writerDriver D emit).outputAt x) start (as++a::bs)=
        (emit p f).toList++emission (step (program D) x) ((writerDriver D emit).outputAt x) rest bs := by
  obtain ⟨hR,hB⟩ := lift_prefix D x p hE.before hS
  have hNext := returned_step D x p (some (some (k,i,j,t))) a hE.at_end
  refine ⟨hB.append ?_,by rw [read_append,hR,read_cons,hNext],?_⟩
  · rw [hR]
    apply BoundedTrace.cons
    · rw [←hR]; exact last_head hB
    · rwa [hNext]
  · rw [emission_append,prefix_writer_silent D emit x p hE.before,List.nil_append,hR,emission,
      handoff_writer_bit D emit x p k f i j t a hTag,hNext]

theorem Protocol.replay {K Q F c n cap : ℕ} {D : Driver K Q F c} {x : Fin n→Bool} {α : Type*}
    {a : α→Fin c→Option (Option α)} {o : α→Fin c→Option Bool} {e : Fin K→Fin F→Option Bool}
    {P : Fin K→Config Q n→α→Prop} (h : Protocol D x cap a o e P)
    {r : α} {word : List Bool} (hr : ProtocolRun a o r word)
    (p : Fin K) (s : Config Q n) (hp : P p s r) :
    ∃ as, BoundedTrace (program D) x cap (mapConfig (pc p) s) as ∧
      read (step (program D) x) (mapConfig (pc p) s) as=none ∧
      emission (step (program D) x) ((writerDriver D e).outputAt x) (mapConfig (pc p) s) as=word := by
  induction hr generalizing p s with
  | @finish r b hb =>
    obtain ⟨k,i,j,t,f,as,hE,hS,hTag,hMatch⟩ := h.report p s r hp
    obtain ⟨hO,hM⟩ := hMatch b
    rw [hb] at hM
    let v : Config Q n := some (some (k,i,j,t))
    have hTerm : resume D x p v b=.accept := by
      cases hh : resume D x p v b with
      | accept => rfl
      | reject => rw [show resume D x p (some (some (k,i,j,t))) b=.reject from hh] at hM; cases hM
      | regular z w => rw [show resume D x p (some (some (k,i,j,t))) b=.regular z w from hh] at hM; cases hM
    have hEmpty : BoundedTrace (program D) x cap (resume D x p v b).lower [] := by rw [hTerm]; exact .nil (Nat.zero_le _)
    obtain ⟨hB,hR,hOut⟩ := replay_one D x e p s k i j t f as [] b hE hS hTag hEmpty
    rw [show resume D x p (some (some (k,i,j,t))) b=.accept from hTerm] at hR hOut
    exact ⟨as++[b],hB,hR,by simpa [emission,←hO] using hOut⟩
  | @more r z word b hb ht ih =>
    obtain ⟨k,i,j,t,f,as,hE,hS,hTag,hMatch⟩ := h.report p s r hp
    obtain ⟨hO,hM⟩ := hMatch b
    rw [hb] at hM
    let v : Config Q n := some (some (k,i,j,t))
    cases he : resume D x p v b with
    | accept => rw [show resume D x p (some (some (k,i,j,t))) b=.accept from he] at hM; cases hM
    | reject => rw [show resume D x p (some (some (k,i,j,t))) b=.reject from he] at hM; cases hM
    | regular q u =>
      rw [show resume D x p (some (some (k,i,j,t))) b=.regular q u from he] at hM
      obtain ⟨bs,hB,hR,hOut⟩ := ih q u hM
      have hTail : BoundedTrace (program D) x cap (resume D x p v b).lower bs := by rwa [he]
      obtain ⟨hA,hRead,hEmit⟩ := replay_one D x e p s k i j t f as bs b hE hS hTag hTail
      rw [show resume D x p (some (some (k,i,j,t))) b=.regular q u from he] at hRead hEmit
      exact ⟨as++b::bs,hA,hRead.trans hR,by rw [hEmit,Result.lower,hOut,←hO]⟩

theorem Protocol.sound {K Q F c n cap : ℕ} {D : Driver K Q F c} {x : Fin n→Bool} {α : Type*}
    {a : α→Fin c→Option (Option α)} {o : α→Fin c→Option Bool} {e : Fin K→Fin F→Option Bool}
    {P : Fin K→Config Q n→α→Prop} (h : Protocol D x cap a o e P)
    {p s} (hA : AcceptRun D x cap p s) (r : α) (hp : P p s r) :
    ∃ word, ProtocolRun a o r word := by
  induction hA generalizing r with
  | @direct p s as he hs =>
    obtain ⟨k,i,j,t,f,bs,hE,hB,hRet,hMatch⟩ := h.report p s r hp
    exact (hE.before_not_accepted (h.blind p) he rfl).elim
  | @final p s u as b he hs hRet =>
    obtain ⟨k,i,j,t,f,bs,hE,hB,hTag,hMatch⟩ := h.report p s r hp
    have hu := he.same_result (h.blind p) hE
    have hr := (hMatch b).2
    rw [←hu,hRet] at hr
    cases ha : a r b with
    | none => exact ⟨_,.finish b ha⟩
    | some v => rw [ha] at hr; cases v <;> cases hr
  | @next p s u as b q v he hs hRet hA ih =>
    obtain ⟨k,i,j,t,f,bs,hE,hB,hTag,hMatch⟩ := h.report p s r hp
    have hu := he.same_result (h.blind p) hE
    have hR := (hMatch b).2
    rw [←hu,hRet] at hR
    rcases heq : a r b with _|(_|z)
    · rw [heq] at hR; cases hR
    · rw [heq] at hR; cases hR
    · rw [heq] at hR
      obtain ⟨out,hOut⟩ := ih z hR
      exact ⟨_,.more b heq hOut⟩

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
