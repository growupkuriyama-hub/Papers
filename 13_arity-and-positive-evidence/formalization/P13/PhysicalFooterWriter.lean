import P13.PhysicalWriterLink
import P13.PhysicalUnaryWriter

/-! Composable output calls with exact word, first exit and space.
The footer emits all three fields from one bank without resetting the
bank between fields. -/
namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter (secondExit)

structure WriterCall {q c n : ℕ} (W : SourceWriter q c) (x : Fin n→Bool) (f : Fin q→Bool)
    (cap debit : ℕ) (p u : Config q n) (out : List Bool) : Prop where
  witnessed : ∃ as : List (Fin c), as.length≤debit ∧ FirstExit W.machine x f p as u ∧
    BoundedTrace W.machine x cap p as ∧
    emission (TwoTrack.step W.machine x) (W.outputAt x) p as=out

theorem WriterCall.link {q r c n cap d e : ℕ} {W : SourceWriter q c} {V : SourceWriter r c}
    {x : Fin n→Bool} {f : Fin q→Bool} {g : Fin r→Bool} {resume : Fin q→Fin r}
    {p s : Config q n} {t : Config r n} {o z : List Bool} (a : Fin c)
    (h : WriterCall W x f cap d p s o) (j : WriterCall V x g cap e (resumeConfig resume s) t z) :
    WriterCall (linkWriter W V f resume) x (secondExit g) cap (d+e+1)
      (mapConfig leftPC p) (mapConfig rightPC t) (o++z) := by
  obtain ⟨as,hT,hE,hB,hW⟩ := h.witnessed
  obtain ⟨bs,jT,jE,jB,jW⟩ := j.witnessed
  have hFirst := hE.before.link_trace W.machine V.machine f resume x hB
  have hSecond := (link_second_trace_iff W.machine V.machine f resume x _ _).mpr jB
  have hCap : head (mapConfig (leftPC (r:=r)) s)≤cap := by
    simpa only [head_mapConfig,resumeConfig] using jB.initial_head_le
  have hBoth : BoundedTrace (linkWriter W V f resume).machine x cap (mapConfig leftPC p)
      (as++a::bs) := by
    apply hFirst.append
    rw [link_first_replay W.machine V.machine f resume x hE]
    apply BoundedTrace.cons hCap
    rw [link_switch W.machine V.machine f resume x s a hE.at_end]
    exact hSecond
  obtain ⟨hAll,hOut⟩ := linked_writer_first W V f g resume x a hE jE
  exact ⟨⟨as++a::bs, by simp only [List.length_append,List.length_cons]; omega,
    hAll,hBoth,hOut.trans (by rw [hW,jW])⟩⟩

theorem WriterCall.binary {q c n cap debit : ℕ} {W : SourceWriter q c}
    {x : Fin n→Bool} {f : Fin q→Bool} {p u : Config q n} {o : List Bool}
    (h : WriterCall W x f cap debit p u o) :
    let M := compileWriter W
    ∃ as, as.length≤4*debit ∧ Within M.machine x (2*cap+1) (encode p) as ∧
      read (unboundedStep M.machine x) (encode p) as=encode u ∧
      emission (unboundedStep M.machine x) (M.outputAt x) (encode p) as=o := by
  obtain ⟨as,hT,hE,hB,hO⟩ := h.witnessed
  refine ⟨TwoTrack.expand as,?_,replay_writer_first_exit W x f hE hB hO⟩
  rw [Counter.expand_length]
  exact Nat.mul_le_mul_left 4 hT

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput

namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

def unaryText (v : ℕ) : List Bool := false::List.replicate v true

def unaryStart {C n : ℕ} (zero cnt : Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :=
  driveStart (unaryOutputDriver zero cnt) 0 i (b+1) t

def unaryEnd {C n : ℕ} (zero cnt : Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :=
  driveStart (unaryOutputDriver zero cnt) 3 i (b+1) t

theorem unary_writer_call {C n : ℕ} (zero cnt : Fin C) (hne : zero≠cnt) (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (v : ℕ)
    (hz : value (column zero ws)=0) (hv : value (column cnt ws)=v)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u us, WriterCall (unaryWriter zero cnt) x (nodeExit unaryOutputStop)
      (b+1+C*ws.length) ((v+3)*(4*(C*ws.length)+3))
      (unaryStart zero cnt i b t) (unaryEnd zero cnt i b u) (unaryText v) ∧
      Rows u (b+1) us ∧ us.length=ws.length ∧ value (column cnt us)=0 ∧
      (∀ k,k≠cnt → column k us=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨as,u,us,hT,hB,hE,hO,hR,hLen,hZero,hKeep,hL,hR'⟩ :=
    physical_unary_field_first zero cnt hne x i b t ws v hz hv hl hw hr
  exact ⟨u,us,⟨⟨as,hT,hE,hB,hO⟩⟩,hR,hLen,hZero,hKeep,hL,hR'⟩

def footerWriter {C : ℕ} (zero p q r : Fin C) :=
  let A := unaryWriter zero p
  let B := unaryWriter zero q
  let D := unaryWriter zero r
  let AB := linkWriter A B (nodeExit unaryOutputStop) (fun _ => B.machine.initial)
  linkWriter AB D (secondExit (nodeExit unaryOutputStop)) (fun _ => D.machine.initial)

def footerExit {C : ℕ} : Fin (((4*Wide.size C)+(4*Wide.size C))+(4*Wide.size C))→Bool :=
  secondExit (nodeExit unaryOutputStop)

theorem footer_writer_call {C n : ℕ} (zero p q r : Fin C)
    (h0p : zero≠p) (h0q : zero≠q) (h0r : zero≠r) (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (u v w : ℕ) (hz : value (column zero ws)=0)
    (hu : value (column p ws)=u) (hv : value (column q ws)=v) (hw : value (column r ws)=w)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let d := 4*(C*ws.length)+3
    ∃ out os, WriterCall (footerWriter zero p q r) x (footerExit (C:=C))
      (b+1+C*ws.length) ((u+3)*d+(v+3)*d+1+(w+3)*d+1)
      (mapConfig leftPC (mapConfig leftPC (unaryStart zero p i b t)))
      (mapConfig rightPC (unaryEnd zero r i b out)) (unaryText u++unaryText v++unaryText w) ∧
      Rows out (b+1) os ∧ os.length=ws.length ∧
      value (column p os)=0 ∧ value (column q os)=0 ∧ value (column r os)=0 ∧
      (∀ k,k≠p → k≠q → k≠r → column k os=column k ws) ∧
      out b=marker ∧ out (b+1+C*ws.length)=marker := by
  obtain ⟨a,us,hA,hRa,hLa,hAp,hKeepA,hL',hR'⟩ :=
    unary_writer_call zero p h0p x i b t ws u hz hu hL hRows hR
  have hv' : value (column q us)=v := by rw [hKeepA q hpq.symm,hv]
  have hz' : value (column zero us)=0 := by rw [hKeepA zero h0p,hz]
  have hr' : a (b+1+C*us.length)=marker := by rw [hLa]; exact hR'
  obtain ⟨a',vs,hB,hRb,hLb,hBq,hKeepB,hL'',hR''⟩ :=
    unary_writer_call zero q h0q x i b a us v hz' hv' hL' hRa hr'
  have hw' : value (column r vs)=w := by rw [hKeepB r hqr.symm,hKeepA r hpr.symm,hw]
  have hz'' : value (column zero vs)=0 := by rw [hKeepB zero h0q,hz']
  have hr'' : a' (b+1+C*vs.length)=marker := by rw [hLb]; exact hR''
  obtain ⟨out,os,hD,hRd,hLd,hDr,hKeepD,hLf,hRf⟩ :=
    unary_writer_call zero r h0r x i b a' vs w hz'' hw' hL'' hRb hr''
  rw [hLa] at hB hR''
  rw [hLb,hLa] at hD hRf
  have hAB := WriterCall.link (resume:=fun _ => (unaryWriter zero q).machine.initial) 0 hA hB
  have hABD := WriterCall.link (resume:=fun _ => (unaryWriter zero r).machine.initial) 0 hAB hD
  refine ⟨out,os,hABD,hRd,(hLd.trans hLb).trans hLa,?_,?_,hDr,
    fun k ha hb hc => ((hKeepD k hc).trans (hKeepB k hb)).trans (hKeepA k ha),hLf,hRf⟩
  · rw [hKeepD p hpr,hKeepB p hpq,hAp]
  · rw [hKeepD q hqr,hBq]

end P13.Diagnostics.Indexed.PhysicalAdapter
