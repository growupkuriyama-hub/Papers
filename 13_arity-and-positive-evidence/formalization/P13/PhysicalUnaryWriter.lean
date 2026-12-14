import P13.PhysicalDriverWriter
import P13.PhysicalCounting.SurveyArithmetic

/-! Write one canonical footer field directly from a binary counter:
a false delimiter followed by exactly that many true bits. No unary
materialization is stored on the work tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

def unaryOutputDriver {C : ℕ} (zero cnt : Fin C) : Driver C 4 1 where
  entry := 0
  cmd p := if p=0 then ⟨.copy,zero,zero,false⟩
    else if p=1 then decreaseCommand zero cnt
    else ⟨.copy,zero,cnt,false⟩
  branch p f _ _ := if p=0 then .next 1 .stay
    else if p=1 then .next (if f then 2 else 1) .stay else .next 3 .stay

def unaryOutputEvent (p : Fin 4) (f : Bool) : Option Bool :=
  if p=0 then some false else if p=1 ∧ f=false then some true else none

def unaryWriter {C : ℕ} (zero cnt : Fin C) := driverWriter (unaryOutputDriver zero cnt) unaryOutputEvent

def unaryOutputStop (p : Fin 4) : Bool := decide (p=3)

private theorem unary_emit_rest {C N : ℕ} (zero cnt : Fin C) (hn : zero≠cnt)
    (x : Fin N→Bool) (i : Fin (N+2)) (ws : List (Row C)) (num : ℕ)
    (hz : value (column zero ws)=0) (hCnt : value (column cnt ws)=num) :
    let D := unaryOutputDriver zero cnt
    ∃ out, Until D x unaryOutputStop ⟨1,i,ws⟩ (List.replicate (num+2) 0) ⟨3,i,out⟩ ∧
      logicalDriverOutput D unaryOutputEvent x ⟨1,i,ws⟩ (List.replicate (num+2) 0) =
        List.replicate num true ∧
      value (column cnt out)=0 ∧ ∀ k,k≠cnt → column k out=column k ws := by
  induction num generalizing ws with
  | zero =>
    let q := evaluate .subtract zero cnt true ws
    let u := (evaluate .copy zero cnt false q.2).2
    have hQ : q.1=true := (bank_borrow_iff zero cnt ws hz).mpr hCnt
    let D := unaryOutputDriver zero cnt
    have h1 : nextLive D x ⟨1,i,ws⟩ 0=some ⟨2,i,q.2⟩ := by
      simp [nextLive,D,unaryOutputDriver,Command.effect,decreaseCommand,move,
        ←show q=evaluate .subtract zero cnt true ws from rfl,hQ]
    have h2 : nextLive D x ⟨2,i,q.2⟩ 0=some ⟨3,i,u⟩ := by
      simp [nextLive,D,unaryOutputDriver,Command.effect,u,move]
    have hZero : value (column cnt u)=0 := by
      rw [copy_destination,other_column .subtract zero cnt zero true _ hn,hz]
    have hl : logicalDriverOutput D unaryOutputEvent x ⟨1,i,ws⟩ [0,0]=[] := by
      simp only [logicalDriverOutput,h1,h2]
      change (unaryOutputEvent 1 q.1).toList++
        ((unaryOutputEvent 2 (evaluate .copy zero cnt false q.2).1).toList++[])=[]
      rw [hQ]
      rfl
    exact ⟨u,.more (by rfl) h1 (.more (by rfl) h2 (.done (by rfl))),hl,hZero,
      fun k hk => (other_column .copy zero cnt k false q.2 hk).trans (other_column .subtract zero cnt k true ws hk)⟩
  | succ num ih =>
    let q := evaluate .subtract zero cnt true ws
    have hh : 0<value (column cnt ws) := by omega
    obtain ⟨hQ,hDec⟩ := survey_decrease_exact zero cnt ws hz hh
    have hNum : value (column cnt q.2)=num := by change value (column cnt q.2)+1=_ at hDec; omega
    have hZero : value (column zero q.2)=0 :=
      (congrArg value (other_column .subtract zero cnt zero true ws hn)).trans hz
    let D := unaryOutputDriver zero cnt
    have h1 : nextLive D x ⟨1,i,ws⟩ 0=some ⟨1,i,q.2⟩ := by
      simp [nextLive,D,unaryOutputDriver,Command.effect,decreaseCommand,move,hQ]
      rfl
    obtain ⟨u,hRun,hWrite,hCnt',hKeep⟩ := ih q.2 hZero hNum
    refine ⟨u,.more (by rfl) h1 hRun,?_,hCnt',fun k hk => (hKeep k hk).trans (other_column .subtract zero cnt k true ws hk)⟩
    rw [show num+1+2=(num+2)+1 by omega,List.replicate_succ,logicalDriverOutput,h1]
    change ((unaryOutputEvent 1 q.1).toList++
      logicalDriverOutput D unaryOutputEvent x ⟨1,i,q.2⟩ (List.replicate (num+2) 0))=_
    rw [show q.1=false from hQ,hWrite]
    rfl

theorem unary_emit_until {C N : ℕ} (zero cnt : Fin C) (hn : zero≠cnt) (x : Fin N→Bool)
    (i : Fin (N+2)) (ws : List (Row C)) (num : ℕ)
    (hz : value (column zero ws)=0) (hCnt : value (column cnt ws)=num) :
    let D := unaryOutputDriver zero cnt
    ∃ out, Until D x unaryOutputStop ⟨0,i,ws⟩ (List.replicate (num+3) 0) ⟨3,i,out⟩ ∧
      logicalDriverOutput D unaryOutputEvent x ⟨0,i,ws⟩ (List.replicate (num+3) 0) =
        false::List.replicate num true ∧
      value (column cnt out)=0 ∧ ∀ k,k≠cnt → column k out=column k ws := by
  let q := (evaluate .copy zero zero false ws).2
  have hQ (k : Fin C) : column k q=column k ws := by
    by_cases hk : k=zero
    · subst k; exact copy_destination _ _ _ _
    · exact other_column .copy zero zero k false ws hk
  let D := unaryOutputDriver zero cnt
  have h0 : nextLive D x ⟨0,i,ws⟩ 0=some ⟨1,i,q⟩ := by
    simp [nextLive,D,unaryOutputDriver,Command.effect,q,move]
  obtain ⟨u,hRun,hw,hu,hKeep⟩ :=
    unary_emit_rest zero cnt hn x i q num ((congrArg value (hQ zero)).trans hz)
      ((congrArg value (hQ cnt)).trans hCnt)
  refine ⟨u,.more (by rfl) h0 hRun,?_,hu,fun k hk => (hKeep k hk).trans (hQ k)⟩
  rw [show num+3=(num+2)+1 by omega,List.replicate_succ,logicalDriverOutput,h0]
  change (some false).toList ++ logicalDriverOutput D unaryOutputEvent x ⟨1,i,q⟩ (List.replicate (num+2) 0)=_
  rw [hw]
  rfl

theorem unary_emit_live {C N : ℕ} (zero cnt : Fin C) (hn : zero≠cnt) (x : Fin N→Bool)
    (i : Fin (N+2)) (ws : List (Row C)) (num : ℕ)
    (hz : value (column zero ws)=0) (hCnt : value (column cnt ws)=num) :
    let D := unaryOutputDriver zero cnt
    ∃ out, LiveRun D x ⟨0,i,ws⟩ (List.replicate (num+3) 0) ⟨3,i,out⟩ ∧
      logicalDriverOutput D unaryOutputEvent x ⟨0,i,ws⟩ (List.replicate (num+3) 0) =
        false::List.replicate num true ∧
      value (column cnt out)=0 ∧ ∀ k,k≠cnt → column k out=column k ws := by
  obtain ⟨out,h,hO,hZero,hKeep⟩ := unary_emit_until zero cnt hn x i ws num hz hCnt
  exact ⟨out,h.live,hO,hZero,hKeep⟩

theorem physical_unary_field_first {C N : ℕ} (zero cnt : Fin C) (hn : zero≠cnt)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (num : ℕ)
    (hz : value (column zero ws)=0) (hCnt : value (column cnt ws)=num)
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let W := unaryWriter zero cnt
    let D := unaryOutputDriver zero cnt
    let start := driveStart D 0 i (b+1) t
    let cap := b+1+C*ws.length
    ∃ as u out, as.length≤(num+3)*(4*(C*ws.length)+3) ∧
      BoundedTrace W.machine x cap start as ∧
      FirstExit W.machine x (nodeExit unaryOutputStop) start as (driveStart D 3 i (b+1) u) ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) start as=false::List.replicate num true ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column cnt out)=0 ∧
      (∀ k,k≠cnt → column k out=column k ws) ∧ u b=marker ∧ u cap=marker := by
  obtain ⟨out,hRun,hO,hZero,hKeep⟩ := unary_emit_until zero cnt hn x i ws num hz hCnt
  obtain ⟨as,u,hT,hB,hFirst,hOut,hR,hFrame⟩ :=
    replay_until_writer (unaryOutputDriver zero cnt) unaryOutputEvent hRun b t hl hRows hr
  rw [hO] at hOut
  rw [List.length_replicate] at hT
  have hLast : b+C*ws.length<b+1+C*ws.length := by omega
  exact ⟨as,u,out,hT,hB,hFirst,hOut,hR,hRun.live.width,hZero,hKeep,
    (hFrame b (.inl le_rfl)).trans hl,(hFrame (b+1+C*ws.length) (.inr hLast)).trans hr⟩

theorem physical_unary_field_output {C N : ℕ} (zero cnt : Fin C) (hn : zero≠cnt)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (num : ℕ)
    (hz : value (column zero ws)=0) (hCnt : value (column cnt ws)=num)
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let W := unaryWriter zero cnt
    let D := unaryOutputDriver zero cnt
    let M := compileWriter W
    let start := encode (driveStart D 0 i (b+1) t)
    let cap := b+1+C*ws.length
    ∃ as u out, as.length≤4*((num+3)*(4*(C*ws.length)+3)) ∧
      Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=encode (driveStart D 3 i (b+1) u) ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=false::List.replicate num true ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column cnt out)=0 ∧
      (∀ k,k≠cnt → column k out=column k ws) ∧ u b=marker ∧ u cap=marker := by
  let D := unaryOutputDriver zero cnt
  let W := unaryWriter zero cnt
  obtain ⟨out,hRun,hO,hZero,hKeep⟩ := unary_emit_live zero cnt hn x i ws num hz hCnt
  obtain ⟨as,u,hT,hB,hEnd,hOut,hR,hFrame⟩ :=
    replay_live_writer D unaryOutputEvent hRun b t hl hRows hr
  rw [hO] at hOut
  have hLast : b+C*ws.length<b+1+C*ws.length := by omega
  refine ⟨TwoTrack.expand as,u,out,?_,hB.expand,?_,?_,hR,hRun.width,hZero,hKeep,
    (hFrame b (.inl le_rfl)).trans hl,(hFrame (b+1+C*ws.length) (.inr hLast)).trans hr⟩
  · rw [Counter.expand_length]
    rw [List.length_replicate] at hT
    exact Nat.mul_le_mul_left 4 hT
  · change read (unboundedStep (compile (drive D)) x) (encode (driveStart D 0 i (b+1) t))
      (TwoTrack.expand as)=_
    rw [read_expand]
    exact congrArg encode hEnd
  · exact (emit_expand W x _ as).trans hOut

end P13.Diagnostics.Indexed.PhysicalAdapter
