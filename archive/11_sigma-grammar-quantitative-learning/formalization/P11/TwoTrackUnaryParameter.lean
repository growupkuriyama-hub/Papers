import P11.TwoTrackDriverFirstExit

/-! Load a unary parameter directly from input into a chosen binary
column. A field is a run of ones followed by a zero delimiter. The
probe observes the actual cell under the input head; it does not have
the length of the field in control. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def Seen {n : ℕ} (input : Fin n → Bool) (p : ℕ) (x : InputSymbol) : Prop :=
  ∃ i : Fin (n+2), i.val=p ∧ readInput input i=x

def UnaryField {n : ℕ} (input : Fin n → Bool) (i stop : Fin (n+2)) (v : ℕ) : Prop :=
  stop.val=i.val+v+1 ∧
    (∀ r, r<v → Seen input (i.val+r) (.bit true)) ∧
    Seen input (i.val+v) (.bit false)

theorem Seen.at_position {n : ℕ} {input : Fin n → Bool} {i : Fin (n+2)} {x : InputSymbol}
    (h : Seen input i.val x) : readInput input i=x := by
  obtain ⟨j,hj,he⟩ := h
  exact (Fin.ext hj : j=i) ▸ he

def unaryParameter {C : ℕ} (zero dst : Fin C) : Driver C 3 1 where
  entry := 0
  cmd p := if p=1 then ⟨.add,zero,dst,true⟩ else ⟨.copy,zero,zero,false⟩
  branch p f x _ :=
    if p=0 then
      match x with
      | .bit true => .next 1 .right
      | .bit false => .next 2 .right
      | _ => .reject
    else if p=1 then (if f then .reject else .next 0 .stay)
    else .reject

def unaryDone (p : Fin 3) : Bool := decide (p=2)

theorem copy_self {C : ℕ} (src : Fin C) (f : Bool) (ws : List (Row C)) :
    evaluate .copy src src f ws=(f,ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have he : writeCol src (w src) w=w := by
      funext p
      by_cases hp : p=src <;> simp [writeCol,hp]
    change ((evaluate .copy src src f ws).1,writeCol src (w src) w::(evaluate .copy src src f ws).2)=_
    rw [ih,he]

private theorem increment_column {C : ℕ} (zero dst : Fin C) (ws : List (Row C))
    (hz : value (column zero ws)=0) (h : value (column dst ws)+1<2^ws.length) :
    let q := evaluate .add zero dst true ws
    q.1=false ∧ value (column dst q.2)=value (column dst ws)+1 := by
  have he := add_value zero dst true ws
  cases hb : (evaluate .add zero dst true ws).1 <;>
    simp [Register.bit,hb,hz] at he ⊢ <;> omega

/-- The well-formed field has exactly v ones. The machine probes
each input symbol, increments its binary column once for each one,
and first reaches the continuation immediately after the delimiter. -/
theorem unary_until {C n : ℕ} (zero dst : Fin C) (hne : zero≠dst) (input : Fin n → Bool)
    (i stop : Fin (n+2)) (ws : List (Row C)) (v : ℕ) (h : UnaryField input i stop v)
    (hz : value (column zero ws)=0) (hcap : value (column dst ws)+v<2^ws.length) :
    ∃ w', Until (unaryParameter zero dst) input unaryDone ⟨0,i,ws⟩
      (List.replicate (2*v+1) 0) ⟨2,stop,w'⟩ ∧
      value (column dst w')=value (column dst ws)+v ∧
      (∀ p, p≠dst → column p w'=column p ws) := by
  induction v generalizing ws i with
  | zero =>
    obtain ⟨hpos,_,hbit⟩ := h
    have hx : readInput input i=.bit false := Seen.at_position (by simpa using hbit)
    have hib : i.val+1<n+2 := by have := stop.isLt; omega
    have hmove : move .right i=some stop := by
      simp only [move,dif_pos hib,Option.some.injEq]; exact Fin.ext (by change i.val+1=stop.val; omega)
    have hn : nextLive (unaryParameter zero dst) input ⟨0,i,ws⟩ 0=some ⟨2,stop,ws⟩ := by
      simp [nextLive,unaryParameter,Command.effect,copy_self,hx,hmove]
    exact ⟨ws,.more rfl hn (.done rfl),by simp,fun _ _ => rfl⟩
  | succ v ih =>
    obtain ⟨hpos,hones,hbit⟩ := h
    have hx : readInput input i=.bit true := Seen.at_position (by simpa using hones 0 (by omega))
    have hib : i.val+1<n+2 := by have := stop.isLt; omega
    let j : Fin (n+2) := ⟨i.val+1,hib⟩
    have hmove : move .right i=some j := by simp [move,hib,j]
    have hn : nextLive (unaryParameter zero dst) input ⟨0,i,ws⟩ 0=some ⟨1,j,ws⟩ := by
      simp [nextLive,unaryParameter,Command.effect,copy_self,hx,hmove]
    let q := evaluate .add zero dst true ws
    obtain ⟨hf,hv⟩ := increment_column zero dst ws hz (by omega)
    have hi : nextLive (unaryParameter zero dst) input ⟨1,j,ws⟩ 0=some ⟨0,j,q.2⟩ := by
      simp [nextLive,unaryParameter,Command.effect,hf,move,q]
    have hrest : UnaryField input j stop v := by
      refine ⟨by dsimp [j]; omega,?_,?_⟩
      · intro r hr
        have ht := hones (r+1) (by omega)
        rwa [show i.val+(r+1)=j.val+r by dsimp [j]; omega] at ht
      · rwa [show i.val+(v+1)=j.val+v by dsimp [j]; omega] at hbit
    have hz' : value (column zero q.2)=0 := by
      rw [other_column .add zero dst zero true ws hne,hz]
    have hlen : q.2.length=ws.length := eval_length ..
    have hncap : value (column dst q.2)+v<2^q.2.length := by
      change value (column dst q.2)=_ at hv
      rw [hv,hlen]
      omega
    obtain ⟨w',hh',hinc,hother⟩ := ih j q.2 hrest hz' hncap
    refine ⟨w',?_,?_,fun p hp => (hother p hp).trans (other_column .add zero dst p true ws hp)⟩
    · rw [show 2*(v+1)+1=(2*v+1)+1+1 by omega,List.replicate_succ,List.replicate_succ]
      exact .more rfl hn (.more rfl hi hh')
    · change value (column dst q.2)=_ at hv
      rw [hinc,hv]
      omega

theorem unary_parameter_first_exit {C n : ℕ} (zero dst : Fin C) (hne : zero≠dst) (input : Fin n → Bool)
    (i stop : Fin (n+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C)) (v : ℕ)
    (h : UnaryField input i stop v) (hz : value (column zero ws)=0)
    (hcap : value (column dst ws)+v<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker) :
    let D := unaryParameter zero dst
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤(2*v+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) input (b+1+C*ws.length) (driveStart D 0 i (b+1) tape) as ∧
      FirstExit (drive D) input (nodeExit unaryDone) (driveStart D 0 i (b+1) tape) as
        (driveStart D 2 stop (b+1) u) ∧
      Rows u (b+1) w' ∧ w'.length=ws.length ∧
      value (column dst w')=value (column dst ws)+v ∧
      (∀ p, p≠dst → column p w'=column p ws) ∧
      (∀ x, x≤b ∨ b+C*ws.length<x → u x=tape x) := by
  obtain ⟨w',hh,hv,hp⟩ := unary_until zero dst hne input i stop ws v h hz hcap
  obtain ⟨as,u,ht,hs,he,hu,ho⟩ := hh.replay b tape hl hw hm
  rw [List.length_replicate] at ht
  exact ⟨as,u,w',ht,hs,he,hu,hh.live.width,hv,hp,ho⟩

/-- An actual binary input field populates the chosen work column.
No physical bit outside the bank, and no other bank column, changes. -/
theorem compiled_unary_parameter {C n : ℕ} (zero dst : Fin C) (hne : zero≠dst) (input : Fin n → Bool)
    (i stop : Fin (n+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C)) (v : ℕ)
    (h : UnaryField input i stop v) (hz : value (column zero ws)=0)
    (hcap : value (column dst ws)+v<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker) :
    let D := unaryParameter zero dst
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤4*((2*v+1)*(4*(C*ws.length)+3)) ∧
      Within (compile (drive D)) input (2*(b+1+C*ws.length)+1)
        (encode (driveStart D 0 i (b+1) tape)) as ∧
      read (unboundedStep (compile (drive D)) input)
        (encode (driveStart D 0 i (b+1) tape)) as=
          encode (driveStart D 2 stop (b+1) u) ∧
      Rows u (b+1) w' ∧ w'.length=ws.length ∧
      value (column dst w')=value (column dst ws)+v ∧
      (∀ p, p≠dst → column p w'=column p ws) ∧
      (∀ x, x≤b ∨ b+C*ws.length<x → u x=tape x) := by
  obtain ⟨as,u,w',ht,hs,he,hu,hlen,hv,hp,ho⟩ :=
    unary_parameter_first_exit zero dst hne input i stop b tape ws v h hz hcap hl hw hm
  refine ⟨expand as,u,w',?_,hs.expand,?_,hu,hlen,hv,hp,ho⟩
  · rw [Counter.expand_length]; exact Nat.mul_le_mul_left _ ht
  · rw [read_expand,he.before.replay]

end P11.Complexity.WorkTape.TwoTrack.Wide
