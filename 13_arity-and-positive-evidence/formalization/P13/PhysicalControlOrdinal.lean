import P13.PhysicalFirstExitLink
import P13.PhysicalTableRead.TwoTrackDriverFirstExit
import P13.PhysicalTableRead.TwoTrackWideSeek

/-! Decode the source state register into finite machine control.
The caller's source machine has a fixed number of control states,
so this loop has a fixed, input-independent number of rounds.
A code beyond the final state receives a distinct invalid tag. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def controlDecoder {C q : ℕ} (hq : 0 < q) (zero scratch : Fin C) : Driver C (q+(q+1)) 1 where
  entry := leftPC ⟨0,hq⟩
  cmd _ := ⟨.subtract,zero,scratch,true⟩
  branch p f _ _ :=
    match finSumFinEquiv.symm p with
    | .inl k =>
      if f then .next (rightPC k.castSucc) .stay
      else if h : k.val+1 < q then .next (leftPC ⟨k.val+1,h⟩) .stay
      else .next (rightPC (Fin.last q)) .stay
    | .inr _ => .accept

def decodedControl (q : ℕ) (p : Fin (q+(q+1))) : Option (Fin (q+1)) :=
  match finSumFinEquiv.symm p with
  | .inl _ => none
  | .inr tag => some tag

def controlDone (q : ℕ) (p : Fin (q+(q+1))) : Bool := (decodedControl q p).isSome

private theorem control_left {q : ℕ} (p : Fin q) : controlDone q (leftPC p)=false := by
  simp [controlDone,decodedControl,leftPC]

private theorem control_right {q : ℕ} (p : Fin (q+1)) : controlDone q (rightPC p)=true := by
  simp [controlDone,decodedControl,rightPC]

theorem valid_control_until {C q n : ℕ} (hq : 0 < q) (zero scratch : Fin C) (hZS : zero≠scratch)
    (input : Fin n→Bool) (i : Fin (n+2)) (ws : List (Row C)) (p target : Fin q) (v : ℕ)
    (hCount : value (column scratch ws)=v) (hZ : value (column zero ws)=0)
    (hTarget : p.val+v=target.val) :
    ∃ u,Until (controlDecoder hq zero scratch) input (controlDone q)
      ⟨leftPC p,i,ws⟩ (List.replicate (v+1) 0) ⟨rightPC target.castSucc,i,u⟩ ∧
      (∀ k,k≠scratch→column k u=column k ws) := by
  let D := controlDecoder hq zero scratch
  induction v generalizing ws p with
  | zero =>
    have he : p=target := Fin.ext (by simpa using hTarget)
    subst target
    let z := evaluate .subtract zero scratch true ws
    have hz : z.1=true := (bank_borrow_iff zero scratch ws hZ).mpr hCount
    have hStep : nextLive D input ⟨leftPC p,i,ws⟩ 0=
        some ⟨rightPC p.castSucc,i,z.2⟩ := by
      simp [nextLive,D,controlDecoder,Command.effect,leftPC,hz,←show z=evaluate .subtract zero scratch true ws from rfl,move]
    exact ⟨z.2,.more (control_left _) hStep (.done (control_right _)),
      fun _ hk => other_column .subtract zero scratch _ true ws hk⟩
  | succ v ih =>
    let z := evaluate .subtract zero scratch true ws
    have hz : z.1=false := by
      cases hf : z.1
      · rfl
      · have he := (bank_borrow_iff zero scratch ws hZ).mp hf
        omega
    have hp : p.val+1 < q := by have := target.isLt; omega
    let r : Fin q := ⟨p.val+1,hp⟩
    have hStep : nextLive D input ⟨leftPC p,i,ws⟩ 0=some ⟨leftPC r,i,z.2⟩ := by
      simp [nextLive,D,controlDecoder,Command.effect,leftPC,hz,←show z=evaluate .subtract zero scratch true ws from rfl,move,hp,r]
    have hz0 := (congrArg value (other_column .subtract zero scratch zero true ws hZS)).trans hZ
    have hs := subtract_value zero scratch true ws
    change value (column scratch z.2)+value (column zero ws)+Register.bit true=
      value (column scratch ws)+2^ws.length*Register.bit z.1 at hs
    simp [hCount,hZ,hz,Register.bit] at hs
    have hzV : value (column scratch z.2)=v := by omega
    obtain ⟨u,hu,hOther⟩ := ih z.2 r hzV hz0 (by dsimp [r]; omega)
    refine ⟨u,.more (control_left _) hStep hu,?_⟩
    exact fun k hk => (hOther k hk).trans (other_column .subtract zero scratch k true ws hk)

theorem invalid_control_until {C q n : ℕ} (hq : 0 < q) (zero scratch : Fin C) (hZS : zero≠scratch)
    (input : Fin n→Bool) (i : Fin (n+2)) (ws : List (Row C)) (p : Fin q)
    (hZ : value (column zero ws)=0) (hBad : q≤p.val+value (column scratch ws)) :
    ∃ u,Until (controlDecoder hq zero scratch) input (controlDone q)
      ⟨leftPC p,i,ws⟩ (List.replicate (q-p.val) 0) ⟨rightPC (Fin.last q),i,u⟩ ∧
      (∀ k,k≠scratch→column k u=column k ws) := by
  let D := controlDecoder hq zero scratch
  generalize hCount : q-p.val=v
  induction v generalizing ws p with
  | zero =>
    have hp := p.isLt
    omega
  | succ v ih =>
    let z := evaluate .subtract zero scratch true ws
    have hp0 := p.isLt
    have hz : z.1=false := by
      cases hf : z.1
      · rfl
      · have he := (bank_borrow_iff zero scratch ws hZ).mp hf
        omega
    by_cases hp : p.val+1 < q
    · let r : Fin q := ⟨p.val+1,hp⟩
      have hStep : nextLive D input ⟨leftPC p,i,ws⟩ 0=some ⟨leftPC r,i,z.2⟩ := by
        simp [nextLive,D,controlDecoder,Command.effect,leftPC,hz,←show z=evaluate .subtract zero scratch true ws from rfl,move,hp,r]
      have hz0 := (congrArg value (other_column .subtract zero scratch zero true ws hZS)).trans hZ
      have hs := subtract_value zero scratch true ws
      change value (column scratch z.2)+value (column zero ws)+Register.bit true=
        value (column scratch ws)+2^ws.length*Register.bit z.1 at hs
      simp [hZ,hz,Register.bit] at hs
      obtain ⟨u,hu,hOther⟩ := ih z.2 r hz0 (by dsimp [r]; omega) (by dsimp [r]; omega)
      exact ⟨u,.more (control_left _) hStep hu,
        fun k hk => (hOther k hk).trans (other_column .subtract zero scratch k true ws hk)⟩
    · have hv : v=0 := by omega
      subst v
      have hStep : nextLive D input ⟨leftPC p,i,ws⟩ 0=some ⟨rightPC (Fin.last q),i,z.2⟩ := by
        simp [nextLive,D,controlDecoder,Command.effect,leftPC,hz,←show z=evaluate .subtract zero scratch true ws from rfl,move,hp]
      exact ⟨z.2,.more (control_left _) hStep (.done (control_right _)),
        fun _ hk => other_column .subtract zero scratch _ true ws hk⟩

theorem compile_control_decode {C q n : ℕ} (hq : 0 < q) (zero scratch : Fin C) (hZS : zero≠scratch)
    (input : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (p : Fin q)
    (hv : value (column scratch ws)=p.val) (hz : value (column zero ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := controlDecoder hq zero scratch
    let start := encode (driveStart D D.entry i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤4*((p.val+1)*(4*(C*ws.length)+3)) ∧
      Within (compile (drive D)) input (2*(b+1+C*ws.length)+1) start as ∧
      read (unboundedStep (compile (drive D)) input) start as =
        encode (driveStart D (rightPC p.castSucc) i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      (∀ k,k≠scratch → column k out=column k ws) ∧
      (∀ j,j≤b ∨ b+C*ws.length<j → u j=t j) := by
  obtain ⟨out,hO,hOther⟩ := valid_control_until hq zero scratch hZS input i ws ⟨0,hq⟩ p p.val hv hz
    (Nat.zero_add _)
  obtain ⟨as,u,hL,hSpace,hRead,hRows,hFrame⟩ := hO.live.replay b t hl hw hr
  refine ⟨expand as,u,out,?_,hSpace.expand,?_,hRows,hO.live.width,hOther,hFrame⟩
  · rw [TwoTrack.Counter.expand_length]
    simpa only [List.length_replicate] using Nat.mul_le_mul_left 4 hL
  · exact (read_expand _ _ _ _).trans (congrArg encode hRead)

end P13.Diagnostics.Indexed.PhysicalAdapter
