import P13.PhysicalControlOrdinal
import P13.PhysicalPreparedQuery
import P13.PhysicalSerial

/-! Bring the decoded source control into finite control while
preserving the numeric source register. The existing physical
decoder consumes a scratch copy. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev ControlReadSize (q C : ℕ) := 2*Wide.size C+(q+(q+1))*Wide.size C

def controlRead {C q : ℕ} (hq : 0<q) (zero src scratch : Fin C) : Source (ControlReadSize q C) 1 :=
  let A := copyRoutine zero [(src,scratch)]
  let B := drive (controlDecoder hq zero scratch)
  link A.code B A.stop (fun _ => B.initial)

def controlReadStop {C q : ℕ} : Fin (ControlReadSize q C)→Bool :=
  secondExit (nodeExit (controlDone q))

def controlReadTag {C q : ℕ} (pc : Fin (ControlReadSize q C)) : Option (Fin (q+1)) :=
  match finSumFinEquiv.symm pc with
  | .inl _ => none
  | .inr s => decodedControl q ((finProdFinEquiv (m:=q+(q+1)) (n:=Wide.size C)).symm s).1

def controlReadPC {C q : ℕ} (hq : 0<q) (zero scratch : Fin C) (p : Fin q) : Fin (ControlReadSize q C) :=
  let D := controlDecoder hq zero scratch
  rightPC (drivePC (rightPC p.castSucc) ((D.cmd (rightPC p.castSucc)).macro (c:=1)).initial)

@[simp] theorem control_read_tag {C q : ℕ} (hq : 0<q) (zero scratch : Fin C) (p : Fin q) :
    controlReadTag (controlReadPC hq zero scratch p)=some p.castSucc := by
  simp [controlReadTag,controlReadPC,rightPC,drivePC,decodedControl]

theorem control_read_first {C q N : ℕ} (hq : 0<q) (zero src scratch : Fin C)
    (hzs : zero≠scratch) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (p : Fin q)
    (hZ : value (column zero ws)=0) (hp : value (column src ws)=p.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let A := controlRead hq zero src scratch
    let initial := alignedAt A.initial i (b+1) t
    ∃ u out as, as.length≤(4*(C*ws.length)+3)+1+(p.val+1)*(4*(C*ws.length)+3) ∧
      FirstExit A x controlReadStop initial as (alignedAt (controlReadPC hq zero scratch p) i (b+1) u) ∧
      BoundedTrace A x (b+1+C*ws.length) initial as ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      ∀ k,k≠scratch → column k out=column k ws := by
  let K : List (Fin C×Fin C) := [(src,scratch)]
  let D := controlDecoder hq zero scratch
  obtain ⟨tA,hA,hDataA,hLA,hRA⟩ := copy_routine_first zero K x i b t ws hL hRows hR
  let a := runCopies K ws
  have hLenA : a.length=ws.length := runCopies_length _ _
  have hKeepA (k : Fin C) (hk : k≠scratch) : column k a=column k ws := by
    simp [a,runCopies_column,copyOrigin,K,hk]
  have hZA : value (column zero a)=0 := (congrArg value (hKeepA _ hzs)).trans hZ
  have hPA : value (column scratch a)=p.val := by
    simp [a,runCopies_column,copyOrigin,K,hp]
  obtain ⟨out,hT,hKeep⟩ := valid_control_until hq zero scratch hzs x i a ⟨0,hq⟩ p p.val
    hPA hZA (Nat.zero_add _)
  obtain ⟨bs,u,hLength,hSpaceB,hExitB,hData,hFrame⟩ := hT.replay b tA hLA hDataA (by rwa [hLenA])
  change bs.length≤(List.replicate (p.val+1) (0 : Fin 1)).length*(4*(C*a.length)+3) at hLength
  rw [List.length_replicate,hLenA] at hLength
  change BoundedTrace (drive D) x (b+1+C*a.length) _ _ at hSpaceB
  rw [hLenA] at hSpaceB
  change (∀ k,k≤b ∨ b+C*a.length<k → u k=tA k) at hFrame
  rw [hLenA] at hFrame
  obtain ⟨pc,as,hTimeA,hSpaceA,hExitA⟩ := hA.trace
  have hMid : resumeConfig (fun (_ : Fin (2*Wide.size C)) => (drive D).initial)
      (alignedAt pc i (b+1) tA)=driveStart D (leftPC ⟨0,hq⟩) i (b+1) tA := rfl
  have hAll := linked_first_exit (copyRoutine zero K).code (drive D) (copyRoutine zero K).stop
    (nodeExit (controlDone q)) (fun _ => (drive D).initial) x (0 : Fin 1) hExitA (hMid.symm ▸ hExitB)
  obtain ⟨hBound,_⟩ := hExitA.chain_bounded (copyRoutine zero K).code (drive D) (copyRoutine zero K).stop
    (fun _ => (drive D).initial) x (0 : Fin 1) hSpaceA (hMid.symm ▸ hSpaceB)
  refine ⟨u,out,as++0::bs,?_,hAll,hBound,hData,hT.live.width.trans hLenA,
    (hFrame _ (.inl le_rfl)).trans hLA,(hFrame _ (.inr (by omega))).trans hRA,
    fun k hk => (hKeep k hk).trans (hKeepA k hk)⟩
  simp only [List.length_append,List.length_cons]
  change as.length≤1*(4*(C*ws.length)+3) at hTimeA
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
