import P11.TwoTrackLayerLoop

/-! Recover the literal target of the encoded graph after the
rounds. Rewind and skip the first two unary fields, clear querySlot,
then read the final field into it without overwriting the survivor
count, depth or source. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

private theorem target_fields {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N) :
    ∃ j : Fin (Wide.graphSize s z+2),
      Wide.FieldSequence (Wide.graphInput A s z) 1
        ([(ev dim,N),(sourceSlot,s.val)] : List (Fin slots × ℕ)) j ∧
      Wide.UnaryField (Wide.graphInput A s z) j (Wide.graphDataStart s z) z.val := by
  have h := Wide.graph_fields A s z (ev dim) sourceSlot querySlot
  change Wide.FieldSequence (Wide.graphInput A s z) 1
    [(ev dim,N),(sourceSlot,s.val),(querySlot,z.val)] (Wide.graphDataStart s z) at h
  cases h with
  | cons h₁ hrest =>
    cases hrest with
    | cons h₂ hrest =>
      cases hrest with
      | cons h₃ hlast =>
        cases hlast
        exact ⟨_,.cons h₁ (.cons h₂ (.nil _)),h₃⟩

def clearTarget : Wide.Command slots := ⟨.copy,ev zero,querySlot,false⟩
def clearTargetDriver : Wide.Driver slots 2 1 where
  cmd _ := clearTarget
  entry := 0
  branch _ _ _ _ := .next 1 .stay

def clearTargetExit (p : Fin 2) : Bool := p==1
abbrev clearTargetSize := 2*Wide.size slots

def targetDigits : Source (3*Wide.size slots) 1 := Wide.drive (Wide.unaryParameter (ev zero) querySlot)

abbrev targetFromFieldSize := clearTargetSize+3*Wide.size slots
def targetFromField : Source targetFromFieldSize 1 :=
  link (Wide.drive clearTargetDriver) targetDigits (Wide.nodeExit clearTargetExit) (fun _ => targetDigits.initial)
def targetFromFieldExit : Fin targetFromFieldSize → Bool := finalExit (Wide.nodeExit Wide.unaryDone)

abbrev finalTargetSize := 6+targetFromFieldSize
def finalTargetUnary : Source finalTargetSize 1 :=
  link (Wide.origin 2) targetFromField (Wide.originExit (F:=2)) (fun _ => targetFromField.initial)
def finalTarget : Source finalTargetSize 2 := singleChoice finalTargetUnary 2
def finalTargetExit : Fin finalTargetSize → Bool := finalExit targetFromFieldExit

def finalTargetStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config finalTargetSize n :=
  mapConfig leftPC (Wide.originStart (F:=2) i (2*(b+1)) t)

def finalTargetDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config finalTargetSize n :=
  mapConfig rightPC (mapConfig rightPC
    (Wide.driveStart (Wide.unaryParameter (ev zero) querySlot) 2 i (2*(b+1)) t))

private theorem clear_replay {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) (xs : List (Row slots))
    (hl : t j=marker) (hw : Rows t (j+1) xs) (hr : t (j+1+slots*xs.length)=marker) :
    ∃ w u, w.length≤4*(slots*xs.length)+3 ∧
      FirstExit (Wide.drive clearTargetDriver) inp (Wide.nodeExit clearTargetExit)
        (Wide.driveStart clearTargetDriver 0 i (j+1) t) w
        (Wide.driveStart clearTargetDriver 1 i (j+1) u) ∧
      BoundedTrace (Wide.drive clearTargetDriver) inp (j+1+slots*xs.length)
        (Wide.driveStart clearTargetDriver 0 i (j+1) t) w ∧
      Rows u (j+1) (clearTarget.effect xs).2 ∧
      (∀ p, p≤j ∨ j+slots*xs.length<p → u p=t p) := by
  have h0 : Wide.nextLive clearTargetDriver inp ⟨0,i,xs⟩ 0=some ⟨1,i,(clearTarget.effect xs).2⟩ := rfl
  have h : Wide.Until clearTargetDriver inp clearTargetExit ⟨0,i,xs⟩ [0] ⟨1,i,(clearTarget.effect xs).2⟩ :=
    .more rfl h0 (.done rfl)
  obtain ⟨w,u,hl',hs,hf,hw',ho⟩ := h.replay j t hl hw hr
  exact ⟨w,u,by simpa using hl',hf,hs,hw',ho⟩

/-- Re-read the actual target header from any current input-head
position. All work columns except the selected target are unchanged. -/
theorem final_target_replay {N b W : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (hcap : Wide.graphSize s z<2^W) :
    let inp := Wide.graphInput A s z
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      FirstExit finalTarget inp finalTargetExit (finalTargetStart i b B.tape) w
        (finalTargetDone (Wide.graphDataStart s z) b V.tape) ∧
      BoundedTrace finalTarget inp (2*(b+1+C*W)) (finalTargetStart i b B.tape) w ∧
      value (column querySlot V.rows)=z.val ∧
      (∀ p, p≠querySlot → column p V.rows=column p B.rows) := by
  let inp := Wide.graphInput A s z
  let k := 2*(b+1+C*W)
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (U : ℕ) : 2*b+1+1+slots*U=2*(b+1+C*U) := by
    change 2*b+1+1+(2*C)*U=2*(b+1+C*U)
    ring
  obtain ⟨j,hskip,hfield⟩ := target_fields A s z
  obtain ⟨w,_,h₀,hs₀⟩ := Wide.origin_first_exit (k:=k) hskip i (2*(b+1)) B.tape (by dsimp [k]; omega)
  obtain ⟨v,t,_,h₁,hs₁,hw,ho⟩ := clear_replay inp j (2*b+1) B.tape B.rows
    B.leftPartner (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  let ws := (clearTarget.effect B.rows).2
  have hwid : ws.length=B.rows.length := Wide.eval_length ..
  have hz : value (column (ev zero) ws)=0 := by
    rw [show column (ev zero) ws=column (ev zero) B.rows from
      Wide.other_column _ _ _ _ _ _ (by decide),B.zeroed]
  have hval : value (column querySlot ws)=0 := by
    rw [show column querySlot ws=column (ev zero) B.rows from Wide.copy_destination ..,B.zeroed]
  have hfit : value (column querySlot ws)+z.val<2^ws.length := by
    rw [hval,hwid,B.width,Nat.zero_add]
    have hN : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
    have hz := z.isLt
    omega
  have hleft : t (2*b+1)=marker := (ho _ (.inl le_rfl)).trans B.leftPartner
  have hright : t (2*b+1+1+slots*ws.length)=marker := by
    rw [hwid,ho _ (.inr (by omega)),hend]; exact B.right
  obtain ⟨a,u,ws',_,hs₂,h₂,hrows,hlen,hfin,hkeep,houtside⟩ :=
    Wide.unary_parameter_first_exit (ev zero) querySlot (by decide) inp j (Wide.graphDataStart s z)
      (2*b+1) t ws z.val hfield hz hfit hleft hw hright
  rw [hpos] at h₁ h₂ hrows
  rw [hend,hpos,B.width] at hs₁
  rw [hend,hpos,hwid,B.width] at hs₂
  have hh : resumeConfig (fun (_ : Fin clearTargetSize) => targetDigits.initial)
      (Wide.driveStart clearTargetDriver 1 j (2*(b+1)) t)=
      Wide.driveStart (Wide.unaryParameter (ev zero) querySlot) 0 j (2*(b+1)) t := rfl
  obtain ⟨he,hs⟩ := h₁.sequential (Wide.drive clearTargetDriver) targetDigits
    (Wide.nodeExit clearTargetExit) (Wide.nodeExit Wide.unaryDone) (fun _ => targetDigits.initial)
    inp 0 (hh.symm ▸ h₂) hs₁ (hh.symm ▸ hs₂)
  have ho' : resumeConfig (fun (_ : Fin 6) => targetFromField.initial)
      (Wide.originResult (F:=2) j (2*(b+1)) B.tape)=
      mapConfig leftPC (Wide.driveStart clearTargetDriver 0 j (2*(b+1)) B.tape) := rfl
  obtain ⟨hh',hb'⟩ := h₀.sequential (Wide.origin 2) targetFromField (Wide.originExit (F:=2)) targetFromFieldExit
    (fun _ => targetFromField.initial) inp 0 (ho'.symm ▸ he) hs₀ (ho'.symm ▸ hs)
  obtain ⟨hfinal,hsp⟩ := hh'.singleChoice hb' (0 : Fin 2)
  have hkeep' (p : Fin slots) (hp : p≠querySlot) : column p ws'=column p B.rows :=
    (hkeep p hp).trans (Wide.other_column _ _ _ _ _ _ hp)
  let V : Bank N b W := by
    refine ⟨u,ws',(hlen.trans hwid).trans B.width,?_,?_,hrows,?_,?_,?_⟩
    · rw [houtside _ (.inl (by omega)),ho _ (.inl (by omega))]; exact B.left
    · rw [houtside _ (.inl le_rfl),hleft]
    · rw [hlen,hwid,←hend,←hwid]
      rw [houtside _ (.inr (by omega))]
      exact hright
    · rw [hkeep' _ (by decide),B.zeroed]
    · rw [hkeep' _ (by decide),B.dimension]
  exact ⟨_,V,hfinal,hsp,by simpa [hval] using hfin,hkeep'⟩

theorem final_target_first_return {N b W : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (hcap : Wide.graphSize s z<2^W)
    {w : List (Fin 2)} {o : Config finalTargetSize (Wide.graphSize s z)}
    (h : FirstExit finalTarget (Wide.graphInput A s z) finalTargetExit (finalTargetStart i b B.tape) w o) :
    ∃ V : Bank N b W, o=finalTargetDone (Wide.graphDataStart s z) b V.tape ∧
      value (column querySlot V.rows)=z.val ∧
      (∀ p, p≠querySlot → column p V.rows=column p B.rows) := by
  obtain ⟨_,V,ht,_,hq,hc⟩ := final_target_replay A s z i B hcap
  exact ⟨V,h.same_result (fun p a d => by simp [finalTarget]) ht,hq,hc⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
