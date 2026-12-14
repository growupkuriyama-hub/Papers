import P13.PhysicalCounting.DiagnosticBlankGrow
import P13.PhysicalCounting.DiagnosticUnfence

/-! Complete the blank workspace initializer: materialize the fence,
rewind, and clear the marking column by copying a known zero column.
The resulting real bank is aligned and has no remaining scratch state. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def eraseColumn {C : ℕ} (zero tag : Fin C) :=
  link (fixedAdvance 1) (Wide.program (c:=1) .copy zero tag false) advanceExit
    (fun _ => (Wide.program (c:=1) .copy zero tag false).initial)

private theorem copy_without_flag {C : ℕ} (zero tag : Fin C) (ws : List (Row C)) :
    (evaluate .copy zero tag false ws).1=false := by
  induction ws with
  | nil => rfl
  | cons a as ih => exact ih

theorem erase_column_first {C n : ℕ} (zero tag : Fin C) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hr : t (b+1+C*ws.length)=marker)
    (hData : Rows t (b+1) ws) (hZero : value (column zero ws)=0) :
    let top := b+1+C*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)),
      as.length≤4*(C*ws.length)+4 ∧
      FirstExit (eraseColumn zero tag) x (secondExit (Wide.exit (C:=C)))
        (bankAt (eraseColumn zero tag).initial i b t) as
        (mapConfig rightPC (Wide.active (Wide.done false) i b u)) ∧
      BoundedTrace (eraseColumn zero tag) x top (bankAt (eraseColumn zero tag).initial i b t) as ∧
      zs.length=ws.length ∧ Rows u (b+1) zs ∧ u b=marker ∧ u top=marker ∧
      value (column tag zs)=0 ∧ (∀ c : Fin C,c≠tag→column c zs=column c ws) := by
  let P := Wide.program (c:=1) .copy zero tag false
  let q := evaluate .copy zero tag false ws
  let f := fun (_ : Fin 2) => P.initial
  let top := b+1+C*ws.length
  obtain ⟨hM,hMB⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  obtain ⟨bs,u,hT,hCopy,hB,hRows,hKeep⟩ :=
    bank_first_exit .copy zero tag false (0 : Fin 1) x i b t ws hl hData hr
  have hFlag : q.1=false := copy_without_flag zero tag ws
  change FirstExit P x (Wide.exit (C:=C)) (Wide.active (Wide.ready zero false) i (b+1) t)
      bs (Wide.active (Wide.done q.1) i b u) at hCopy
  rw [hFlag] at hCopy
  have hStart : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=
      Wide.active (Wide.ready zero false) i (b+1) t := rfl
  have hE := linked_first_exit (fixedAdvance 1) P advanceExit (Wide.exit (C:=C)) f x
    (0 : Fin 1) hM (hStart.symm ▸ hCopy)
  obtain ⟨hSpace,_⟩ := hM.chain_bounded (fixedAdvance 1) P advanceExit f x (0 : Fin 1)
    (hMB.mono (Nat.le_add_right ..)) (hStart.symm ▸ hB)
  refine ⟨u,q.2,_,?_,hE,hSpace,eval_length ..,hRows,(hKeep b (.inl le_rfl)).trans hl,?_,?_,?_⟩
  · simp only [List.length_replicate,List.length_append,List.length_cons]; omega
  · exact (hKeep top (.inr (by dsimp [top]; omega))).trans hr
  · exact (congrArg value (copy_destination zero tag false ws)).trans hZero
  · exact fun c hc => other_column .copy zero tag c false ws hc

def tidyBank {C : ℕ} (zero tag : Fin C) := link restoreFence (eraseColumn zero tag)
  (secondExit sweepExit) (fun _ => (eraseColumn zero tag).initial)

def tidyExit (C : ℕ) : Fin (((2+3)+(2+Wide.size C)))→Bool :=
  secondExit (secondExit (Wide.exit (C:=C)))

theorem tidy_bank_first {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b extra : ℕ)
    (ws : List (Row C)) (t : ℕ→Symbol) (B : FencedBank b extra ws t)
    (zero tag : Fin C) (hZero : value (column zero ws)=0) :
    let top := fenceCap b extra ws
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)),
      zs.length=ws.length+extra ∧ Rows u (b+1) zs ∧ u b=marker ∧ u top=marker ∧
      (∀ c,value (column c zs)=if c=tag then 0 else value (column c ws)) ∧
      FirstExit (tidyBank zero tag) x (tidyExit C)
        (bankAt (tidyBank zero tag).initial i (fencePos b ws) t) as
        (mapConfig rightPC (mapConfig rightPC (Wide.active (Wide.done false) i b u))) ∧
      BoundedTrace (tidyBank zero tag) x top (bankAt (tidyBank zero tag).initial i (fencePos b ws) t) as := by
  let top := fenceCap b extra ws
  let v := ws++List.replicate extra (fun (_ : Fin C) => false)
  let s := put t (fencePos b ws) (Counter.payload false)
  let R := eraseColumn zero tag
  let f := fun (_ : Fin (2+3)) => R.initial
  obtain ⟨as,_,hE,hB,hRows,hL,hR⟩ := unfence_first x i b extra ws t B
  have hV : v.length=ws.length+extra := by simp [v]
  have he : b+1+C*v.length=top := by
    rw [hV,Nat.mul_add,←Nat.add_assoc]
    rfl
  have hZ : value (column zero v)=0 := (value_column_zero_extension ws zero extra).trans hZero
  obtain ⟨u,zs,bs,_,hRE,hRB,hLen,hData,hLeft,hRight,hTag,hKeep⟩ :=
    erase_column_first zero tag x i b s v hL hR hRows hZ
  rw [he] at hRB hRight
  have hStart : resumeConfig f (mapConfig rightPC (sweepAt 2 i b s))=bankAt R.initial i b s := rfl
  have hExit := linked_first_exit restoreFence R (secondExit sweepExit) (secondExit (Wide.exit (C:=C))) f x
    (0 : Fin 1) hE (hStart.symm ▸ hRE)
  obtain ⟨hBound,_⟩ := hE.chain_bounded restoreFence R (secondExit sweepExit) f x (0 : Fin 1)
    hB (hStart.symm ▸ hRB)
  refine ⟨u,zs,as++0::bs,hLen.trans hV,hData,hLeft,hRight,?_,hExit,hBound⟩
  intro c
  by_cases hc : c=tag
  · subst c; simpa only [if_true] using hTag
  · rw [if_neg hc,hKeep c hc]
    exact value_column_zero_extension ws c extra

def blankWorkspace (extra pad : ℕ) :=
  link (blankGrow extra pad) (tidyBank (44 : Fin 128) (1 : Fin 128))
    (blankGrowExit extra pad) (fun _ => (tidyBank (44 : Fin 128) (1 : Fin 128)).initial)


abbrev BlankGrowControl (extra pad : ℕ) :=
  (((EntrySize 7+2)+((3+paddingControls 128 extra)+3))+((3+(128*extra+1))+2+3))+
    ((2+(4+(128+1)))+(3+((3+paddingControls 128 pad)+3)))

def blankWorkspaceExit (extra pad : ℕ) :
    Fin (BlankGrowControl extra pad+((2+3)+(2+Wide.size 128)))→Bool :=
  secondExit (tidyExit 128)

theorem blank_workspace_first {n : ℕ} (x : Fin n→Bool) (extra pad : ℕ) (hExtra : 0<extra) :
    let ell := Length.width n
    let i := (⟨n+1,by omega⟩ : Fin (n+2))
    let rows := ell+extra+ell*pad
    let top := 128+128*rows
    ∃ (u : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1)),
      ws.length=rows ∧ Rows u 128 ws ∧ u diagnosticOrigin=marker ∧ u top=marker ∧
      (∀ c : Fin 128,value (column c ws)=if c.val=0 then n else 0) ∧
      FirstExit (blankWorkspace extra pad) x (blankWorkspaceExit extra pad)
        (initial (blankWorkspace extra pad)) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
          (Wide.active (Wide.done false) i diagnosticOrigin u)))) ∧
      BoundedTrace (blankWorkspace extra pad) x top (initial (blankWorkspace extra pad)) as := by
  let ell := Length.width n
  let b := diagnosticOrigin
  let i : Fin (n+2) := ⟨n+1,by omega⟩
  let M := blankGrow extra pad
  let z : Fin 128 := 44
  let tag : Fin 128 := 1
  let N := tidyBank z tag
  let f := fun (_ : Fin (BlankGrowControl extra pad)) => N.initial
  obtain ⟨t,orig,as,hLen,hBank,_,hInput,hOther,hE,hB⟩ := blank_grow_first x extra pad hExtra
  have hZero : value (column z orig)=0 := hOther z (by decide) (by decide)
  obtain ⟨u,ws,bs,hw,hData,hLeft,hRight,hVals,hTE,hTB⟩ :=
    tidy_bank_first x i b (extra+ell*pad) orig t hBank z tag hZero
  have hCap : fenceCap b (extra+ell*pad) orig=128+128*(ell+extra+ell*pad) := by
    change b+1+128*orig.length+128*(extra+ell*pad)=_
    rw [hLen,Nat.mul_add,Nat.mul_add]
    dsimp [b,diagnosticOrigin]
    omega
  rw [hCap] at hTB hRight
  have hConf : resumeConfig f (mapConfig leftPC (mapConfig rightPC (bankAt 3 i (fencePos b orig) t)))=
      bankAt N.initial i (fencePos b orig) t := rfl
  have hAll := linked_first_exit M N (blankGrowExit extra pad) (tidyExit 128) f x (0 : Fin 1)
    hE (hConf.symm ▸ hTE)
  obtain ⟨hAllB,_⟩ := hE.chain_bounded M N (blankGrowExit extra pad) f x (0 : Fin 1)
    hB (hConf.symm ▸ hTB)
  refine ⟨u,ws,as++0::bs,?_,hData,hLeft,hRight,?_,hAll,hAllB⟩
  · rw [hw,hLen]
    dsimp only [ell]
    omega
  · intro c
    rw [hVals]
    by_cases hc : c=tag
    · subst c; rfl
    · rw [if_neg hc]
      by_cases h0 : c.val=0
      · rw [if_pos h0]
        have hc0 : c=0 := Fin.ext h0
        simpa only [hc0] using hInput
      · exact (hOther c h0 (fun h => hc (Fin.ext h))).trans (if_neg h0).symm

end P13.Diagnostics.Indexed.PhysicalAdapter
