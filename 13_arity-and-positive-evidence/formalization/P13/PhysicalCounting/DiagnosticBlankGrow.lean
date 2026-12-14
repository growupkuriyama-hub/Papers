import P13.PhysicalCounting.DiagnosticBlankFence
import P13.PhysicalCounting.DiagnosticGrowLoop

/-! Fixed finite control from a blank tape to input-dependent
workspace. With 22 fixed rows and 8 high rows per input-length bit,
the sole remaining fence lies at the join of the old and new rows. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value)

def blankGrow (extra pad : ℕ) := link (blankFenced extra) (growLoop 128 pad)
  (blankFencedExit extra) (fun _ => (growLoop 128 pad).initial)

def blankGrowExit (extra pad : ℕ) :=
  secondExit (q:=((EntrySize 7+2)+((3+paddingControls 128 extra)+3))+((3+(128*extra+1))+2+3))
    (growStop 128 pad)

theorem blank_grow_first {n : ℕ} (x : Fin n→Bool) (extra pad : ℕ) (hExtra : 0<extra) :
    let ell := Length.width n
    let i := (⟨n+1,by omega⟩ : Fin (n+2))
    let rows := ell+extra+ell*pad
    ∃ (u : ℕ→Symbol) (orig : List (Row 128)) (as : List (Fin 1)),
      orig.length=ell ∧ FencedBank diagnosticOrigin (extra+ell*pad) orig u ∧
      unmarked (1 : Fin 128) orig=0 ∧ value (column 0 orig)=n ∧
      (∀ c : Fin 128,c.val≠0→c.val≠1→value (column c orig)=0) ∧
      FirstExit (blankGrow extra pad) x (blankGrowExit extra pad) (initial (blankGrow extra pad)) as
        (mapConfig rightPC (mapConfig leftPC (mapConfig rightPC
          (bankAt 3 i (fencePos diagnosticOrigin orig) u)))) ∧
      BoundedTrace (blankGrow extra pad) x (128+128*rows) (initial (blankGrow extra pad)) as := by
  let ell := Length.width n
  let i : Fin (n+2) := ⟨n+1,by omega⟩
  let b := diagnosticOrigin
  let M := blankFenced extra
  let N := growLoop 128 pad
  let f := fun (_ : Fin (((EntrySize 7+2)+((3+paddingControls 128 extra)+3))+((3+(128*extra+1))+2+3))) =>
    N.initial
  obtain ⟨t,lo,as,hLen,hBank,hTag,hVal,hBExit,hBTrace⟩ := blank_fence_bank_first x extra hExtra
  obtain ⟨u,orig,bs,hOut,hDone,hKeep,hBank',hE,hS⟩ :=
    grow_loop_finished (C:=128) (by decide) x i b extra pad ell t lo hBank hTag
  have hL : orig.length=ell := hOut.trans hLen
  have hCap : fenceCap b (extra+ell*pad) orig=128+128*(ell+extra+ell*pad) := by
    change b+1+128*orig.length+128*(extra+ell*pad)=_
    rw [hL,Nat.mul_add,Nat.mul_add]
    dsimp [b,diagnosticOrigin]
    omega
  have hBefore : 128+128*(ell+extra)≤fenceCap b (extra+ell*pad) orig := by
    rw [hCap,Nat.mul_add]
    omega
  have hConf : resumeConfig f (mapConfig rightPC (mapConfig rightPC (sweepAt 2 i b t)))=
      bankAt N.initial i b t := rfl
  have hAll := linked_first_exit M N (blankFencedExit extra) (growStop 128 pad) f x (0 : Fin 1)
    hBExit (hConf.symm ▸ hE)
  obtain ⟨hAllB,_⟩ := hBExit.chain_bounded M N (blankFencedExit extra) f x (0 : Fin 1)
    (hBTrace.mono hBefore) (hConf.symm ▸ hS)
  refine ⟨u,orig,as++0::bs,hL,hBank',hDone,?_,?_,hAll,hCap ▸ hAllB⟩
  · rw [hKeep 0 (by decide)]
    exact hVal 0
  · intro c hn h₁
    rw [hKeep c h₁,hVal c,if_neg hn]

end P13.Diagnostics.Indexed.PhysicalAdapter
