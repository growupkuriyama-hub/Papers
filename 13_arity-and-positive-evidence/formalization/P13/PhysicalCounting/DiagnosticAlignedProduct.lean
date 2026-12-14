import P13.PhysicalCounting.DiagnosticBlankFooter
import P13.PhysicalTableRead.TwoTrackMultiplyAdd

/-! A callable multiplication block for the diagnostic register bank.
It performs exact addition loops with an explicit borrowed scratch
counter. Alignment and unrelated columns survive the call. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def productEntry {C : ℕ} (zero counter addend acc : Fin C) :=
  let D := multiplyAdd zero counter addend acc
  link (fixedAdvance 1) (drive D) advanceExit (fun _ => (drive D).initial)

def alignedProduct {C : ℕ} (zero counter addend acc : Fin C) :=
  link (productEntry zero counter addend acc) leftOne (secondExit (nodeExit multiplyDone)) (fun _ => 0)

def alignedProductExit (C : ℕ) : Fin ((2+3*Wide.size C)+2)→Bool :=
  secondExit leftOneExit

theorem aligned_product_first {C N : ℕ} (zero counter addend acc : Fin C) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (hZero : value (column zero ws)=0)
    (hFit : value (column acc ws)+value (column counter ws)*value (column addend ws)<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let P := alignedProduct zero counter addend acc
    let top := b+1+C*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)),
      as.length≤(2*value (column counter ws)+1)*(4*(C*ws.length)+3)+4 ∧
      FirstExit P x (alignedProductExit C) (bankAt P.initial i b t) as (mapConfig rightPC (bankAt 1 i b u)) ∧
      BoundedTrace P x top (bankAt P.initial i b t) as ∧ Rows u (b+1) zs ∧
      zs.length=ws.length ∧ u b=marker ∧ u top=marker ∧
      value (column acc zs)=value (column acc ws)+value (column counter ws)*value (column addend ws) ∧
      (∀ c,c≠counter→c≠acc→column c zs=column c ws) := by
  let top := b+1+C*ws.length
  let D := multiplyAdd zero counter addend acc
  let E := productEntry zero counter addend acc
  let stop := nodeExit (C:=C) multiplyDone
  let f := fun (_ : Fin 2) => (drive D).initial
  let g := fun (_ : Fin (2+3*Wide.size C)) => (0 : Fin 2)
  obtain ⟨out,hRun,hVal,hKeep⟩ :=
    multiplyAdd_until zero counter addend acc hzc hza hca hac haa x i ws _ rfl hZero hFit
  obtain ⟨as,u,hT,hS,hE,hOut,hF⟩ := hRun.replay b t hL hRows hR
  rw [List.length_replicate] at hT
  change as.length≤(2*value (column counter ws)+1)*(4*(C*ws.length)+3) at hT
  obtain ⟨hA,hB⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  have hEntry : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=driveStart D 0 i (b+1) t := rfl
  have hAll := linked_first_exit (fixedAdvance 1) (drive D) advanceExit stop f x (0 : Fin 1)
    hA (hEntry.symm ▸ hE)
  obtain ⟨hAllB,_⟩ := hA.chain_bounded (fixedAdvance 1) (drive D) advanceExit f x (0 : Fin 1)
    (hB.mono (Nat.le_add_right ..)) (hEntry.symm ▸ hS)
  obtain ⟨hEnd,hEndB⟩ := left_one_step x i b u
  have hExit : resumeConfig g (mapConfig rightPC (driveStart D 2 i (b+1) u))=bankAt 0 i (b+1) u := rfl
  have hFull := linked_first_exit E leftOne (secondExit stop) leftOneExit g x (0 : Fin 1)
    hAll (hExit.symm ▸ hEnd)
  obtain ⟨hFullB,_⟩ := hAll.chain_bounded E leftOne (secondExit stop) g x (0 : Fin 1)
    hAllB (hExit.symm ▸ hEndB.mono (Nat.le_add_right ..))
  refine ⟨u,out,_,?_,hFull,hFullB,hOut,hRun.live.width,(hF b (.inl le_rfl)).trans hL,
    (hF top (.inr (by dsimp [top]; omega))).trans hR,hVal,hKeep⟩
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
