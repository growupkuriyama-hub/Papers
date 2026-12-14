import P13.PhysicalSpaceFence
import P13.PhysicalTableRead.TwoTrackWideBank
import P13.PhysicalInputRead.TwoTrackLink

/-! Install a single auxiliary fence bit just after scanning the
prepared bank. The guest data are the packed bits of the old
two-track tape. No width or length is given to the control. -/
namespace P11.Complexity.WorkTape.TwoTrack.SpaceFence
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

def openTape (t : ℕ→Bool) (j : ℕ) : Symbol := (false,t j)

def installFence : Source 8 1 where
  initial := 0
  action p _ v _ :=
    if p=0 then .next 1 v .stay .right
    else if p=1 then .next 2 v .stay .right
    else if p=2 then .next (if v.2 then 1 else 3) v .stay .right
    else if p=3 then .next 4 (true,v.2) .stay .left
    else if p=4 then .next 5 v .stay .left
    else if p=5 then .next 6 v .stay .left
    else if p=6 then if v.2 then .next 5 v .stay .left else .next 7 v .stay .stay
    else .next p v .stay .stay

def installExit (p : Fin 8) : Bool := p=7

private def installAt {N : ℕ} (p : Fin 8) (i : Fin (N+2)) (j : ℕ) (t : ℕ→Symbol) : Config 8 N :=
  some (some (p,i,j,t))

private def InstallRun {N : ℕ} (x : Fin N→Bool) (cap : ℕ)
    (s : Config 8 N) (fuel : ℕ) (p : Config 8 N) : Prop :=
  FirstExit installFence x installExit s (List.replicate fuel 0) p ∧
  BoundedTrace installFence x cap s (List.replicate fuel 0)

private theorem install_prepend {N cap fuel : ℕ} (x : Fin N→Bool) {p q u : Config 8 N}
    (h0 : atExit installExit p=false) (h1 : head p≤cap)
    (hS : TwoTrack.step installFence x p 0=q) (h : InstallRun x cap q fuel u) :
    InstallRun x cap p (fuel+1) u := by
  simp only [InstallRun,List.replicate_succ]
  exact ⟨.more h0 (hS.symm ▸ h.1),.cons h1 (hS.symm ▸ h.2)⟩

private theorem install_left {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b len cap : ℕ) (t : ℕ→Symbol)
    (hf : (t (2*b)).2=false) (hp : ∀ j,b<j → j≤b+len → (t (2*j)).2=true)
    (hCap : 2*(b+len)≤cap) :
    InstallRun x cap (installAt 6 i (2*(b+len)) t) (2*len+1) (installAt 7 i (2*b) t) := by
  induction len with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero,Nat.zero_add] at hCap ⊢
    have hs : TwoTrack.step installFence x (installAt 6 i (2*b) t) 0=installAt 7 i (2*b) t := by
      simp [TwoTrack.step,installFence,installAt,hf,move,moveNat,Counter.put_same]
    exact install_prepend x rfl hCap hs ⟨.done rfl,.nil hCap⟩
  | succ len ih =>
    let j := b+len+1
    have hpJ : (t (2*j)).2=true := hp j (by unfold j; omega) (by unfold j; omega)
    have hj : 2*j≠0 := by dsimp [j]; omega
    have hj' : 2*j-1≠0 := by dsimp [j]; omega
    have ho : 2*j-1-1=2*(b+len) := by dsimp [j]; omega
    have hs : TwoTrack.step installFence x (installAt 6 i (2*j) t) 0=installAt 5 i (2*j-1) t := by
      simp [TwoTrack.step,installFence,installAt,hpJ,move,moveNat,hj,Counter.put_same]
    have hs' : TwoTrack.step installFence x (installAt 5 i (2*j-1) t) 0=installAt 6 i (2*(b+len)) t := by
      simp [TwoTrack.step,installFence,installAt,move,moveNat,hj',ho,Counter.put_same]
    have hTail := ih (fun j hj hj' => hp j hj (by omega)) (by omega)
    change InstallRun x cap (installAt 6 i (2*j) t) (2*(len+1)+1) (installAt 7 i (2*b) t)
    rw [show 2*(len+1)+1=(2*len+1)+1+1 by omega]
    exact install_prepend x rfl (show 2*j≤cap by dsimp [j]; omega) hs
      (install_prepend x rfl (show 2*j-1≤cap by dsimp [j]; omega) hs' hTail)

private theorem install_right {N cap fuel : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (j len : ℕ) (t : ℕ→Symbol) (u : Config 8 N)
    (hp : ∀ p,j≤p → p<j+len → (t (2*p)).2=true) (hCap : 2*(j+len)+1≤cap)
    (hTail : InstallRun x cap (installAt 2 i (2*(j+len)) t) fuel u) :
    InstallRun x cap (installAt 2 i (2*j) t) (fuel+2*len) u := by
  induction len generalizing j with
  | zero => simpa using hTail
  | succ len ih =>
    have hJ : (t (2*j)).2=true := hp j le_rfl (by omega)
    have hs : TwoTrack.step installFence x (installAt 2 i (2*j) t) 0=installAt 1 i (2*j+1) t := by
      simp [TwoTrack.step,installFence,installAt,hJ,move,moveNat,Counter.put_same]
    have hs' : TwoTrack.step installFence x (installAt 1 i (2*j+1) t) 0=installAt 2 i (2*(j+1)) t := by
      simp [TwoTrack.step,installFence,installAt,move,moveNat,Counter.put_same]; rfl
    have he : j+1+len=j+(len+1) := by omega
    have h' := ih (j+1) (fun p h1 h2 => hp p (by omega) (by omega))
      (by rwa [he]) (by rwa [he])
    rw [show fuel+2*(len+1)=(fuel+2*len)+1+1 by omega]
    exact install_prepend x rfl (show 2*j≤cap by omega) hs
      (install_prepend x rfl (show 2*j+1≤cap by omega) hs' h')

private theorem open_tape_set_fence (k : ℕ) (t : ℕ→Bool) :
    put (openTape t) k (true,t k)=fenceTape k t := by
  funext j
  by_cases h : j=k <;> simp [put,openTape,fenceTape,h]

theorem install_fence_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b cells : ℕ) (t : ℕ→Bool)
    (hStart : t (2*b)=false) (hEnd : t (2*(b+1+cells))=false)
    (hPayload : ∀ j,b<j → j<b+1+cells → t (2*j)=true) :
    let cap := 2*(b+1+cells)+1
    let start := installAt installFence.initial i (2*b) (openTape t)
    let endState := installAt 7 i (2*b) (fenceTape cap t)
    FirstExit installFence x installExit start (List.replicate (4*cells+7) 0) endState ∧
    BoundedTrace installFence x cap start (List.replicate (4*cells+7) 0) := by
  let e := b+1+cells
  let cap := 2*e+1
  let s := openTape t
  let u := fenceTape cap t
  have hShift : 2*(b+1)=2*b+1+1 := by omega
  have hs : TwoTrack.step installFence x (installAt 0 i (2*b) s) 0=installAt 1 i (2*b+1) s := by
    simp [TwoTrack.step,installFence,installAt,move,moveNat,Counter.put_same]
  have hs' : TwoTrack.step installFence x (installAt 1 i (2*b+1) s) 0=installAt 2 i (2*(b+1)) s := by
    simp [TwoTrack.step,installFence,installAt,move,moveNat,Counter.put_same,hShift]
  have hp : (s (2*e)).2=false := hEnd
  have hr : TwoTrack.step installFence x (installAt 2 i (2*e) s) 0=installAt 3 i cap s := by
    simp [TwoTrack.step,installFence,installAt,move,moveNat,Counter.put_same,hp,cap]
  have hx : cap≠0 := by unfold cap; omega
  have hw : TwoTrack.step installFence x (installAt 3 i cap s) 0=installAt 4 i (2*e) u := by
    have hc : cap-1=2*e := by unfold cap; omega
    simp [TwoTrack.step,installFence,installAt,move,moveNat,hx,hc,s,u,openTape,open_tape_set_fence]
  have he : 2*e≠0 := by unfold e; omega
  have he' : 2*e-1≠0 := by unfold e; omega
  have hm : 2*e-1-1=2*(b+cells) := by unfold e; omega
  have hl : TwoTrack.step installFence x (installAt 4 i (2*e) u) 0=installAt 5 i (2*e-1) u := by
    simp [TwoTrack.step,installFence,installAt,move,moveNat,he,Counter.put_same]
  have hl' : TwoTrack.step installFence x (installAt 5 i (2*e-1) u) 0=installAt 6 i (2*(b+cells)) u := by
    simp [TwoTrack.step,installFence,installAt,move,moveNat,he',hm,Counter.put_same]
  have hClean : InstallRun x cap (installAt 6 i (2*(b+cells)) u) (2*cells+1) (installAt 7 i (2*b) u) :=
    install_left x i b cells cap u hStart (fun j hj hj' => hPayload j hj (by omega)) (by unfold cap e; omega)
  have hR : InstallRun x cap (installAt 2 i (2*e) s) ((2*cells+1)+1+1+1+1) (installAt 7 i (2*b) u) :=
    install_prepend x rfl (show 2*e≤cap by unfold cap; omega) hr
      (install_prepend x rfl le_rfl hw
        (install_prepend x rfl (show 2*e≤cap by unfold cap; omega) hl
          (install_prepend x rfl (show 2*e-1≤cap by unfold cap; omega) hl' hClean)))
  have hRun := install_right x i (b+1) cells s (installAt 7 i (2*b) u)
    (fun j hj hj' => hPayload j (by omega) hj') (by unfold cap e; omega) hR
  change InstallRun x cap (installAt 0 i (2*b) s) (4*cells+7) (installAt 7 i (2*b) u)
  rw [show 4*cells+7=((2*cells+1)+1+1+1+1)+2*cells+1+1 by omega]
  exact install_prepend x rfl (show 2*b≤cap by unfold cap e; omega) hs
    (install_prepend x rfl (show 2*b+1≤cap by unfold cap e; omega) hs' hRun)

theorem install_packed_bank_fence {C N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := 2*(b+1+C*ws.length)+1
    let start := installAt installFence.initial i (2*b) (openTape (pack t))
    let last := installAt 7 i (2*b) (fenceTape cap (pack t))
    FirstExit installFence x installExit start (List.replicate (4*(C*ws.length)+7) 0) last ∧
    BoundedTrace installFence x cap start (List.replicate (4*(C*ws.length)+7) 0) := by
  apply install_fence_first
  · rw [pack_first,hl]; rfl
  · rw [pack_first,hr]; rfl
  · intro j hj hj'
    obtain ⟨bit,h⟩ := hRows.payload_at j (by omega) hj'
    rw [pack_first,h]; rfl

end P11.Complexity.WorkTape.TwoTrack.SpaceFence
