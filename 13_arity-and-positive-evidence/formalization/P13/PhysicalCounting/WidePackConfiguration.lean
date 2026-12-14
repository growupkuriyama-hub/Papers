import P13.PhysicalPackRank
import P13.PhysicalSerial

/-! A physical re-encoder for a prepared successor configuration in
eight columns of a wider bank. The caller retains the comparison
target elsewhere; the final ordinal replaces the prepared word-plus-two
accumulator. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def wideHorner {C : ℕ} (zero counter base acc : Fin C) : AlignedRoutine :=
  ⟨3*Wide.size C,drive (multiplyAdd zero counter base acc),nodeExit multiplyDone⟩

theorem wide_horner_first {C N : ℕ} (zero counter base acc : Fin C)
    (h₁ : zero≠counter) (h₂ : zero≠acc) (h₃ : counter≠acc) (h₄ : base≠counter) (h₅ : base≠acc)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column zero ws)=0)
    (hFit : value (column acc ws)+value (column counter ws)*value (column base ws)<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    ∃ u out d, AlignedRun (wideHorner zero counter base acc) x i (b+1) (b+1+C*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      value (column acc out)=value (column acc ws)+value (column counter ws)*value (column base ws) ∧
      ∀ p,p≠counter→p≠acc→column p out=column p ws := by
  let D := multiplyAdd zero counter base acc
  obtain ⟨out,hRun,hV,hKeep⟩ := multiplyAdd_until zero counter base acc h₁ h₂ h₃ h₄ h₅
    x i ws _ rfl hZero hFit
  obtain ⟨as,u,_,hB,hE,hData,hFrame⟩ := hRun.replay b t hL hRows hR
  let pc := drivePC (2 : Fin 3) (((D.cmd 2).macro (c:=1)).initial)
  change (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) at hFrame
  exact ⟨u,out,as.length,⟨⟨pc,as,le_rfl,hB,hE⟩⟩,hData,hRun.live.width,
    (hFrame _ (.inl le_rfl)).trans hL,(hFrame _ (.inr (by omega))).trans hR,hV,hKeep⟩

def widePackConfiguration {C : ℕ} (L : Fin 8↪Fin C) : AlignedRoutine :=
  (wideHorner (L 0) (L 1) (L 2) (L 3)).thenCall
    ((wideHorner (L 0) (L 3) (L 4) (L 5)).thenCall (wideHorner (L 0) (L 5) (L 6) (L 7)))

theorem wide_pack_configuration_first {C q N k : ℕ}
    (L : Fin 8↪Fin C) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1))
    (word : Fin (2^(k+1))) (h0 : value (column (L 0) ws)=0)
    (h1 : value (column (L 1) ws)=s.val) (h2 : value (column (L 2) ws)=N+2)
    (h3 : value (column (L 3) ws)=I.val) (h4 : value (column (L 4) ws)=k+1)
    (h5 : value (column (L 5) ws)=J.val) (h6 : value (column (L 6) ws)=2^(k+1))
    (h7 : value (column (L 7) ws)=word.val+2)
    (hFit : (activeRank s I J word).val<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    ∃ u out d, AlignedRun (widePackConfiguration L) x i (b+1) (b+1+C*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      value (column (L 7) out)=(activeRank s I J word).val ∧
      ∀ p,p∉Set.range L→column p out=column p ws := by
  let a := I.val+s.val*(N+2)
  let c := J.val+a*(k+1)
  have hRank : word.val+2+c*2^(k+1)=(activeRank s I J word).val := by
    rw [activeRank_value]
    dsimp only [a,c]
    ring
  have hFitC : c<2^ws.length := by
    have hLe : c≤c*2^(k+1) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact (hLe.trans (Nat.le_add_left _ _)).trans_lt (hRank.symm ▸ hFit)
  have hFitA : a<2^ws.length :=
    ((Nat.le_mul_of_pos_right a (by omega : 0<k+1)).trans (Nat.le_add_left _ _)).trans_lt hFitC
  have diff (i j : Fin 8) (h : i≠j) : L i≠L j := fun e => h (L.injective e)
  obtain ⟨ta,wa,_,hA,hRowsA,hLenA,hLA,hRA,hAVal,hKeepA⟩ :=
    wide_horner_first (L 0) (L 1) (L 2) (L 3) (diff _ _ (by decide)) (diff _ _ (by decide))
      (diff _ _ (by decide)) (diff _ _ (by decide)) (diff _ _ (by decide)) x i b t ws h0
      (by rwa [h1,h2,h3]) hL hRows hR
  have ha : value (column (L 3) wa)=a := by rwa [h1,h2,h3] at hAVal
  have hKeepA' (j : Fin 8) (h₁ : j≠1) (h₃ : j≠3) : column (L j) wa=column (L j) ws :=
    hKeepA _ (diff _ _ h₁) (diff _ _ h₃)
  obtain ⟨tb,wb,_,hB,hRowsB,hLenB,hLB,hRB,hBVal,hKeepB⟩ :=
    wide_horner_first (L 0) (L 3) (L 4) (L 5) (diff _ _ (by decide)) (diff _ _ (by decide))
      (diff _ _ (by decide)) (diff _ _ (by decide)) (diff _ _ (by decide)) x i b ta wa
      (by rw [hKeepA' _ (by decide) (by decide),h0])
      (by rwa [hKeepA' (5 : Fin 8) (by decide) (by decide),hKeepA' (4 : Fin 8) (by decide) (by decide),h4,h5,ha,hLenA])
      hLA hRowsA (by rwa [hLenA])
  have hc : value (column (L 5) wb)=c := by
    rwa [hKeepA' (5 : Fin 8) (by decide) (by decide),hKeepA' (4 : Fin 8) (by decide) (by decide),h4,h5,ha] at hBVal
  have hLen := hLenB.trans hLenA
  have hKeepB' (j : Fin 8) (h₁ : j≠1) (h₃ : j≠3) (h₅ : j≠5) : column (L j) wb=column (L j) ws :=
    (hKeepB _ (diff _ _ h₃) (diff _ _ h₅)).trans (hKeepA' _ h₁ h₃)
  obtain ⟨u,out,_,hC,hData,hLenC,hLeft,hRight,hVal,hKeepC⟩ :=
    wide_horner_first (L 0) (L 5) (L 6) (L 7) (diff _ _ (by decide)) (diff _ _ (by decide))
      (diff _ _ (by decide)) (diff _ _ (by decide)) (diff _ _ (by decide)) x i b tb wb
      (by rw [hKeepB' _ (by decide) (by decide) (by decide),h0])
      (by rwa [hKeepB' (7 : Fin 8) (by decide) (by decide) (by decide),
        hKeepB' (6 : Fin 8) (by decide) (by decide) (by decide),h6,h7,hc,hRank,hLen])
      hLB hRowsB (by rwa [hLenB])
  rw [hLenA] at hB
  rw [hLen] at hC hRight
  rw [hKeepB' (7 : Fin 8) (by decide) (by decide) (by decide),
    hKeepB' (6 : Fin 8) (by decide) (by decide) (by decide),h6,h7,hc,hRank] at hVal
  refine ⟨u,out,_,hA.then (hB.then hC),hData,hLenC.trans hLen,hLeft,hRight,hVal,?_⟩
  intro p hp
  have h (j : Fin 8) : p≠L j := fun e => hp ⟨j,e.symm⟩
  exact (hKeepC _ (h _) (h _)).trans ((hKeepB _ (h _) (h _)).trans (hKeepA _ (h _) (h _)))

end P13.Diagnostics.Indexed.PhysicalAdapter
