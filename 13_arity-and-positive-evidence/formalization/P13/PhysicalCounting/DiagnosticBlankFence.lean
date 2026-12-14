import P13.PhysicalCounting.DiagnosticGrowRound
import P13.PhysicalCounting.DiagnosticBlankPrefix

/-! A blank-start prefix ending with exactly the invariant needed
by the variable-width loop: input length in the low rows, an
unmarked scratch column, one fence and 22 zero high rows. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload value)

private theorem rows_split_append {C : ℕ} {p : ℕ} {t : ℕ→Symbol}
    (lo hi : List (Row C)) (h : Rows t p (lo++hi)) :
    Rows t p lo ∧ Rows t (p+C*lo.length) hi := by
  induction lo generalizing p with
  | nil => simpa using (show Rows t p [] ∧ Rows t p hi from ⟨.nil _,h⟩)
  | cons w ws ih =>
    cases h with
    | cons hW hT =>
      obtain ⟨hLo,hHi⟩ := ih hT
      refine ⟨.cons hW hLo,?_⟩
      rw [List.length_cons,Nat.mul_succ]
      rwa [show p+(C*ws.length+C)=p+C+C*ws.length by omega]


private theorem value_append_bits (u v : List Bool) :
    value (u++v)=value u+2^u.length*value v := by
  induction u with
  | nil => simp [value]
  | cons b u ih =>
    simp only [List.cons_append,value,List.length_cons,ih,pow_succ]
    ring

private theorem value_zero_bits (u : List Bool) (h : value u=0) :
    ∀ b∈u,b=false := by
  induction u with
  | nil => simp
  | cons b u ih =>
    have h0 : b=false ∧ value u=0 := by
      cases b
      · exact ⟨rfl,by simpa [value] using h⟩
      · simp [value] at h
    simpa only [List.mem_cons,forall_eq_or_imp] using ⟨h0.1,ih h0.2⟩

private theorem every_row_zero {C : ℕ} (ws : List (Row C))
    (h : ∀ k,value (column k ws)=0) (w : Row C) (hw : w∈ws) : w=fun _ => false := by
  funext k
  exact value_zero_bits _ (h k) (w k) (List.mem_map.mpr ⟨w,hw,rfl⟩)

private theorem unmarked_all_zero {C : ℕ} (tag : Fin C) (ws : List (Row C))
    (h : value (column tag ws)=0) : unmarked tag ws=ws.length := by
  unfold unmarked
  rw [List.filter_eq_self.mpr]
  intro w hw
  have hf := value_zero_bits _ h (w tag) (List.mem_map.mpr ⟨w,hw,rfl⟩)
  simp [hf]

private theorem zero_rows_payload {C : ℕ} {t : ℕ→Symbol} {j : ℕ} {ws : List (Row C)}
    (h : Rows t j ws) (hAll : ∀ w∈ws,w=fun _ => false) (p : ℕ)
    (hp : j≤p) (hCap : p<j+C*ws.length) : t p=payload false := by
  induction h with
  | nil => simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hCap; omega
  | @cons j w ws hW hTail ih =>
    simp only [List.length_cons,Nat.mul_succ] at hCap
    by_cases hlt : p<j+C
    · let k : Fin C := ⟨p-j,by omega⟩
      have hv := hW k
      rw [show j+k.val=p by dsimp [k]; omega,hAll w (.head _)] at hv
      exact hv
    · exact ih (fun v hv => hAll v (.tail _ hv)) (by omega) (by omega)

def blankFenced (k : ℕ) := link (blankPadded k) (plantFence (128*k))
  (blankPaddedExit k) (fun _ => (plantFence (128*k)).initial)

def blankFencedExit (k : ℕ) := secondExit (q:=(EntrySize 7+2)+((3+paddingControls 128 k)+3))
  (secondExit (q:=(3+(128*k+1))+2) sweepExit)

theorem blank_fence_bank_first {n : ℕ} (x : Fin n→Bool) (k : ℕ) (hk : 0<k) :
    let ell := Length.width n
    let i := (⟨n+1,by omega⟩ : Fin (n+2))
    ∃ (u : ℕ→Symbol) (orig : List (Row 128)) (as : List (Fin 1)),
      orig.length=ell ∧ FencedBank diagnosticOrigin k orig u ∧
      unmarked (1 : Fin 128) orig=ell ∧
      (∀ c : Fin 128,value (column c orig)=if c.val=0 then n else 0) ∧
      FirstExit (blankFenced k) x (blankFencedExit k) (initial (blankFenced k)) as
        (mapConfig rightPC (mapConfig rightPC (sweepAt 2 i diagnosticOrigin u))) ∧
      BoundedTrace (blankFenced k) x (128+128*(ell+k)) (initial (blankFenced k)) as := by
  let ell := Length.width n
  let b := diagnosticOrigin
  let i : Fin (n+2) := ⟨n+1,by omega⟩
  let M := blankPadded k
  let D := 128*k
  let N := plantFence D
  let f := fun (_ : Fin ((EntrySize 7+2)+((3+paddingControls 128 k)+3))) => N.initial
  obtain ⟨as,t,ws,_,hB,hE,hLen,hLeft,hRows,hRight,hValue⟩ := blank_padded_first x k hk
  let lo := ws.take ell
  let hi := ws.drop ell
  have hCat : lo++hi=ws := List.take_append_drop _ _
  have hLo : lo.length=ell := by simp [lo]; omega
  have hHi : hi.length=k := by simp [hi]; omega
  have hCap : fenceCap b k lo=128+128*(ell+k) := by
    change b+1+128*lo.length+128*k=128+128*(ell+k)
    rw [hLo,Nat.mul_add]
    dsimp [b,diagnosticOrigin]
    omega
  have hSize (c : Fin 128) :
      value (column c lo)+2^ell*value (column c hi) = if c.val=0 then n else 0 := by
    have H : column c ws=column c lo++column c hi := by rw [←hCat]; simp [column]
    have hs := hValue c
    rw [H,value_append_bits] at hs
    simpa only [column,List.length_map,hLo] using hs
  have hZeroHi (c : Fin 128) : value (column c hi)=0 := by
    have hs := hSize c
    have hb : (if c.val=0 then n else 0)<2^ell := by
      split
      · exact Length.fits_width n
      · exact Nat.two_pow_pos _
    by_contra hnz
    have hp : 1≤value (column c hi) := by omega
    have hm := Nat.mul_le_mul_left (2^ell) hp
    simp only [Nat.mul_one] at hm
    omega
  have hVal (c : Fin 128) : value (column c lo)=if c.val=0 then n else 0 := by
    have hs := hSize c
    rwa [hZeroHi,Nat.mul_zero,Nat.add_zero] at hs
  have hTags := (unmarked_all_zero 1 lo (by simpa using hVal 1)).trans hLo
  have hData : Rows t (b+1) (lo++hi) := by rwa [hCat]
  obtain ⟨hDataLo,hDataHi⟩ := rows_split_append lo hi hData
  have hR : t (b+1+128*lo.length+D)=marker := by
    rw [show b+1+128*lo.length+D=fenceCap b k lo by rfl,hCap]
    exact hRight
  have hNo (z : ℕ) (h₁ : b<z) (h₂ : z<b+1+128*lo.length+D) : t z≠marker := by
    apply rows_no_marker hData z h₁
    simp only [List.length_append,hHi]
    rw [Nat.mul_add]
    omega
  obtain ⟨bs,_,hPlant,hPlantB,hFence,hL,hR',hKeep⟩ :=
    plant_fence_first x i b (128*lo.length) D t (Nat.mul_pos (by decide) hk) hLeft hR hNo
  let u := put t (fencePos b lo) blank
  have hStart : resumeConfig f (mapConfig rightPC (mapConfig rightPC (sweepAt 2 i b t)))=
     bankAt N.initial i b t := rfl
  change BoundedTrace N x (fenceCap b k lo) (bankAt N.initial i b t) bs at hPlantB
  have hFull := linked_first_exit M N (blankPaddedExit k) (secondExit sweepExit) f x
    (0 : Fin 1) hE (hStart.symm ▸ hPlant)
  obtain ⟨hFullB,_⟩ := hE.chain_bounded M N (blankPaddedExit k) f x (0 : Fin 1)
    (hCap.symm ▸ hB) (hStart.symm ▸ hPlantB)
  have hHigh (z : ℕ) (h₁ : fencePos b lo<z) (h₂ : z<fenceCap b k lo) :
      u z=payload false := by
    have hh : z<b+1+128*lo.length+128*hi.length := by rw [hHi]; exact h₂
    have h0 : b+1+128*lo.length≤z := Nat.le_of_lt h₁
    have hU : u z=t z := hKeep z (Ne.symm (Nat.ne_of_lt h₁))
    rw [hU]
    exact zero_rows_payload hDataHi (every_row_zero hi hZeroHi) z h0 hh
  have hBank : FencedBank b k lo u :=
    ⟨hDataLo.congr (fun z _ h => hKeep z (by change z≠fencePos b lo; exact Nat.ne_of_lt h)),
      hL,hFence,hR',hHigh,Nat.mul_pos (by decide) hk⟩
  exact ⟨u,lo,as++0::bs,hLo,hBank,hTags,hVal,hFull,hCap ▸ hFullB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
