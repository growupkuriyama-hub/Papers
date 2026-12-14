import P13.PhysicalCounting.DiagnosticMarkInvariant

/-! Install the original-row fence after fixed prefix padding. Its
position is approached by a compile-time fixed retreat from the
right delimiter, so the code never needs to know the original
row count. Rewind on the true delimiter after the single write. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

def fixedRetreat (k : ℕ) : Source (k+1) 1 where
  initial := 0
  action p _ v _ :=
    if h : p.val<k then .next ⟨p.val+1,by omega⟩ v .stay .left
    else .next p v .stay .stay

theorem fixed_retreat_first {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b r : ℕ)
    (t : ℕ→Symbol) (p : Fin (C+1)) (hr : p.val+r=C) :
    FirstExit (fixedRetreat C) x advanceExit (bankAt p i (b+r) t) (List.replicate r 0)
      (bankAt (Fin.last C) i b t) ∧
    BoundedTrace (fixedRetreat C) x (b+r) (bankAt p i (b+r) t) (List.replicate r 0) := by
  induction r generalizing p with
  | zero =>
    have he : p=Fin.last C := Fin.ext (by simpa using hr)
    subst p
    simp only [Nat.add_zero,List.replicate_zero]
    exact ⟨.done (by simp [atExit,bankAt,advanceExit]),.nil le_rfl⟩
  | succ r ih =>
    have hlt : p.val<C := by omega
    let p' : Fin (C+1) := ⟨p.val+1,by omega⟩
    have hStep : TwoTrack.step (fixedRetreat C) x (bankAt p i (b+(r+1)) t) 0=
        bankAt p' i (b+r) t := by
      rw [show b+(r+1)=b+r+1 by omega]
      simp [TwoTrack.step,fixedRetreat,bankAt,hlt,p',move,moveNat,Counter.put_same]
    obtain ⟨hE,hB⟩ := ih p' (by dsimp [p']; omega)
    rw [List.replicate_succ]
    refine ⟨.more (by simp [atExit,bankAt,advanceExit,Nat.ne_of_lt hlt]) ?_,.cons le_rfl ?_⟩ <;> rw [hStep]
    · exact hE
    · exact hB.mono (by omega)

def writeCurrent (v : Symbol) : Source 2 1 :=
  ⟨0,fun p _ old _ => if p=0 then .next 1 v .stay .stay else .next 1 old .stay .stay⟩

def writtenExit (p : Fin 2) : Bool := p=1

theorem write_current_first {n : ℕ} (v : Symbol) (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) :
    FirstExit (writeCurrent v) x writtenExit (bankAt 0 i j t) [0] (bankAt 1 i j (put t j v)) ∧
    BoundedTrace (writeCurrent v) x j (bankAt 0 i j t) [0] := by
  have hs : TwoTrack.step (writeCurrent v) x (bankAt 0 i j t) 0=bankAt 1 i j (put t j v) := by
    simp [TwoTrack.step,writeCurrent,bankAt,move,moveNat]
  refine ⟨.more rfl ?_,.cons le_rfl ?_⟩ <;> rw [hs]
  · exact .done rfl
  · exact .nil le_rfl

def plantReach (D : ℕ) := link (markerSweep true) (fixedRetreat D) sweepExit (fun _ => 0)
def plantWrite (D : ℕ) := link (plantReach D) (writeCurrent blank)
  (secondExit advanceExit) (fun _ => 0)
def plantFence (D : ℕ) := link (plantWrite D) (markerSweep false)
  (secondExit writtenExit) (fun _ => 0)

theorem plant_fence_first {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b cells D : ℕ)
    (t : ℕ→Symbol) (hD : 0<D) (hl : t b=marker) (hr : t (b+1+cells+D)=marker)
    (hm : ∀ z,b<z→z<b+1+cells+D→t z≠marker) :
    let f := b+1+cells
    let top := f+D
    let u := put t f blank
    ∃ as : List (Fin 1), as.length=cells+D+D+cells+8 ∧
      FirstExit (plantFence D) x (secondExit sweepExit) (bankAt (plantFence D).initial i b t) as
        (mapConfig rightPC (sweepAt 2 i b u)) ∧
      BoundedTrace (plantFence D) x top (bankAt (plantFence D).initial i b t) as ∧
      u f=blank ∧ u b=marker ∧ u top=marker ∧
      (∀ z,z≠f→u z=t z) := by
  let f := b+1+cells
  let top := f+D
  let u := put t f blank
  let M := plantReach D
  let N := plantWrite D
  have hTop : b+1+(cells+D)=top := by dsimp [top,f]; omega
  obtain ⟨hE,hB⟩ := sweep_bank_right x i b (cells+D) t (by rwa [hTop])
    (fun z h₁ h₂ => hm z h₁ (by omega))
  rw [hTop] at hE hB
  obtain ⟨hBack,hBackB⟩ := fixed_retreat_first x i f D t (0 : Fin (D+1)) (by simp)
  have hR : resumeConfig (fun (_ : Fin 3) => (0 : Fin (D+1)))
      (sweepAt 2 i top t)=bankAt 0 i top t := rfl
  have hSeek := linked_first_exit (markerSweep true) (fixedRetreat D) sweepExit advanceExit
    (fun _ => 0) x (0 : Fin 1) hE (hR.symm ▸ hBack)
  obtain ⟨hSeekB,_⟩ := hE.chain_bounded (markerSweep true) (fixedRetreat D) sweepExit
    (fun _ => 0) x (0 : Fin 1) hB (hR.symm ▸ hBackB)
  obtain ⟨hW,hWB⟩ := write_current_first blank x i f t
  have hWEntry : resumeConfig (fun (_ : Fin (3+(D+1))) => (0 : Fin 2))
      (mapConfig rightPC (bankAt (Fin.last D) i f t))=bankAt 0 i f t := rfl
  have hPut := linked_first_exit M (writeCurrent blank) (secondExit advanceExit) writtenExit
    (fun _ => 0) x (0 : Fin 1) hSeek (hWEntry.symm ▸ hW)
  obtain ⟨hPutB,_⟩ := hSeek.chain_bounded M (writeCurrent blank) (secondExit advanceExit)
    (fun _ => 0) x (0 : Fin 1) hSeekB (hWEntry.symm ▸ hWB.mono (Nat.le_add_right ..))
  have hKeep (z : ℕ) (hz : z≠f) : u z=t z := if_neg hz
  have hLeft : u b=marker := (hKeep b (by dsimp [f]; omega)).trans hl
  have hUpper : u top=marker := (hKeep top (by dsimp [top]; omega)).trans hr
  have hNo (z : ℕ) (hz : b<z) (hZ : z<f) : u z≠marker := by
    rw [hKeep z (by omega)]
    exact hm z hz (by dsimp [top] at *; omega)
  obtain ⟨hLeftE,hLeftB⟩ := sweep_bank_left x i b cells u hLeft hNo
  have hRestore : resumeConfig (fun (_ : Fin ((3+(D+1))+2)) => (0 : Fin 3))
      (mapConfig rightPC (bankAt 1 i f u))=sweepAt 0 i f u := rfl
  have hEnd := linked_first_exit N (markerSweep false) (secondExit writtenExit) sweepExit
    (fun _ => 0) x (0 : Fin 1) hPut (hRestore.symm ▸ hLeftE)
  obtain ⟨hSpace,_⟩ := hPut.chain_bounded N (markerSweep false) (secondExit writtenExit)
    (fun _ => 0) x (0 : Fin 1) hPutB (hRestore.symm ▸ hLeftB.mono (Nat.le_add_right ..))
  refine ⟨_,?_,hEnd,hSpace,by simp [u,put],hLeft,hUpper,hKeep⟩
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
