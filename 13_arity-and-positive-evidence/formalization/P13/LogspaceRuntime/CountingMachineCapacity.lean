import P13.LogspaceRuntime.IndexedMachineSafety
import P13.LogspaceRuntime.CountingWorkTapeMachine

/-! Finite capacities for the executable counting verifier. These bounds
apply to all live branches, not just successfully certified surveys. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

open P11.Complexity.IndexedMachine

variable {Q A : Type*} [DecidableEq Q]

def scanMain (n : ℕ) (s : ScanReg) : Prop := s.1+s.2.1≤n
def walkInv (n : ℕ) (w : WalkReg Q) : Prop := w.2.2≤n
def scanInv (n : ℕ) : Frame ScanReg (WalkReg Q) → Prop :=
  frameInv (scanMain n) (fun _ => walkInv n)

theorem walk_safe (d : Q → A → Q) (n : ℕ) :
    Safe (walkCode d) (walkInv n) (fun _ => True) := by
  rintro ⟨z,p,k⟩ (b | a) h
  · by_cases he : p=z <;> simp [walkCode,he]
  · cases k with
    | zero => simp [walkCode]
    | succ k =>
      change k+1≤n at h
      simp only [walkCode,walkInv]
      omega

theorem scan_safe (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (depth n : ℕ)
    (test : Q → Bool) (hd : depth≤n) :
    Safe (scanCode d vertex s depth test) (scanInv n) (fun r => r.1≤n) := by
  apply driver_safe (ret:=fun _ _ => True)
  · rintro ⟨k,c,b⟩ a h
    cases k with
    | zero => simpa [scanEntry,scanMain] using h
    | succ k =>
      change k+1+c≤n at h
      rcases a with (a | a)
      · cases a
        · simp [scanEntry,scanMain]; omega
        · simpa [scanEntry,walkInv] using hd
      · simpa [scanEntry,walkInv] using hd
  · intro _ _
    exact walk_safe d n
  · rintro ⟨k,c,b⟩ x t h _ ht
    cases k with
    | zero => simp [scanResume] at ht
    | succ k =>
      simp [scanResume] at ht
      subst t
      simp only [scanMain] at h ⊢
      omega

def roundMain (n : ℕ) (s : RoundReg) : Prop := s.1+s.2≤n
def roundInv (n : ℕ) : RoundFrame Q → Prop :=
  frameInv (roundMain n) (fun _ s => scanInv n s.2)

theorem round_safe (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (depth n old : ℕ)
    (edge : Q → Q → Bool) (hd : depth≤n) :
    Safe (roundCode d vertex s n depth old edge) (roundInv n) (fun r => r≤n) := by
  apply driver_safe (ret:=fun _ r => r.1≤n)
  · rintro ⟨k,c⟩ a h
    cases k with
    | zero => simpa [roundEntry,roundMain] using h
    | succ k => simp [roundEntry,scanInv,frameInv,scanMain]
  · intro _ _
    have hb := param_safe (hp:=fun _ : Q => True) (fun z _ =>
      scan_safe d vertex s depth n (fun p => edge p z) hd) (r:=fun r => r.1≤n)
      (fun _ _ _ h => h)
    simpa only [true_and] using hb
  · rintro ⟨k,c⟩ ⟨v,b⟩ t h _ ht
    cases k with
    | zero => simp [roundResume] at ht
    | succ k =>
      by_cases ho : v=old
      · simp [roundResume,ho] at ht
        subst t
        simp only [roundMain] at h ⊢
        split <;> omega
      · simp [roundResume,ho] at ht

def layerMain (n : ℕ) (s : LayerReg) : Prop := s.1+s.2.1≤n ∧ s.2.2≤n
def layerInv (n : ℕ) : LayerFrame Q → Prop :=
  frameInv (layerMain n) (fun _ s => (s.1.1≤n ∧ s.1.2≤n) ∧ roundInv n s.2)

theorem layer_safe (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (n : ℕ)
    (edge : Q → Q → Bool) :
    Safe (layerCode d vertex s n edge) (layerInv n) (fun r => r≤n) := by
  apply driver_safe (ret:=fun _ r => r≤n)
  · rintro ⟨r,k,c⟩ a h
    cases r with
    | zero => exact h.2
    | succ r =>
      have hk : k≤n := by
        have hk := h.1
        change r+1+k≤n at hk
        omega
      exact ⟨⟨hk,h.2⟩,by simp [roundInv,frameInv,roundMain]⟩
  · intro _ _
    exact param_safe (hp:=fun p : ℕ × ℕ => p.1≤n ∧ p.2≤n) (fun p h =>
      round_safe d vertex s p.1 n p.2 edge h.1) (fun _ _ _ h => h)
  · rintro ⟨r,k,c⟩ v t h hv ht
    cases r with
    | zero => simp [layerResume] at ht
    | succ r =>
      simp [layerResume] at ht
      subst t
      refine ⟨?_,hv⟩
      have hk := h.1
      change r+1+k≤n at hk
      change r+(k+1)≤n
      omega

def finalInv (n : ℕ) (s : ℕ × Frame ScanReg (WalkReg Q)) : Prop :=
  s.1≤n ∧ scanInv n s.2

theorem final_safe (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth n : ℕ)
    (hd : depth≤n) :
    Safe (finalCode d vertex s z depth) (finalInv n) (fun _ => True) :=
  param_safe (hp:=fun c : ℕ => c≤n) (fun _ _ =>
    filter_safe (scan_safe d vertex s depth n (fun x => decide (x=z)) hd) (fun _ _ _ _ => trivial))
    (r:=fun _ => True) (fun _ _ _ _ => trivial)

abbrev Control (Q : Type*) := LayerFrame Q ⊕ (ℕ × Frame ScanReg (WalkReg Q))

def nonreachInv (n : ℕ) : Control Q → Prop := seqInv (layerInv n) (finalInv n)

theorem nonreach_safe (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth n : ℕ)
    (edge : Q → Q → Bool) (hd : depth≤n) :
    Safe (nonreachCode d vertex s z n depth edge) (nonreachInv n) (fun _ => True) :=
  then_safe (layer_safe d vertex s n edge) (final_safe d vertex s z depth n hd)
    (fun _ h => ⟨h,by simp [scanInv,frameInv,scanMain]⟩)

def boundedCode (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth n : ℕ)
    (edge : Q → Q → Bool) (hd : depth≤n) :
    Code {f : Control Q // nonreachInv n f} (Choice A) Unit :=
  restrictCode _ (nonreach_safe d vertex s z depth n edge hd)

def start (n depth : ℕ) (hn : 0<n) (hd : depth≤n) : {f : Control Q // nonreachInv n f} :=
  ⟨.inl (.inl (depth,0,1)),⟨by simpa only [Nat.add_zero] using hd,hn⟩⟩

theorem bounded_ordinal_run_iff {n : ℕ} (d : Fin n → A → Fin n) (s z : Fin n)
    (edge : Fin n → Fin n → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y) :
    Run (boundedCode d (ordinalVertex s) s z (n-1) n edge (Nat.sub_le n 1))
      (start n (n-1) (Nat.zero_lt_of_lt s.isLt) (Nat.sub_le n 1)) () ↔ ¬ Reach d s z :=
  (restrict_run_iff _ _ _).trans (ordinal_run_iff_reach d s z edge he)

end P11.FixedTyping.LabelledGraph.Stream.Machine
