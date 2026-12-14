import P13.LogspaceRuntime.CountingUniformController
import P13.LogspaceRuntime.IndexedMachineRank

/-! A decreasing rank bounds all execution branches, including failed
guesses. The units here are local indexed-controller decisions; a
read-only graph access can require more than one physical tape move. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

open P11.Complexity.IndexedMachine

variable {Q A : Type*} [DecidableEq Q]

def walkRank (s : WalkReg Q) : ℕ := s.2.2

theorem walk_ranked (d : Q → A → Q) : Ranked (walkCode d) walkRank := by
  rintro ⟨z,p,k⟩ (b | a) t h
  · by_cases he : p=z <;> simp [walkCode,he] at h
  · cases k with
    | zero => simp [walkCode] at h
    | succ k =>
      simp [walkCode] at h
      subst t
      exact Nat.lt_succ_self k

def scanRank (depth : ℕ) : Frame ScanReg (WalkReg Q) → ℕ :=
  frameRank (fun s => s.1*(depth+2)) (fun s => (s.1-1)*(depth+2)) walkRank

theorem scan_ranked (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (depth : ℕ)
    (test : Q → Bool) : Ranked (scanCode d vertex s depth test) (scanRank depth) := by
  apply driver_ranked (hc:=walk_ranked d)
  · rintro ⟨k,c,b⟩ a
    cases k with
    | zero => simp [scanEntry]
    | succ k =>
      have hi : k*(depth+2)+depth+1<(k+1)*(depth+2) := by rw [Nat.succ_mul]; omega
      rcases a with (a | a)
      · cases a
        · simp [scanEntry,Nat.succ_mul]
        · simpa only [scanEntry,Nat.succ_sub_one,walkRank] using hi
      · simpa only [scanEntry,Nat.succ_sub_one,walkRank] using hi
  · rintro ⟨k,c,b⟩ x t h
    cases k with
    | zero => simp [scanResume] at h
    | succ k =>
      simp [scanResume] at h
      subst t
      simp

def scanBudget (n depth : ℕ) := n*(depth+2)
def roundStride (n depth : ℕ) := scanBudget n depth+2

def roundRank (n depth : ℕ) : RoundFrame Q → ℕ :=
  frameRank (fun s => s.1*roundStride n depth) (fun s => (s.1-1)*roundStride n depth)
    (fun x => scanRank depth x.2)

theorem round_ranked (d : Q → A → Q) (vertex : ℕ → Q) (s : Q)
    (n depth old : ℕ) (edge : Q → Q → Bool) :
    Ranked (roundCode d vertex s n depth old edge) (roundRank n depth) := by
  apply driver_ranked (hc:=param_ranked (fun z => scan_ranked d vertex s depth (fun p => edge p z)))
  · rintro ⟨k,c⟩ a
    cases k with
    | zero => simp [roundEntry]
    | succ k =>
      have hi : k*roundStride n depth+scanBudget n depth+1<(k+1)*roundStride n depth := by
        rw [Nat.succ_mul,roundStride]
        omega
      simpa only [roundEntry,Nat.succ_sub_one] using hi
  · rintro ⟨k,c⟩ ⟨v,b⟩ t h
    cases k with
    | zero => simp [roundResume] at h
    | succ k =>
      by_cases he : v=old
      · simp [roundResume,he] at h
        subst t
        simp
      · simp [roundResume,he] at h

def roundBudget (n depth : ℕ) := n*roundStride n depth
def layerStride (n depth : ℕ) := roundBudget n depth+2

theorem round_budget_mono (n : ℕ) : Monotone (roundBudget n) := by
  intro x y h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) _)

def layerRank (n : ℕ) : LayerFrame Q → ℕ :=
  frameRank (fun s => s.1*layerStride n (s.1+s.2.1))
    (fun s => (s.1-1)*layerStride n (s.1+s.2.1))
    (fun x => roundRank n x.1.1 x.2)

theorem layer_ranked (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (n : ℕ)
    (edge : Q → Q → Bool) :
    Ranked (layerCode d vertex s n edge) (layerRank n) := by
  apply driver_ranked (hc:=param_ranked (fun p : ℕ × ℕ => round_ranked d vertex s n p.1 p.2 edge))
  · rintro ⟨r,k,c⟩ a
    cases r with
    | zero => simp [layerEntry]
    | succ r =>
      have hi : r*layerStride n (r+1+k)+roundBudget n k+1<
          (r+1)*layerStride n (r+1+k) := by
        rw [Nat.succ_mul,layerStride]
        have := round_budget_mono n (show k≤r+1+k by omega)
        omega
      simpa only [layerEntry,Nat.succ_sub_one] using hi
  · rintro ⟨r,k,c⟩ v t h
    cases r with
    | zero => simp [layerResume] at h
    | succ r =>
      simp [layerResume] at h
      subst t
      change r*layerStride n (r+(k+1))≤(r+1-1)*layerStride n (r+1+k)
      rw [←Nat.add_assoc,Nat.add_right_comm r k 1,Nat.add_sub_cancel]

def controllerRank (n depth : ℕ) : Control Q → ℕ :=
  thenRank (layerRank n) (fun p => scanRank depth p.2) (scanBudget n depth)

theorem nonreach_ranked (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (n depth : ℕ)
    (edge : Q → Q → Bool) : Ranked (nonreachCode d vertex s z n depth edge) (controllerRank n depth) :=
  then_ranked (layer_ranked d vertex s n edge)
    (param_ranked (fun _ => filter_ranked (scan_ranked d vertex s depth (fun x => decide (x=z)))))
    (fun _ => le_rfl)

theorem layout_ranked (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (n depth : ℕ)
    (edge : Q → Q → Bool) (hd : depth≤n) :
    Ranked (layoutCode d vertex s z depth n edge hd) (controllerRank n depth ∘ unpackControl) := by
  intro f a t h
  unfold layoutCode at h
  split at h
  · rename_i hf
    let f' : {f : Control Q // nonreachInv n f} := ⟨unpackControl f,hf⟩
    change (boundedCode d vertex s z depth n edge hd f' a).map
      (Sum.map (packControl n) id)=some (.inl t) at h
    have he := restrict_forget (nonreach_safe d vertex s z depth n edge hd) f' a
    change (boundedCode d vertex s z depth n edge hd f' a).map
      (Sum.map Subtype.val id) = nonreachCode d vertex s z n depth edge (unpackControl f) a at he
    cases hh : boundedCode d vertex s z depth n edge hd f' a with
    | none => simp [hh] at h
    | some r =>
      cases r with
      | inr r => simp [hh] at h
      | inl u =>
        simp [hh] at h
        subst t
        simp only [hh,Option.map_some,Sum.map_inl] at he
        simpa only [Function.comp_apply,control_roundtrip] using
          (nonreach_ranked d vertex s z n depth edge _ _ _ he.symm)
  · contradiction

def initialRank (n depth : ℕ) := depth*layerStride n depth+scanBudget n depth+1

theorem layout_branch_length {n : ℕ} (d : Fin n → A → Fin n) (s z : Fin n) (depth : ℕ)
    (edge : Fin n → Fin n → Bool) (hd : depth≤n) {k : ℕ} {f : Layout n (Fin n)}
    (h : Live (layoutCode d (ordinalVertex s) s z depth n edge hd)
      (packControl n (start n depth (Nat.zero_lt_of_lt s.isLt) hd)) k f) :
    k ≤ initialRank n depth := by
  have hk := h.length_le (layout_ranked d (ordinalVertex s) s z n depth edge hd)
  simp only [Function.comp_apply,control_roundtrip] at hk
  exact (Nat.le_add_left _ _).trans (by simpa [controllerRank,thenRank,start,layerRank,frameRank,
    initialRank] using hk)

theorem initialRank_polynomial (n depth : ℕ) (h : depth≤n) :
    initialRank n depth+1≤n^4+2*n^3+3*n^2+4*n+2 := by
  calc
    _ ≤ n*(n*(n*(n+2)+2)+2)+n*(n+2)+2 := by
      unfold initialRank layerStride roundBudget roundStride scanBudget
      have he := Nat.mul_le_mul h (Nat.add_le_add_right (round_budget_mono n h) 2)
      change depth*(n*(n*(depth+2)+2)+2)≤n*(n*(n*(n+2)+2)+2) at he
      have hscan := Nat.mul_le_mul_left n (Nat.add_le_add_right h 2)
      omega
    _ = _ := by ring


/-- A complete accepting trace needs at most the proved polynomial
budget. The trace is a semantic witness, not stored on the controller. -/
theorem ordinal_nonreach_iff_short_replay {n : ℕ} (d : Fin n → A → Fin n) (s z : Fin n)
    (edge : Fin n → Fin n → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y) :
    let depth := n-1
    let hd := Nat.sub_le n 1
    let code := layoutCode d (ordinalVertex s) s z depth n edge hd
    let p := packControl n (start n depth (Nat.zero_lt_of_lt s.isLt) hd)
    (¬ Reach d s z) ↔ ∃ as, as.length ≤ initialRank n depth+1 ∧ replay code as p=some () := by
  dsimp only
  constructor
  · intro hr
    have h := (layout_ordinal_run_iff d s z edge he).mpr hr
    obtain ⟨as,ha,hb⟩ := bounded_replay
      (layout_ranked d (ordinalVertex s) s z n (n-1) edge (Nat.sub_le n 1)) h
    refine ⟨as,?_,hb⟩
    simpa [Function.comp_apply,control_roundtrip,controllerRank,thenRank,start,layerRank,frameRank,
      initialRank] using ha
  · rintro ⟨as,_,h⟩
    exact (layout_ordinal_run_iff d s z edge he).mp ((run_iff_replay _ _ _).mpr ⟨as,h⟩)

end P11.FixedTyping.LabelledGraph.Stream.Machine
