import P13.LogspaceRuntime.CountingMachineCapacity

/-! Explicit finite register layout and logarithmic storage bound for
the inductive-counting controller. The packed edge evaluator has its
own scratch bound; it is external to this controller layout. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

open P11.Complexity.IndexedMachine

abbrev Cell (n : ℕ) := Fin (n+1)

def cell (n k : ℕ) : Cell n := if h : k≤n then ⟨k,Nat.lt_succ_of_le h⟩ else 0

@[simp] theorem cell_val (n k : ℕ) (h : k≤n) : (cell n k).val=k := by simp [cell,h]

abbrev ScanLayout (n : ℕ) (Q : Type*) :=
  Frame (Cell n × Cell n × Bool) (Q × Q × Cell n)
abbrev RoundLayout (n : ℕ) (Q : Type*) :=
  Frame (Cell n × Cell n) (Q × ScanLayout n Q)
abbrev LayerLayout (n : ℕ) (Q : Type*) :=
  Frame (Cell n × Cell n × Cell n) ((Cell n × Cell n) × RoundLayout n Q)
abbrev Layout (n : ℕ) (Q : Type*) :=
  LayerLayout n Q ⊕ (Cell n × ScanLayout n Q)

def mapFrame {S I T J : Type*} (f : S → T) (g : I → J) : Frame S I → Frame T J :=
  Sum.map f (Prod.map f g)

theorem mapFrame_roundtrip {S I T J : Type*}
    {p : S → Prop} {q : I → Prop} {f : S → T} {g : I → J} {F : T → S} {G : J → I}
    (hf : ∀ s, p s → F (f s)=s) (hg : ∀ i, q i → G (g i)=i)
    (x : Frame S I) (hx : frameInv p (fun _ => q) x) :
    mapFrame F G (mapFrame f g x)=x := by
  cases x with
  | inl s => simp [mapFrame,hf s hx]
  | inr si =>
    obtain ⟨s,i⟩ := si
    exact congrArg Sum.inr (Prod.ext (hf s hx.1) (hg i hx.2))

variable {Q : Type*}

def packScan (n : ℕ) : Frame ScanReg (WalkReg Q) → ScanLayout n Q :=
  mapFrame (fun (a,b,c) => (cell n a,cell n b,c)) (fun (a,b,k) => (a,b,cell n k))

def unpackScan {n : ℕ} : ScanLayout n Q → Frame ScanReg (WalkReg Q) :=
  mapFrame (fun (a,b,c) => (a.val,b.val,c)) (fun (a,b,k) => (a,b,k.val))

theorem scan_roundtrip {n : ℕ} (s : Frame ScanReg (WalkReg Q)) (hs : scanInv n s) :
    unpackScan (packScan n s)=s := by
  apply mapFrame_roundtrip _ _ _ hs
  · rintro ⟨a,b,c⟩ h
    change a+b≤n at h
    simp only [cell_val n a (by omega),cell_val n b (by omega)]
  · rintro ⟨a,b,k⟩ h
    change k≤n at h
    simp only [cell_val n k h]

def packRound (n : ℕ) : RoundFrame Q → RoundLayout n Q :=
  mapFrame (Prod.map (cell n) (cell n)) (Prod.map id (packScan n))

def unpackRound {n : ℕ} : RoundLayout n Q → RoundFrame Q :=
  mapFrame (Prod.map Fin.val Fin.val) (Prod.map id unpackScan)

theorem round_roundtrip {n : ℕ} (s : RoundFrame Q) (hs : roundInv n s) :
    unpackRound (packRound n s)=s := by
  apply mapFrame_roundtrip _ _ _ hs
  · rintro ⟨a,b⟩ h
    change a+b≤n at h
    simp [cell_val n a (by omega),cell_val n b (by omega)]
  · rintro ⟨q,s⟩ h
    exact Prod.ext rfl (scan_roundtrip s h)

def packLayer (n : ℕ) : LayerFrame Q → LayerLayout n Q :=
  mapFrame (fun (a,b,c) => (cell n a,cell n b,cell n c))
    (Prod.map (Prod.map (cell n) (cell n)) (packRound n))

def unpackLayer {n : ℕ} : LayerLayout n Q → LayerFrame Q :=
  mapFrame (fun (a,b,c) => (a.val,b.val,c.val))
    (Prod.map (Prod.map Fin.val Fin.val) unpackRound)

theorem layer_roundtrip {n : ℕ} (s : LayerFrame Q) (hs : layerInv n s) :
    unpackLayer (packLayer n s)=s := by
  apply mapFrame_roundtrip _ _ _ hs
  · rintro ⟨a,b,c⟩ h
    obtain ⟨hab,hc⟩ : a+b≤n ∧ c≤n := h
    simp only [cell_val n a (by omega),cell_val n b (by omega),cell_val n c hc]
  · rintro ⟨⟨a,b⟩,s⟩ h
    obtain ⟨⟨ha,hb⟩,hs⟩ : (a≤n ∧ b≤n) ∧ roundInv n s := h
    exact Prod.ext (Prod.ext (cell_val _ _ ha) (cell_val _ _ hb)) (round_roundtrip s hs)

def packControl (n : ℕ) (s : {f : Control Q // nonreachInv n f}) : Layout n Q :=
  Sum.map (packLayer n) (Prod.map (cell n) (packScan n)) s.val

def unpackControl {n : ℕ} : Layout n Q → Control Q :=
  Sum.map unpackLayer (Prod.map Fin.val unpackScan)

theorem control_roundtrip {n : ℕ} (s : {f : Control Q // nonreachInv n f}) :
    unpackControl (packControl n s)=s.val := by
  obtain ⟨s,hs⟩ := s
  cases s with
  | inl s => exact congrArg Sum.inl (layer_roundtrip s hs)
  | inr cs =>
    obtain ⟨c,s⟩ := cs
    obtain ⟨hc,hs⟩ : c≤n ∧ scanInv n s := hs
    exact congrArg Sum.inr (Prod.ext (cell_val _ _ hc) (scan_roundtrip s hs))

theorem pack_injective (n : ℕ) : Function.Injective (packControl (Q:=Q) n) := by
  intro s t h
  apply Subtype.ext
  simpa only [control_roundtrip] using congrArg unpackControl h

instance (n : ℕ) [Fintype Q] : Finite {f : Control Q // nonreachInv n f} :=
  Finite.of_injective _ (pack_injective (Q:=Q) n)

private theorem scan_size (n : ℕ) :
    Fintype.card (ScanLayout n (Fin n)) ≤ 4*(n+1)^5 := by
  simp only [ScanLayout,Frame,Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  calc
    _ ≤ (n+1)*((n+1)*2)+(n+1)*((n+1)*2)*((n+1)*((n+1)*(n+1))) := by
      gcongr <;> omega
    _ = 2*(n+1)^2+2*(n+1)^5 := by ring
    _ ≤ 2*(n+1)^5+2*(n+1)^5 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))) _
    _ = _ := by ring

private theorem round_size' (n : ℕ) {X : Type*} [Fintype X]
    (hx : Fintype.card X ≤ 4*(n+1)^5) :
    Fintype.card (Frame (Cell n × Cell n) (Fin n × X)) ≤ 5*(n+1)^8 := by
  simp only [Frame,Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ (n+1)*(n+1)+(n+1)*(n+1)*((n+1)*(4*(n+1)^5)) := by
      gcongr; omega
    _ = (n+1)^2+4*(n+1)^8 := by ring
    _ ≤ (n+1)^8+4*(n+1)^8 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by decide)) _
    _ = _ := by ring

private theorem round_size (n : ℕ) :
    Fintype.card (RoundLayout n (Fin n)) ≤ 5*(n+1)^8 := round_size' n (scan_size n)

private theorem layer_size' (n : ℕ) {X : Type*} [Fintype X]
    (hx : Fintype.card X ≤ 5*(n+1)^8) :
    Fintype.card (Frame (Cell n × Cell n × Cell n) ((Cell n × Cell n) × X)) ≤ 6*(n+1)^13 := by
  simp only [Frame,Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ (n+1)*((n+1)*(n+1))+(n+1)*((n+1)*(n+1))*((n+1)*(n+1)*(5*(n+1)^8)) := by gcongr
    _ = (n+1)^3+5*(n+1)^13 := by ring
    _ ≤ (n+1)^13+5*(n+1)^13 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by decide)) _
    _ = _ := by ring

private theorem layer_size (n : ℕ) :
    Fintype.card (LayerLayout n (Fin n)) ≤ 6*(n+1)^13 := layer_size' n (round_size n)

private theorem layout_size' (n : ℕ) {X Y : Type*} [Fintype X] [Fintype Y]
    (hx : Fintype.card X ≤ 6*(n+1)^13) (hy : Fintype.card Y ≤ 4*(n+1)^5) :
    Fintype.card (X ⊕ (Cell n × Y)) ≤ 10*(n+1)^13 := by
  simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ 6*(n+1)^13+(n+1)*(4*(n+1)^5) := Nat.add_le_add hx (Nat.mul_le_mul_left _ hy)
    _ = 6*(n+1)^13+4*(n+1)^6 := by ring
    _ ≤ 6*(n+1)^13+4*(n+1)^13 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))) _
    _ = _ := by ring

theorem layout_size (n : ℕ) : Fintype.card (Layout n (Fin n)) ≤ 10*(n+1)^13 :=
  layout_size' n (layer_size n) (scan_size n)

theorem controller_bits (n b : ℕ) (h : n≤2^b) :
    Fintype.card (Layout n (Fin n)) ≤ 2^(13*b+17) := by
  have hb : 1≤(2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
  have hp : n+1≤(2:ℕ)^(b+1) := by rw [pow_succ]; omega
  calc
    _ ≤ 10*(n+1)^13 := layout_size n
    _ ≤ 16*(2^(b+1))^13 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hp _)
    _ = _ := by
      rw [show (16:ℕ)=2^4 from rfl,←pow_mul,←pow_add]
      congr 1
      omega

end P11.FixedTyping.LabelledGraph.Stream.Machine
