import P11.TwoTrackConfigurationComplement

/-! Fixed-width power-of-two configuration addresses for the
physical virtual-input evaluator. Canonical valid encodings form
a closed copy of the packed source graph. Other bit patterns are
isolated with only self-loops. -/
namespace P11.Complexity.WorkTape.PowerWord

open P11.FixedTyping.LabelledGraph

abbrev Fields (h ell r k : ℕ) :=
  Fin 4 × Fin (2^h) × Fin (2^ell) × Fin (2^r) × Fin (2^(k+1))

def encode {q n k h ell r : ℕ} (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) :
    Packed q n k → Fields h ell r k
  | none => (0,0,0,0,0)
  | some none => (1,0,0,0,0)
  | some (some (c,i,j,t)) => (2,c.castLE hq,i.castLE hn,j.castLE hk,t)

def decode? {q n k h ell r : ℕ} : Fields h ell r k → Option (Packed q n k)
  | (tag,c,i,j,t) =>
    if tag=2 then
      if hc : c.val<q then
        if hi : i.val<n+2 then
          if hj : j.val<k+1 then some (some (some (⟨c.val,hc⟩,⟨i.val,hi⟩,⟨j.val,hj⟩,t))) else none
        else none
      else none
    else if c=0 ∧ i=0 ∧ j=0 ∧ t=0 then
      if tag=0 then some none else if tag=1 then some (some none) else none
    else none

@[simp] theorem decode_encode {q n k h ell r : ℕ} (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r)
    (p : Packed q n k) : decode? (encode hq hn hk p)=some p := by
  rcases p with (_ | (_ | ⟨c,i,j,t⟩))
  · simp [encode,decode?]
  · simp [encode,decode?]
  · simp [encode,decode?,c.isLt,i.isLt,j.isLt]

theorem encode_injective {q n k h ell r : ℕ} (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) :
    Function.Injective (encode hq hn hk) := by
  intro p p' hp
  have hh := congrArg (decode? (q:=q) (n:=n) (k:=k)) hp
  simpa only [decode_encode,Option.some.injEq] using hh

def paddedStep {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r)
    (v : Fields h ell r k) (a : Fin c) : Fields h ell r k :=
  match decode? v with
  | none => v
  | some p => encode hq hn hk (packedStep M input p a)

@[simp] theorem step_encode {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) (p : Packed q n k) (a : Fin c) :
    paddedStep M input hq hn hk (encode hq hn hk p) a=encode hq hn hk (packedStep M input p a) := by
  simp [paddedStep]

theorem read_encode {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) (p : Packed q n k) (w : List (Fin c)) :
    read (paddedStep M input hq hn hk) (encode hq hn hk p) w=
      encode hq hn hk (read (packedStep M input) p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem reach_encode {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) (p z : Packed q n k) :
    Reach (paddedStep M input hq hn hk) (encode hq hn hk p) (encode hq hn hk z) ↔
      Reach (packedStep M input) p z := by
  constructor
  · rintro ⟨w,hw⟩
    rw [read_encode] at hw
    exact ⟨w,encode_injective hq hn hk hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,by rw [read_encode,hw]⟩

theorem invalid_isolated {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r)
    (p : Fields h ell r k) (hp : decode? (q:=q) (n:=n) p=none) (w : List (Fin c)) :
    read (paddedStep M input hq hn hk) p w=p := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [read_cons,paddedStep, hp]; exact ih

abbrev codeCount (h ell r k : ℕ) := 4*(2^h*(2^ell*(2^r*2^(k+1))))

def flat (h ell r k : ℕ) : Fields h ell r k ≃ Fin (codeCount h ell r k) :=
  let E := (Equiv.refl (Fin (2^r))).prodCongr (Equiv.refl (Fin (2^(k+1))))
  let E' := E.trans finProdFinEquiv
  let f := ((Equiv.refl (Fin (2^ell))).prodCongr E').trans finProdFinEquiv
  let g := ((Equiv.refl (Fin (2^h))).prodCongr f).trans finProdFinEquiv
  ((Equiv.refl (Fin 4)).prodCongr g).trans finProdFinEquiv

theorem code_count_power (h ell r k : ℕ) : codeCount h ell r k=2^(2+h+ell+r+(k+1)) := by
  unfold codeCount
  rw [show (4:ℕ)=2^2 from rfl]
  simp only [pow_add]
  ring

theorem flat_value {h ell r k : ℕ} (x : Fields h ell r k) :
    (flat h ell r k x).val =
      x.1.val*(2^h*(2^ell*(2^r*2^(k+1))))+
      (x.2.1.val*(2^ell*(2^r*2^(k+1)))+
        (x.2.2.1.val*(2^r*2^(k+1))+
          (x.2.2.2.1.val*(2^(k+1))+x.2.2.2.2.val))) := by
  rcases x with ⟨a,b,c,d,e⟩
  simp [flat,finProdFinEquiv]
  ring

def ordinalStep {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) (x : Fin (codeCount h ell r k)) (a : Fin c) :
    Fin (codeCount h ell r k) :=
  flat h ell r k (paddedStep M input hq hn hk ((flat h ell r k).symm x) a)

theorem padded_ordinal_reach {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) (p z : Packed q n k) :
    Reach (ordinalStep M input hq hn hk)
      (flat h ell r k (encode hq hn hk p)) (flat h ell r k (encode hq hn hk z)) ↔
      Reach (packedStep M input) p z := by
  have hh := reach_rename (flat h ell r k) (Equiv.refl (Fin c))
    (d:=paddedStep M input hq hn hk) (e:=ordinalStep M input hq hn hk)
    (fun p a => by simp [ordinalStep]) (encode hq hn hk p) (encode hq hn hk z)
  exact hh.symm.trans (reach_encode M input hq hn hk p z)

/-- Arithmetic bit slice used by the physical emitter; each
output bit is exactly one input bit at a translated address. -/
def slice (x start width : ℕ) : ℕ := (x >>> start) % 2^width

theorem slice_bit (x start width i : ℕ) (hi : i<width) :
    (slice x start width).testBit i=x.testBit (start+i) := by
  simp [slice,Nat.testBit_mod_two_pow,hi]

def matrixCoords (w : ℕ) :
    Fin (2^w*2^w) ≃ Fin (2^w) × Fin (2^w) := finProdFinEquiv.symm

/-- A matrix address with power-of-two dimension needs no
variable-radix division: split it into its high and low halves. -/
theorem matrix_slices (w : ℕ) (p : Fin (2^w*2^w)) :
    (matrixCoords w p).1.val=slice p.val w w ∧
    (matrixCoords w p).2.val=slice p.val 0 w := by
  constructor
  · change p.val / 2^w = (p.val >>> w) % 2^w
    rw [Nat.shiftRight_eq_div_pow]
    have h : p.val / 2^w < 2^w := (matrixCoords w p).1.isLt
    exact (Nat.mod_eq_of_lt h).symm
  · simp [matrixCoords,finProdFinEquiv,slice,Fin.modNat]

def startOrdinal {q c n k h ell r : ℕ} (M : Program q c)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) : Fin (codeCount h ell r k) :=
  flat h ell r k (encode hq hn hk (packedCodec q n k (first q c n k M)))

def acceptOrdinal {q n k h ell r : ℕ}
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) : Fin (codeCount h ell r k) :=
  flat h ell r k (encode hq hn hk (packedCodec q n k (last q n k)))

theorem padded_accepts {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) :
    Reach (ordinalStep M input hq hn hk) (startOrdinal M hq hn hk) (acceptOrdinal hq hn hk) ↔
      Accepts M input k := by
  have h (p : Fin (size q n k)) (a : Fin c) :
      packedCodec q n k (WorkTape.ordinalStep M input p a)=packedStep M input (packedCodec q n k p) a := by
    rw [←packedOrdinalStep_eq M input p a]
    simp [packedOrdinalStep]
  have hh := reach_rename (packedCodec q n k) (Equiv.refl (Fin c)) h (first q c n k M) (last q n k)
  exact (padded_ordinal_reach M input hq hn hk _ _).trans (hh.symm.trans (ordinal_accepts M input))

def edgeBit {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) (p z : Fin (codeCount h ell r k)) : Bool :=
  Stream.Config.seek (fun a => decide (ordinalStep M input hq hn hk p a=z)) c

theorem edge_bit_spec {q c n k h ell r : ℕ} (M : Program q c) (input : Fin n → Bool)
    (hq : q≤2^h) (hn : n+2≤2^ell) (hk : k+1≤2^r) (p z : Fin (codeCount h ell r k)) :
    edgeBit M input hq hn hk p z=true ↔ HasArc (ordinalStep M input hq hn hk) p z := by
  rw [edgeBit,Stream.Config.seek_spec,HasArc]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,a.isLt,h⟩⟩

def half (p start w : ℕ) : Fin (2^w) :=
  ⟨slice p start w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Arithmetic evaluator for one literal encoded bit. The eventual
physical implementation needs only comparisons/subtraction for
the unary headers, and two nonoverlapping bit slices for an edge. -/
def encodedBit (w : ℕ) (A : Fin (2^w) → Fin (2^w) → Bool)
    (s z : Fin (2^w)) (p : ℕ) : Bool :=
  if p<2^w then true
  else if p=2^w then false
  else if p<2^w+1+s.val then true
  else if p=2^w+1+s.val then false
  else if p<2^w+2+s.val+z.val then true
  else if p=2^w+2+s.val+z.val then false
  else
    let offset := p-TwoTrack.Wide.graphPrefix s z
    A (half offset w w) (half offset 0 w)

theorem encoded_bit_eq (w : ℕ) (A : Fin (2^w) → Fin (2^w) → Bool)
    (s z : Fin (2^w)) (p : Fin (TwoTrack.Wide.graphSize s z)) :
    encodedBit w A s z p.val=TwoTrack.Wide.graphInput A s z p := by
  unfold encodedBit TwoTrack.Wide.graphInput
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  dsimp only
  let t : Fin (2^w*2^w) := ⟨p.val-TwoTrack.Wide.graphPrefix s z,by
    have hh := p.isLt
    unfold TwoTrack.Wide.graphSize at hh
    have hp : 0<2^w*2^w := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    omega⟩
  have hh := matrix_slices w t
  have hs : half t.val w w=(matrixCoords w t).1 := Fin.ext hh.1.symm
  have hz : half t.val 0 w=(matrixCoords w t).2 := Fin.ext hh.2.symm
  change A (half t.val w w) (half t.val 0 w)=TwoTrack.Wide.flatMatrix A t
  rw [hs,hz]
  rfl

def virtualRead (w : ℕ) (A : Fin (2^w) → Fin (2^w) → Bool) (s z : Fin (2^w))
    (pos : ℕ) : Option InputSymbol :=
  if pos=0 then some .leftEnd
  else if pos≤TwoTrack.Wide.graphSize s z then some (.bit (encodedBit w A s z (pos-1)))
  else if pos=TwoTrack.Wide.graphSize s z+1 then some .rightEnd else none

theorem virtual_read_eq (w : ℕ) (A : Fin (2^w) → Fin (2^w) → Bool)
    (s z : Fin (2^w)) (pos : Fin (TwoTrack.Wide.graphSize s z+2)) :
    virtualRead w A s z pos.val=some (readInput (TwoTrack.Wide.graphInput A s z) pos) := by
  unfold virtualRead readInput
  by_cases h : pos.val=0
  · simp [h]
  · by_cases h' : pos.val≤TwoTrack.Wide.graphSize s z
    · let j : Fin (TwoTrack.Wide.graphSize s z) := ⟨pos.val-1,by omega⟩
      have h₁ := encoded_bit_eq w A s z j
      simp [h,h',h₁,j]
    · have h'': pos.val=TwoTrack.Wide.graphSize s z+1 := by have := pos.isLt; omega
      simp [h,h',h'']

end P11.Complexity.WorkTape.PowerWord
