import P13.LogspaceRuntime.LayeredReachability
import Mathlib.Tactic.NormNum

/-! A standard bounded binary work-tape model: finite nondeterministic
control, a read-only input with two end markers, and one bounded
read/write tape. The machine program is independent of the input length.
Both halting states are absorbing. -/
namespace P11.Complexity.WorkTape

open Relation P11.FixedTyping.LabelledGraph

inductive Direction where
  | stay
  | left
  | right
  deriving DecidableEq

inductive InputSymbol where
  | leftEnd
  | bit (b : Bool)
  | rightEnd
  deriving DecidableEq

inductive Instruction (q : ℕ) where
  | accept
  | reject
  | next (control : Fin q) (write : Bool) (inputMove workMove : Direction)

structure Program (q choices : ℕ) where
  initial : Fin q
  action : Fin q → InputSymbol → Bool → Fin choices → Instruction q

def readInput {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) : InputSymbol :=
  if hz : i.val=0 then .leftEnd
  else if h : i.val≤n then .bit (input ⟨i.val-1,by omega⟩)
  else .rightEnd

def move {n : ℕ} (dir : Direction) (i : Fin n) : Option (Fin n) :=
  match dir with
  | .stay => some i
  | .left => if i.val=0 then none else some ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  | .right => if h : i.val+1<n then some ⟨i.val+1,h⟩ else none

def write {k : ℕ} (t : Fin k → Bool) (i : Fin k) (b : Bool) : Fin k → Bool :=
  fun j => if j=i then b else t j

@[simp] theorem write_same {k : ℕ} (t : Fin k → Bool) (i : Fin k) (b : Bool) :
    write t i b i = b := by simp [write]

theorem write_other {k : ℕ} (t : Fin k → Bool) (i j : Fin k) (b : Bool)
    (hne : j≠i) : write t i b j = t j := by simp [write,hne]

/-- Ordinary states carry the control, both head positions, and the
binary work tape. None accepts, some none rejects. -/
abbrev State (q n k : ℕ) :=
  Option (Option (Fin q × Fin (n+2) × Fin (k+1) × (Fin (k+1) → Bool)))

def start {q c n k : ℕ} (M : Program q c) : State q n k :=
  some (some (M.initial,0,0,fun _ => false))

def accept {q n k : ℕ} : State q n k := none
def reject {q n k : ℕ} : State q n k := some none

def step {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    State q n k → Fin c → State q n k
  | none, _ => accept
  | some none, _ => reject
  | some (some (control,i,j,tape)), a =>
    match M.action control (readInput input i) (tape j) a with
    | .accept => accept
    | .reject => reject
    | .next control' data di dj =>
      match move di i, move dj j with
      | some i', some j' => some (some (control',i',j',write tape j data))
      | _, _ => reject

def Accepts {q c n : ℕ} (M : Program q c) (input : Fin n → Bool) (k : ℕ) : Prop :=
  Reach (step (k:=k) M input) (start M) accept

private def pairCodec {a b : ℕ} {X Y : Type*}
    (x : Fin a ≃ X) (y : Fin b ≃ Y) : Fin (a*b) ≃ X × Y :=
  finProdFinEquiv.symm.trans (x.prodCongr y)

private def plusCodec {a : ℕ} {X : Type*} (x : Fin a ≃ X) : Fin (a+1) ≃ Option X :=
  (finSuccEquiv a).trans x.optionCongr

private def consCodec (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k+1) → Bool) where
  toFun p := Fin.cases p.2 p.1
  invFun p := (fun i => p i.succ,p 0)
  left_inv := by rintro ⟨p,b⟩; rfl
  right_inv := by
    intro f
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

/-- The binary word is encoded by k bits. This uses repeated radix-two
decomposition, not classical enumeration of functions. -/
def tapeCodec : (k : ℕ) → Fin (2^k) ≃ (Fin k → Bool)
  | 0 => {
      toFun := fun _ i => i.elim0
      invFun := fun _ => 0
      left_inv := by
        intro i
        apply Fin.ext
        have hi : i.val < 1 := i.isLt
        change 0 = i.val
        omega
      right_inv := by intro f; funext i; exact i.elim0 }
  | k+1 => (pairCodec (tapeCodec k) finTwoEquiv).trans (consCodec k)

def size (q n k : ℕ) : ℕ := q*((n+2)*((k+1)*2^(k+1)))+1+1

/-- A uniform computable finite-configuration encoding. -/
def codec (q n k : ℕ) : Fin (size q n k) ≃ State q n k :=
  plusCodec (plusCodec (pairCodec (.refl _) (pairCodec (.refl _)
    (pairCodec (.refl _) (tapeCodec (k+1))))))

def first (q c n k : ℕ) (M : Program q c) : Fin (size q n k) :=
  (codec q n k).symm (start M)

def last (q n k : ℕ) : Fin (size q n k) :=
  (codec q n k).symm accept

def ordinalStep {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Fin (size q n k) → Fin c → Fin (size q n k) :=
  fun i a => (codec q n k).symm (step M input (codec q n k i) a)

theorem ordinal_accepts {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Reach (ordinalStep (k:=k) M input) (first q c n k M) (last q n k) ↔
      Accepts M input k := by
  have h (p : Fin (size q n k)) (a : Fin c) :
      codec q n k (ordinalStep M input p a) = step M input (codec q n k p) (Equiv.refl _ a) :=
    (codec q n k).apply_symm_apply _
  have hh := reach_rename (codec q n k) (Equiv.refl _) h (first q c n k M) (last q n k)
  simpa only [first,last,Equiv.apply_symm_apply,Accepts] using hh

theorem ordinal_size (q n k : ℕ) :
    size q n k = Fintype.card (State q n k) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (codec q n k)

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

/-- If k+1 is at most c*b+a and n+2 fits in b bits, then the
number of machine configurations is polynomial in the input length
(for fixed q, c, a). The exponent here is an explicit bit budget. -/
theorem size_bit_bound (q n k b c a h : ℕ) (hq : q≤2^h) (hn : n+2≤2^b)
    (hk : k+1 ≤ c*b+a) :
    size q n k ≤ 2^(h+b+2*(c*b+a)+2) := by
  have hz : 2^(h+b+2*(c*b+a)) ≥ (1:ℕ) := Nat.one_le_pow _ _ (by decide)
  have hwork : k+1 ≤ 2^(c*b+a) := (nat_le_two_pow _).trans (Nat.pow_le_pow_right (by decide) hk)
  have hkpow : (2:ℕ)^(k+1) ≤ 2^(c*b+a) := Nat.pow_le_pow_right (by decide) hk
  have hmul : q*((n+2)*((k+1)*2^(k+1))) ≤ 2^(h+b+2*(c*b+a)) := by
    calc
      _ ≤ 2^h*(2^b*(2^(c*b+a)*2^(c*b+a))) :=
        Nat.mul_le_mul hq (Nat.mul_le_mul hn (Nat.mul_le_mul hwork hkpow))
      _ = _ := by
        rw [← pow_add,← pow_add,← pow_add]
        congr 1
        omega
  unfold size
  rw [pow_add (2:ℕ) (h+b+2*(c*b+a)) 2]
  change _ ≤ 2^(h+b+2*(c*b+a))*4
  omega

/-- Compose the work-tape graph with the checked clock reduction.
The output graph is already topologically numbered. -/
theorem machine_iff_ordered_dag {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    let w := size q n k
    let B := w-1
    let d := ordinalStep (k:=k) M input
    (∀ i j : Fin ((B+1)*w), Layered.edgeBit d B i j=true → i.val<j.val) ∧
      (ReflTransGen (fun i j : Fin ((B+1)*w) => Layered.edgeBit d B i j=true)
        (finProdFinEquiv (0,first q c n k M)) (finProdFinEquiv (Fin.last B,last q n k)) ↔
      Accepts M input k) := by
  dsimp only
  exact ⟨fun _ _ h => Layered.edgeBit_ordered _ _ h,
    (Layered.encoded_iff _ _ _).trans (ordinal_accepts M input)⟩

end P11.Complexity.WorkTape
