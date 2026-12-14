import P13.PhysicalInitialize.TwoTrackBankInit

/-! Iterate the verified row-stride pass. For a fixed number of
passes r, the resulting fixed finite controller initializes 2^r
columns at once; only column zero is nonzero. In particular the
number of available columns can be chosen independently of input. -/
namespace P11.Complexity.WorkTape.TwoTrack.RowStride

open P11.FixedTyping.LabelledGraph

def sizeN : ℕ → ℕ → ℕ
  | 0,q => q
  | r+1,q => size (sizeN r q)

def widenN {q c : ℕ} (m : Source q c) : (r : ℕ) → Source (sizeN r q) c
  | 0 => m
  | r+1 => widen (widenN m r)

def encodeN {q n : ℕ} (u : Config q n) : (r : ℕ) → Config (sizeN r q) n
  | 0 => u
  | r+1 => encode (encodeN u r)

def expandN {A : Type*} (as : List A) : ℕ → List A
  | 0 => as
  | r+1 => expand (expandN as r)

def spreadN (t : ℕ → Symbol) : ℕ → ℕ → Symbol
  | 0 => t
  | r+1 => spread (spreadN t r)

def maxIndex (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r+1 => 2*maxIndex k r+1

theorem maxIndex_cells (k r : ℕ) : maxIndex k r+1=2^r*(k+1) := by
  induction r with
  | zero => simp [maxIndex]
  | succ r ih =>
    rw [pow_succ,Nat.mul_right_comm (2^r) 2,←ih]
    simp only [maxIndex,Nat.mul_add]
    omega

theorem expandN_length {A : Type*} (as : List A) (r : ℕ) : (expandN as r).length=4^r*as.length := by
  induction r with
  | zero => simp [expandN]
  | succ r ih =>
    rw [expandN,Counter.expand_length,ih,pow_succ]
    ac_rfl

@[simp] theorem encodeN_initial {q c n : ℕ} (m : Source q c) (r : ℕ) :
    encodeN (initial (n:=n) m) r=initial (widenN m r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [encodeN,ih,encode_initial]; rfl

theorem read_expandN {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (u : Config q n) (as : List (Fin c)) (r : ℕ) :
    read (step (widenN m r) input) (encodeN u r) (expandN as r) =
      encodeN (read (step m input) u as) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [widenN,encodeN,expandN,read_expand,ih]; rfl

theorem bounded_expandN {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    {u : Config q n} {as : List (Fin c)} (h : BoundedTrace m input k u as) (r : ℕ) :
    BoundedTrace (widenN m r) input (maxIndex k r) (encodeN u r) (expandN as r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact bounded_expand ih

@[simp] theorem padding_idempotent (b : Symbol) : padding (padding b)=padding b := by
  rcases b with ⟨a,b⟩; cases a <;> cases b <;> rfl

/-- A row has one live column followed by 2^r-1 padding columns.
This counts columns, not input-dependent control states. -/
theorem observe (t : ℕ → Symbol) (r j c : ℕ) (hc : c<2^r) :
    spreadN t r (2^r*j+c)=if c=0 then t j else padding (t j) := by
  induction r generalizing c with
  | zero =>
    have he : c=0 := by simp at hc; omega
    simp [he,spreadN]
  | succ r ih =>
    have hdiv : c/2<2^r := by rw [pow_succ] at hc; omega
    have he : 2^(r+1)*j+c=2*(2^r*j+c/2)+c%2 := by
      rw [pow_succ,Nat.mul_right_comm (2^r) 2,Nat.mul_comm (2^r*j) 2]
      omega
    rw [spreadN,he]
    by_cases hpar : c%2=0
    · rw [hpar,Nat.add_zero,spread_first,ih _ hdiv]
      have hiff : c/2=0 ↔ c=0 := by omega
      simp only [hiff]
    · have h1 : c%2=1 := by omega
      rw [h1,spread_second,ih _ hdiv,if_neg (show c≠0 by omega)]
      split <;> simp

theorem bits_at {t : ℕ → Symbol} {j : ℕ} {w : List Bool} (h : Counter.Bits t j w)
    (i : Fin w.length) : t (j+i.val)=Counter.payload (w.get i) := by
  induction h with
  | nil => exact i.elim0
  | @cons j b w hb _ ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hb
    · simp only [Fin.val_succ,List.get_cons_succ]
      rw [show j+(k.val+1)=j+1+k.val by omega]
      exact ih k

/-- Start with a blank binary work tape and produce an interleaved
bank with 2^r columns and the minimal number of rows. All row
positions, delimiters, physical time and all-prefix space are explicit.
Choose r once for a particular register program. -/
theorem compiled_bank_power {n : ℕ} (input : Fin n → Bool) (r : ℕ) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w : List Bool),
      as.length≤(4*4^r)*(n*(2*Length.width n+4)+3) ∧
      Within (compile (widenN Length.program r)) input (2*maxIndex (Length.width n+1) r+1)
        (unboundedStart (compile (widenN Length.program r))) as ∧
      read (unboundedStep (compile (widenN Length.program r)) input)
        (unboundedStart (compile (widenN Length.program r))) as =
          TwoTrack.encode (encodeN (Length.live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u) r) ∧
      spreadN u r (2^r-1)=Counter.marker ∧
      (∀ (i : Fin w.length) (c : Fin (2^r)),
        spreadN u r (2^r*(i.val+1)+c.val)=Counter.payload (if c.val=0 then w.get i else false)) ∧
      spreadN u r (2^r*(w.length+1))=Counter.marker ∧
      Counter.value w=n ∧ w.length=Length.width n := by
  obtain ⟨f,u,w,hf,hr,hl,hframe,hv,hcan,_⟩ :=
    Length.source_input_length input (Length.width n) (Length.fits_width n)
  have hw := Length.canonical_exact_width hcan
  rw [hv] at hw
  let as := List.replicate f (0 : Fin 1)
  refine ⟨expand (expandN as r),u,w,?_,?_,?_,?_,?_,?_,hv,hw⟩
  · simp only [Counter.expand_length,as,expandN_length,List.length_replicate,←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hf
  · simpa only [encodeN_initial,TwoTrack.encode_initial] using (bounded_expandN hr.space r).expand
  · rw [←TwoTrack.encode_initial,←encodeN_initial,TwoTrack.read_expand,read_expandN]
    exact congrArg (fun p => TwoTrack.encode (encodeN p r)) hr.exec
  · have hp : 0<(2 : ℕ)^r := Nat.pow_pos (by decide)
    have he := observe u r 0 (2^r-1) (by omega)
    simp only [Nat.mul_zero,Nat.zero_add,hl] at he
    rw [he]
    split <;> rfl
  · intro i c
    rw [observe u r _ _ c.isLt,Nat.add_comm i.val 1,bits_at hframe.bits i]
    split <;> rfl
  · have h := observe u r (1+w.length) 0 (Nat.pow_pos (by decide))
    simp only [Nat.add_zero,if_true,hframe.delimiter] at h
    simpa only [Nat.add_comm w.length 1] using h

end P11.Complexity.WorkTape.TwoTrack.RowStride
