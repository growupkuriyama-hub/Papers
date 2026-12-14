import P13.ParikhCarry
import Mathlib.Data.Nat.Log

/-! Synchronous finite bit vectors, least significant column first.
Short lists can be padded by zero columns without changing the value. -/
namespace P13.Parikh.Digits
open P13.Parikh.Carry
open scoped BigOperators

abbrev Column (d : ℕ) := Fin d→Bool

def read {d : ℕ} : List (Column d) → Fin d→ℕ
  | [] => fun _ => 0
  | b::bs => fun j => bit (b j)+2*read bs j

def pad {d : ℕ} (z : List (Column d)) (n : ℕ) : List (Column d) :=
  z++List.replicate n (fun _ => false)

theorem read_zeros (d n : ℕ) (j : Fin d) : read (List.replicate n (fun _ : Fin d => false)) j=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [read,bit,List.replicate_succ,ih]

theorem read_pad {d : ℕ} (z : List (Column d)) (n : ℕ) :
    read (pad z n) = read z := by
  induction z with
  | nil => exact funext (read_zeros d n)
  | cons b z ih =>
    funext j
    simp only [pad,List.cons_append,read]
    exact congrArg (fun v => bit (b j)+2*v) (congrFun ih j)

theorem pad_length {d : ℕ} (z : List (Column d)) (n : ℕ) :
    (pad z n).length=z.length+n := by simp [pad]

theorem read_bound {d : ℕ} (z : List (Column d)) (j : Fin d) :
    read z j<2^z.length := by
  induction z with
  | nil => change 0<1; decide
  | cons a z ih =>
    simp only [read,List.length_cons,pow_succ']
    have hb := bit_le (a j)
    omega

def encode {d : ℕ} : ℕ → (Fin d→ℕ) → List (Column d)
  | 0, _ => []
  | n+1, v => (fun j => decide (v j%2=1))::encode n (fun j => v j/2)

theorem encode_length {d : ℕ} (n : ℕ) (v : Fin d→ℕ) : (encode n v).length=n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [encode,ih]

theorem bit_odd (u : ℕ) : bit (decide (u%2=1))=u%2 := by
  by_cases h : u%2=1
  · simp [bit,h]
  · have hZ : u%2=0 := by omega
    simp [bit,hZ]

theorem encode_read {d : ℕ} (n : ℕ) (v : Fin d→ℕ) (h : ∀ j,v j<2^n) :
    read (encode n v)=v := by
  induction n generalizing v with
  | zero =>
    funext j
    have h' := h j
    simpa using (show 0=v j by simp at h'; omega)
  | succ n ih =>
    have hh (j : Fin d) : v j/2<2^n := by
      have h' := h j
      rw [pow_succ'] at h'
      omega
    funext j
    simp only [encode,read,bit_odd]
    rw [congrFun (ih _ hh) j]
    omega

def sufficientWidth {d : ℕ} (v : Fin d→ℕ) : ℕ :=
  Nat.log 2 (∑ j,v j)+1

theorem sufficientWidth_valid {d : ℕ} (v : Fin d→ℕ) :
    ∀ j,v j<2^(sufficientWidth v) := by
  intro j
  exact (Finset.single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _)

theorem common_encoding {d m : ℕ} (z : List (Column d)) (k : Fin m→ℕ) :
    ∃ p zs : _, zs=pad z p ∧ (encode zs.length k).length=zs.length ∧
      read zs=read z ∧ read (encode zs.length k)=k := by
  refine ⟨sufficientWidth k,pad z (sufficientWidth k),rfl,encode_length ..,read_pad ..,?_⟩
  apply encode_read
  intro j
  exact (sufficientWidth_valid k j).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by rw [pad_length]; omega))

end P13.Parikh.Digits
