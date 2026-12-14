import P13.ParikhDigitVectors
import Mathlib.Data.Fintype.Pi

/-! The local carry equations for all coordinates are synchronized
on the same coefficient-bit choice. The step bound is numerical,
so the annotated transition system is a real finite machine. -/
namespace P13.Parikh.VectorCarry
open P13.Parikh.Carry
open scoped BigOperators
variable {m d : ℕ}

abbrev Params (m d : ℕ) := Fin m→Fin d→ℕ
abbrev Both (m d : ℕ) := Digits.Column m × Digits.Column d

def coordColumn (P : Params m d) (a : Both m d) (j : Fin d) : Carry.Column :=
  ⟨∑ i,bit (a.1 i)*P i j,a.2 j⟩

def Vstep (P : Params m d) (p : Fin d→ℕ) (a : Both m d) (q : Fin d→ℕ) : Prop :=
  ∀ j,p j+(coordColumn P a j).input=bit ((coordColumn P a j).output)+2*q j

inductive Vpath (P : Params m d) : (Fin d→ℕ)→List (Both m d)→(Fin d→ℕ)→Prop
  | nil (p : Fin d→ℕ) : Vpath P p [] p
  | cons {p q r : Fin d→ℕ} {a : Both m d} {as : List (Both m d)} :
      Vstep P p a q → Vpath P q as r → Vpath P p (a::as) r

theorem path_coords (P : Params m d) (p q : Fin d→ℕ) (z : List (Both m d)) :
    Vpath P p z q ↔ ∀ j,Path (p j) (z.map (fun a => coordColumn P a j)) (q j) := by
  constructor
  · intro h
    induction h with
    | nil p => exact fun j => .nil (p j)
    | cons hS hP ih => exact fun j => .step (hS j) (ih j)
  · intro h
    classical
    induction z generalizing p with
    | nil =>
      have he (j : Fin d) : p j=q j := by
        simpa [Carry.read] using (value_exact (p j) [] (q j)).mp (h j)
      rw [funext he]
      exact .nil _
    | cons a as ih =>
      have hh (j : Fin d) : ∃ r, p j+(coordColumn P a j).input=bit (coordColumn P a j).output+2*r ∧
          Path r (as.map fun b => coordColumn P b j) (q j) := by
        cases h j with
        | step hE hR => exact ⟨_,hE,hR⟩
      choose r hE hR using hh
      exact .cons hE (ih r hR)

theorem input_weight (P : Params m d) (z : List (Both m d)) (j : Fin d) :
    read Carry.Column.input (z.map fun a => coordColumn P a j)=
      ∑ i,Digits.read (z.map Prod.fst) i*P i j := by
  induction z with
  | nil => simp [Carry.read,Digits.read]
  | cons a z ih =>
    rw [List.map_cons,Carry.read,ih,List.map_cons]
    simp only [coordColumn,Digits.read,Nat.add_mul,Nat.mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem output_value (P : Params m d) (z : List (Both m d)) (j : Fin d) :
    read (fun a => bit a.output) (z.map fun a => coordColumn P a j)=
      Digits.read (z.map Prod.snd) j := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    rw [List.map_cons,Carry.read,ih,List.map_cons]
    rfl

theorem vector_exact (P : Params m d) (p q : Fin d→ℕ) (z : List (Both m d)) :
    Vpath P p z q ↔ ∀ j,p j+(∑ i,Digits.read (z.map Prod.fst) i*P i j)=
      Digits.read (z.map Prod.snd) j+2^z.length*q j := by
  rw [path_coords]
  simp only [value_exact,input_weight,output_value,List.length_map]

def bound (base : Fin d→ℕ) (P : Params m d) (j : Fin d) := base j+∑ i,P i j

abbrev State (base : Fin d→ℕ) (P : Params m d) := (j : Fin d)→Fin (bound base P j + 1)

def start (base : Fin d→ℕ) (P : Params m d) : State base P :=
  fun j => ⟨base j,Nat.lt_succ_of_le (Nat.le_add_right ..)⟩

def finish (base : Fin d→ℕ) (P : Params m d) : State base P :=
  fun _ => 0

def forget {base : Fin d→ℕ} {P : Params m d} (p : State base P) (j : Fin d) := (p j).val

theorem forget_injective {base : Fin d→ℕ} {P : Params m d} :
    Function.Injective (forget : State base P → _) :=
  fun _ _ h => funext fun j => Fin.ext (congrFun h j)

def Fstep {base : Fin d→ℕ} (P : Params m d) (p : State base P)
    (a : Both m d) (q : State base P) : Prop := Vstep P (forget p) a (forget q)

instance {base : Fin d→ℕ} (P : Params m d) (p q : State base P) (a : Both m d) :
    Decidable (Fstep P p a q) := by unfold Fstep Vstep; infer_instance

inductive Fpath {base : Fin d→ℕ} (P : Params m d) : State base P→List (Both m d)→State base P→Prop
  | nil (p : State base P) : Fpath P p [] p
  | cons {p q r : State base P} {a : Both m d} {as : List (Both m d)} :
      Fstep P p a q → Fpath P q as r → Fpath P p (a::as) r

theorem finite_iff (base : Fin d→ℕ) (P : Params m d) (p q : State base P) (z : List (Both m d)) :
    Fpath P p z q ↔ Vpath P (forget p) z (forget q) := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons hS hT ih => exact .cons hS ih
  · intro h
    generalize hp : forget p = x at h
    generalize hq : forget q = y at h
    induction h generalizing p q with
    | nil =>
      have he := forget_injective (hp.trans hq.symm)
      subst q
      exact .nil _
    | @cons x mid y a as hX hY ih =>
      have hB (j : Fin d) : mid j≤bound base P j := by
        have hP := (p j).isLt
        have hE := hX j
        have hSum : (coordColumn P a j).input ≤ bound base P j := by
          apply le_trans _ (Nat.le_add_left ..)
          change (∑ i, bit (a.1 i)*P i j) ≤ ∑ i,P i j
          exact Finset.sum_le_sum (fun i _ => by simpa using Nat.mul_le_mul_right (P i j) (bit_le (a.1 i)))
        rw [←hp] at hE
        change (p j).val+_=_ at hE
        omega
      let mid' : State base P := fun j => ⟨mid j,Nat.lt_succ_of_le (hB j)⟩
      have hS : Fstep P p a mid' := by unfold Fstep; rw [hp]; exact hX
      exact .cons hS (ih mid' q rfl hq)

end P13.Parikh.VectorCarry
