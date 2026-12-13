import P13.TupleTestCatalogue

/-! The output grammar uses a fresh start plus the finite pool of
named positive tuples. Names are syntactic labels, not objects
that must be derivable by the original target grammar. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.MCFG.FanOne P13.Lower
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
local instance : DecidableEq (PosWord A) :=
  inferInstanceAs (DecidableEq {w : Word A // w≠1})

variable (B : Finset (Word A))

abbrev Name (B : Finset (Word A)) (f : ℕ) :=
  (i : Fin f) × (↑(tuples B (i.val+1)) : Set (Objects A f i))

abbrev Label (B : Finset (Word A)) (f : ℕ) := Unit⊕Name B f

def fan : Label B f→ℕ
  | .inl _ => 1
  | .inr x => x.1.val+1

def start : Label B f := .inl ()

theorem fan_pos (X : Label B f) : 0<fan B X := by
  cases X <;> simp [fan]

theorem fan_le (hf : 0<f) (X : Label B f) : fan B X≤f := by
  cases X with
  | inl _ => exact hf
  | inr x => exact x.1.isLt

def named (i : Fin f) (x : Objects A f i) (hx : ∀ j,(x j).val∈B) : Label B f :=
  .inr ⟨i,⟨x,(tuple_exact B x).mpr hx⟩⟩

abbrev TaggedRule (B : Finset (Word A)) (f : ℕ) :=
  (X : Label B f) × Shape A (Label B f) (fan B) X

local instance : DecidableEq (Name B f) :=
  inferInstanceAs (DecidableEq (Sigma (fun i : Fin f =>
    {x : Objects A f i // x∈tuples B (i.val+1)})))

def labelDecidableEq : DecidableEq (Label B f) :=
  inferInstanceAs (DecidableEq (Unit ⊕ Name B f))

instance : DecidableEq (TaggedRule B f) :=
  letI : DecidableEq (Label B f) := labelDecidableEq B
  letI : ∀ X : Label B f, DecidableEq (Shape A (Label B f) (fan B) X) :=
    fun _ => shapeDecidableEq
  inferInstanceAs (DecidableEq (Sigma (fun X : Label B f => Shape A (Label B f) (fan B) X)))

def dataLiteral (x : PosWord A) : TaggedRule B f where
  fst := start B
  snd := {
    rank := 0
    child := Fin.elim0
    template := {
      body := fun _ => x.val.toList.map Sum.inl
      positive := fun _ h => x.property ((FreeMonoid.ofList_toList _).symm.trans
        (congrArg FreeMonoid.ofList (List.map_eq_nil_iff.mp h)))
      linear := by
        simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
          List.append_nil,enumerate]
        have h (cs : List A) : readVars (cs.map (Sum.inl : A→Symbol A (fun i => fan B (f:=f) (Fin.elim0 i))))=[] := by
          induction cs with
          | nil => rfl
          | cons a cs ih => exact ih
        rw [h] } }

def startLink (hf : 0<f) (x : Tuple A 1) (hx : ∀ j,(x j).val∈B) : TaggedRule B f where
  fst := start B
  snd := {
    rank := 1
    child := fun _ => named B (root hf) x hx
    template := {
      body := fun _ => [.inr ⟨(0 : Fin 1),(0 : Fin 1)⟩]
      positive := fun _ => List.cons_ne_nil _ _
      linear := List.Perm.refl _ } }

theorem dataLiteral_rank (x : PosWord A) : (dataLiteral B (f:=f) x).2.rank=0 := rfl
theorem startLink_rank (hf : 0<f) (x : Tuple A 1) (hx : ∀ j,(x j).val∈B) :
    (startLink B hf x hx).2.rank=1 := rfl

end P13.MCFG.TupleLearning.NativeLearner
