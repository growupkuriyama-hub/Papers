import P13.BooleanExponentCFG
import P13.ParikhCFGBridge
import P13.ParikhLinearCoefficients
import Mathlib.Algebra.Group.Pi.Basic

/-! Connect the exact exponent CFG to the effective finite unions
of linear codes, for concrete rosters of its normalization labels. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.MCFG P13.Lower P13.Parikh

variable {A N : Type*} {n : ℕ} [DecidableEq A] [DecidableEq N] [Fintype A] [Fintype N]
variable (u : Fin n→PosWord A) (G : CountedMCFG A N)

abbrev RosterFor (q : Fin (n+1)) : Type _ :=
  Roster (exponentCFG u G 0 q).Label (EdgeLetter A n)

def exponentCodes (ls : ∀ q,RosterFor u G q) : List (LinearCode (Fin n→ℕ)) :=
  (List.ofFn fun q => cfgCodes (exponentCFG u G 0 q) (ls q) emittedWeight).flatten

omit [DecidableEq A] [Fintype A] in
theorem point_mass (z : List (EdgeLetter A n)) (j : Fin n) :
    wordMass emittedWeight z j = (z.map fun a => emittedWeight a j).sum := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change emittedWeight a j + wordMass emittedWeight z j =
      emittedWeight a j + (z.map fun a => emittedWeight a j).sum
    rw [ih]

theorem exponent_codes_exact (ls : ∀ q,RosterFor u G q) (v : Fin n→ℕ) :
    exponentWord u v∈G.lang ↔ ∃ c∈exponentCodes u G ls,c.accepts v := by
  rw [exponent_cfg_exact]
  constructor
  · rintro ⟨q,z,hZ,hV⟩
    have hMass : wordMass emittedWeight z.toList=v := by
      funext j
      rw [point_mass]
      exact hV j
    obtain ⟨c,hC,hL⟩ := (cfg_codes_exact (exponentCFG u G 0 q) (ls q) emittedWeight v).mp ⟨z,hZ,hMass⟩
    exact ⟨c,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨q,rfl⟩,hC⟩,hL⟩
  · rintro ⟨c,hC,hV⟩
    obtain ⟨l,hL,hc⟩ := List.mem_flatten.mp hC
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hL
    obtain ⟨z,hZ,hMass⟩ := (cfg_codes_exact (exponentCFG u G 0 q) (ls q) emittedWeight v).mpr ⟨c,hc,hV⟩
    refine ⟨q,z,hZ,fun j => ?_⟩
    rw [wordWeight,←point_mass,hMass]

end P13.BooleanComparison
