import P13.ParikhFirstAppearances
import Mathlib.Data.List.Perm.Subperm

/-! A pump history admits a bounded distinct prefix of first
appearances and an unrestricted generated commutative tail. -/
namespace P13.Parikh
open P11.FixedTyping

variable {N A W : Type*} {G : NullableBinaryCFG N A} [DecidableEq N] [Fintype N]
variable [AddCommMonoid W] (w : A→W)

/-- A list of distinct legal first insertions accounts for the
base, and every extra copy is selected from its periods. -/
theorem linear_history {X : N} (v : W) :
    (∃ p : G.Parse X,mass w p=v) ↔
      ∃ seed : G.Parse X,Simple seed ∧
        ∃ (r : List (Pump G)) (T : Finset N), History (support seed) r T ∧ r.Nodup ∧
          ∃ tail : List (Pump G), (∀ b∈tail,b∈r) ∧
            mass w seed+(r.map (·.weight w)).sum+(tail.map (·.weight w)).sum=v := by
  classical
  rw [mass_history]
  constructor
  · rintro ⟨seed,hS,l,T,hHist,hW⟩
    obtain ⟨r,hR,hN,hEq⟩ := hHist.firstAppearances
    have hSub := hN.subperm (fun b hb => (hEq b).mp hb)
    obtain ⟨l',hp,hL⟩ := List.subperm_iff.mp hSub
    obtain ⟨tail,he⟩ := hL.exists_perm_append
    have hPerm := hp.symm.trans he
    refine ⟨seed,hS,r,T,hR,hN,tail,?_,?_⟩
    · intro x hx
      exact (hEq x).mpr (hPerm.symm.subset (List.mem_append_right _ hx))
    · have hSum := (hPerm.map (·.weight w)).sum_eq
      rw [List.map_append,List.sum_append] at hSum
      rw [add_assoc,←hSum]
      exact hW
  · rintro ⟨seed,hS,r,T,hHist,_,tail,hTail,hV⟩
    obtain ⟨U,hU⟩ := hHist.extend (fun b hb => ⟨b,hTail b hb,rfl⟩)
    have hAppend {S T U : Finset N} {l m : List (Pump G)}
        (hL : History S l T) (hR : History T m U) : History S (l++m) U := by
      induction hL with
      | nil => exact hR
      | cons hA _ ih => exact .cons hA (ih hR)
    refine ⟨seed,hS,r++tail,U,hAppend hHist hU,?_⟩
    rw [List.map_append,List.sum_append,←add_assoc]
    exact hV

end P13.Parikh
