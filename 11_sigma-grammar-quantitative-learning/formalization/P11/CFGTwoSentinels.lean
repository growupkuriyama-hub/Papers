import P11.CFGSeedLayout
import P11.CFGNeutralInterval

/-! From two retained occurrences, derive the two witnessed
identities used for Euclidean reduction and pure gap collapse.
The same exterior reaching context works for all three derivations. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N}

namespace Plan

/-- The two slots may already be the result of retaining only a pair
from a larger antichain. The intervening gap is left unmodified. -/
theorem two_sentinel_identities {M : Type*} [Monoid M]
    (s : FreeMonoid A →* M) (hsub : WordSubst G.lang s)
    (m : Plan G X) (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    (a ω : FreeMonoid A) {b g : ℕ} {gap : List (Slot G)} {last : Slot G}
    (hm : m.layout.middle = [(gap,last)])
    (hfirst : ofList (m.layout.first.word false) = a^b)
    (hlast : ofList (last.word false) = a^b)
    (hω₁ : ofList (m.layout.first.word true) = ω) (hω₂ : ofList (last.word true) = ω)
    (hg : ofList (Layout.oldGap gap) = a^g)
    (hL : s a * s ω=s ω) (hR : s ω * s a=s ω) (hK : s ω*s ω=s ω) :
    WitnessedCommute G.lang a ω (g+b) ∧
      WordDist G.lang (ω*a^g*ω) (ω*a^(g+b)) := by
  let l := ofList c.prefixWord * ofList (Layout.oldGap m.layout.front)
  let r := ofList (Layout.oldGap m.layout.back) * ofList c.suffixWord
  have hp₁ : l*(ω*a^(g+b))*r ∈ G.lang := by
    have h := c.plug_mem_lang hy (m.replaySeeds (fun i => i==0) 0)
    rw [m.replaySeeds_yield] at h
    simpa only [l,r,Layout.seedWord,hm,Layout.seedBody,Nat.reduceAdd,beq_self_eq_true,
      (show ((1:ℕ)==0) = false by rfl),List.append_nil,ofList_append,hω₁,hlast,hg,
      pow_add,mul_assoc] using h
  have hp₂ : l*(a^(g+b)*ω)*r ∈ G.lang := by
    have h := c.plug_mem_lang hy (m.replaySeeds (fun i => i==1) 0)
    rw [m.replaySeeds_yield] at h
    simpa only [l,r,Layout.seedWord,hm,Layout.seedBody,Nat.reduceAdd,beq_self_eq_true,
      (show ((0:ℕ)==1) = false by rfl),List.append_nil,ofList_append,hfirst,hω₂,hg,
      Nat.add_comm g b,pow_add,mul_assoc] using h
  have hp₃ : l*(ω*a^g*ω)*r ∈ G.lang := by
    have h := c.plug_mem_lang hy (m.replaySeeds (fun _ => true) 0)
    rw [m.replaySeeds_yield] at h
    simpa only [l,r,Layout.seedWord,hm,Layout.seedBody,List.append_nil,ofList_append,hω₁,hω₂,
      hg,mul_assoc] using h
  have typeLeft (n : ℕ) : s (a^n*ω) = s ω := by
    simp only [map_mul,map_pow]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_assoc,hL,ih]
  have typeRight (n : ℕ) : s (ω*a^n) = s ω := by
    simp only [map_mul,map_pow]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,hR]
  have htype₁ : s (ω*a^(g+b)) = s (a^(g+b)*ω) :=
    (typeRight _).trans (typeLeft _).symm
  have htype₂ : s (ω*a^g*ω) = s (ω*a^(g+b)) := by
    rw [map_mul s (ω*a^g) ω,typeRight,hK,typeRight]
  exact ⟨⟨hsub htype₁ ⟨l,r,hp₁,hp₂⟩,l,r,hp₁⟩,hsub htype₂ ⟨l,r,hp₃,hp₁⟩⟩

end Plan
end P11.FixedTyping.BinaryCFG
