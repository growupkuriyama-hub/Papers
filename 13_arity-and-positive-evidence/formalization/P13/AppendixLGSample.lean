import P13.AppendixRetainedContext
import P13.AppendixBUNFCounts
import Mathlib.Tactic.Ring

/-! The exact statement of Appendix A.5, with the characteristic
sample constructed from its prescribed representatives and contexts. -/
namespace P13.AppendixLG

open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.OriginalThickness P13.AppendixHeavy
open scoped BigOperators

variable {A N S : Type*} [DecidableEq A] [DecidableEq N] [Fintype N] [Fintype A]
variable [Semigroup S] [Fintype S] [DecidableEq S]
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

omit [DecidableEq A] [Fintype A] in
theorem shortest_parse {N' : Type*} {B : NullableBinaryCFG N' A} {X : N'}
    (h : Nonempty (B.Parse X)) : ∃ q : B.Parse X,∀ p : B.Parse X,q.yield.length≤p.yield.length := by
  classical
  obtain ⟨p⟩ := h
  let T (n : ℕ) := ∃ q : B.Parse X,q.yield.length=n
  have hT : ∃ n,T n := ⟨p.yield.length,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hT
  exact ⟨q,fun r => hq.trans_le (Nat.find_min' hT (show T r.yield.length from ⟨r,rfl⟩))⟩

omit [Fintype A] in
theorem lg_designated_data (G : GeneralCFG N A) (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (hLG : LocalGroup S) {e : S} (he : e*e=e) (heK : e∈K.carrier)
    (P : Productive G) (hL : G.lang.Nonempty) {T : ℕ} (hT : G.HasShort T)
    {X : N} (hX : X∈G.initial) (access : ∀ Y,Access G X Y) :
    ∃ D : ContextData.Data (G.binary.refinement (extendTyping s)),
      (∀ Y p,(D.p Y).yield.length≤(p : (G.binary.refinement (extendTyping s)).Parse Y).yield.length) ∧
      (∀ Y,(ContextData.chosen D Y).length≤(1+constant S e*(Fintype.card S+1))*gsize G*max 1 T) ∧
      (∀ Y,exteriorLen (D.ctx Y)≤2*gsize G*max 1 T) ∧
      (∀ Y,Y∈(G.binary.refinement (extendTyping s)).initial →
        (ContextData.ctxPair D Y).1=1 ∧ (ContextData.ctxPair D Y).2=1) := by
  classical
  let B := G.binary.refinement (extendTyping s)
  have hQ (Y : G.binary.TypedRetained (extendTyping s)) := retained_short_rep G s hLG he heK hL hT Y
  have hMin (Y : G.binary.TypedRetained (extendTyping s)) := shortest_parse (Nonempty.intro (hQ Y).choose)
  let rep : ∀ Y,B.Parse Y := fun Y => (hMin Y).choose
  have hCtx (Y : G.binary.TypedRetained (extendTyping s)) :
      ∃ Z : G.binary.TypedRetained (extendTyping s),∃ c : B.Context Y Z,
        Z∈B.initial ∧ exteriorLen c≤2*gsize G*max 1 T ∧
          (Y∈B.initial → c.exterior.1=1 ∧ c.exterior.2=1) := by
    by_cases hi : Y∈B.initial
    · exact ⟨Y,.hole,hi,Nat.zero_le _,by simp [Context.exterior]⟩
    · obtain ⟨Z,c,hZ,hC⟩ := retained_short_context G s P hT hX access Y
      exact ⟨Z,c,hZ,hC,fun h => (hi h).elim⟩
  let C : ContextData.Data B :=
    { p := rep
      root := fun Y => (hCtx Y).choose
      atStart := fun Y => (hCtx Y).choose_spec.choose_spec.1
      ctx := fun Y => (hCtx Y).choose_spec.choose }
  exact ⟨C,fun Y => (hMin Y).choose_spec,
    fun Y => ((hMin Y).choose_spec (hQ Y).choose).trans (hQ Y).choose_spec,
    fun Y => (hCtx Y).choose_spec.choose_spec.2.1,
    fun Y => (hCtx Y).choose_spec.choose_spec.2.2⟩

theorem lg_quadratic_evidence (G : GeneralCFG N A) (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (hLG : LocalGroup S) {e : S} (he : e*e=e) (heK : e∈K.carrier)
    (P : Productive G) (hL : G.lang.Nonempty) (hSub : PositiveWordSubst G.lang s)
    {T : ℕ} (hT : G.HasShort T) {X : N} (hX : X∈G.initial) (access : ∀ Y,Access G X Y) :
    let h := Fintype.card S+1
    ∃ D : ContextData.Data (G.binary.refinement (extendTyping s)),
      Characteristic (extendTyping s) G.lang (ContextData.evidence D) ∧
      (∑ w∈ContextData.evidence D,(w.length+1)) ≤
        2*(h+h^2)*(5+2*constant S e*h)*(gsize G)^2*max 1 T := by
  classical
  obtain ⟨D,_,hRep,hC,hInit⟩ := lg_designated_data G s hLG he heK P hL hT hX access
  let B := G.binary.refinement (extendTyping s)
  have hEq : B.lang=G.lang := by
    unfold B NullableBinaryCFG.refinement
    rw [retained_lang,typed_lang,G.binary_lang]
  have hS : WordSubst B.lang (extendTyping s) := hEq.symm ▸ wordSubst_extendTyping hSub
  have hMono {Y} (p : B.Parse Y) :
      extendTyping s (FreeMonoid.ofList p.yield)=extendTyping s (ContextData.chosen D Y) := by
    have hp := p.forgetRetained.yield_type
    have hr := (D.p Y).forgetRetained.yield_type
    simpa only [ContextData.chosen,Parse.forgetRetained_yield] using hp.trans hr.symm
  refine ⟨D,hEq ▸ ContextData.characteristic D (extendTyping s) hS hMono hInit,?_⟩
  let h := Fintype.card S+1
  let g := gsize G
  let C := constant S e
  let τ := max 1 T
  have hg : 1≤g := (G.size_pos hL).trans_le (presentation_le_gsize G)
  have ht : 1≤τ := le_max_left _ _
  have hRepLen : 1≤(1+C*h)*g*τ := Nat.mul_pos (Nat.mul_pos (by omega : 1≤1+C*h) hg) ht
  have hUpper := ContextData.evidence_total D ((1+C*h)*g*τ) (2*g*τ) hRepLen hRep hC
  obtain ⟨hN,hR⟩ := normalized_typed_counts G s
  have hGPos : 1≤g*τ := Nat.mul_pos hg ht
  have hWord : 2*g*τ+2*((1+C*h)*g*τ)+1≤(5+2*C*h)*g*τ := by
    calc
      _ ≤ 2*g*τ+2*((1+C*h)*g*τ)+g*τ := Nat.add_le_add_left hGPos _
      _ = _ := by ring
  calc
    _ ≤ _ := hUpper
    _ ≤ (2*h*g+2*h^2*g)*((5+2*C*h)*g*τ) := Nat.mul_le_mul (Nat.add_le_add hN hR) hWord
    _ = _ := by change _=2*(h+h^2)*(5+2*C*h)*g^2*τ; ring

end P13.AppendixLG
