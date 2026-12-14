import P13.AppendixYieldCharge
import P13.BUNFGeneralRoundtrip
import P13.AppendixLinearGrammarTable
import Mathlib.Data.Finset.Lattice.Fold

/-! Instantiate the exact A.4 budget with maximal literal RHS widths.
This gives the representative part of A.5 for the normalized grammar,
and its specific ordinary-to-typed bound for a BUNF input. -/
namespace P13.AppendixLG

open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.AppendixHeavy
open P13.AppendixForest.Forest
open scoped BigOperators
variable {A N S : Type*} [Semigroup S] [Fintype N] [DecidableEq N] [Fintype S] [DecidableEq S]

def maxWidth (G : GeneralCFG N A) (X : N) : ℕ :=
  (G.rules.filter fun r => r.1=X).sup fun r => r.2.length

omit [Fintype N] in
theorem width_ge (G : GeneralCFG N A) {X : N} {rhs : List (A ⊕ N)} (hr : (X,rhs)∈G.rules) :
    rhs.length≤maxWidth G X := by
  unfold maxWidth
  let r : N×List (A⊕N) := (X,rhs)
  have hh : r ∈ G.rules.filter (fun (r : N×List (A⊕N)) => r.1=X) :=
    Finset.mem_filter.mpr ⟨hr,rfl⟩
  exact Finset.le_sup (f:=fun (r : N×List (A⊕N)) => r.2.length) hh

theorem width_sum_bound (G : GeneralCFG N A) :
    (∑ X : N,maxWidth G X)≤G.presentationSize := by
  classical
  have hh (X : N) : maxWidth G X≤∑ r∈G.rules,if r.1=X then r.2.length else 0 := by
    apply Finset.sup_le
    intro r hr
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
    have h := Finset.single_le_sum
      (f:=fun r : N×List (A⊕N) => if r.1=X then r.2.length else 0)
      (fun _ _ => Nat.zero_le _) hr
    simpa [he] using h
  calc
    _ ≤ ∑ X : N,∑ r∈G.rules,if r.1=X then r.2.length else 0 := Finset.sum_le_sum (fun X _ => hh X)
    _ = ∑ r∈G.rules,r.2.length := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _; simp
    _ ≤ G.presentationSize := Finset.sum_le_sum (fun _ _ => Nat.le_succ _)

def gsize (G : GeneralCFG N A) : ℕ :=
  Fintype.card N+∑ r∈G.rules,(1+P13.AppendixLinear.arity r.2+r.2.length)

omit [DecidableEq N] in
theorem presentation_le_gsize (G : GeneralCFG N A) : G.presentationSize≤gsize G := by
  unfold gsize GeneralCFG.presentationSize
  apply le_trans _ (Nat.le_add_left _ _)
  exact Finset.sum_le_sum (fun _ _ => by omega)

theorem short_typed_yield_maxWidth (G : GeneralCFG N A) (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (h : LocalGroup S) {e : S} (he : e*e=e) (heK : e∈K.carrier)
    {T : ℕ} (hT : G.HasShort T) {ss w} (hp : G.Parse ss w) :
    ∃ u,G.Parse ss u ∧ val s u=val s w ∧
      u.length≤(ss.length+constant S e*(Fintype.card S+1)*(∑ X : N,maxWidth G X))*max 1 T :=
  short_typed_yield s ((P13.AppendixIdeal.localGroup_iff_idempotents K).mp h) he heK
    (maxWidth G) (max 1 T) (le_max_left _ _)
    (fun pp => let ⟨v,hv,hl⟩ := hT pp; ⟨v,hv,hl.trans (le_max_right _ _)⟩) (width_ge G) hp

section Binary

variable [DecidableEq A]

omit [Fintype N] in
theorem encode_spelling (G : GeneralCFG N A) {X : G.Label} {w : List A}
    (has : Nonempty (G.binary.Parse X)) (hp : G.Parse (G.spelling X) w) :
    ∃ q : G.binary.Parse X,q.yield=w := by
  rcases X with X|a|⟨r,rs,hs⟩
  · exact G.encode_old hp
  · obtain ⟨q⟩ := has
    have he := G.singleton_letter_yield (G.decode q)
    have hw := G.singleton_letter_yield hp
    exact ⟨q,he.trans hw.symm⟩
  · exact G.encode hp r hs

theorem normalized_rep (G : GeneralCFG N A) (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (h : LocalGroup S) {e : S} (he : e*e=e) (heK : e∈K.carrier)
    (hL : G.lang.Nonempty) {T : ℕ} (hT : G.HasShort T) {X : G.Label} (p : G.binary.Parse X) :
    ∃ q : G.binary.Parse X,val s q.yield=val s p.yield ∧
      q.yield.length≤(1+constant S e*(Fintype.card S+1))*gsize G*max 1 T := by
  obtain ⟨u,hu,hV,hLen⟩ := short_typed_yield_maxWidth G s h he heK hT (G.decode p)
  obtain ⟨q,hq⟩ := encode_spelling G ⟨p⟩ hu
  refine ⟨q,by rwa [hq],?_⟩
  rw [hq]
  have hH : (∑ X : N,maxWidth G X)≤gsize G := (width_sum_bound G).trans (presentation_le_gsize G)
  have hD : (G.spelling X).length≤gsize G := by
    rcases X with X|a|⟨r,rs,hs⟩
    · exact (G.size_pos hL).trans_le (presentation_le_gsize G)
    · exact (G.size_pos hL).trans_le (presentation_le_gsize G)
    · exact (hs.length_le.trans ((Nat.le_succ _).trans (G.rhs_length_bound r))).trans (presentation_le_gsize G)
  exact hLen.trans (Nat.mul_le_mul_right _ (by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add hD (Nat.mul_le_mul_left _ hH)))

omit [Fintype N] in
theorem bunf_rhs_le (B : RuleTable N A) {X rhs} (h : (X,rhs)∈(P13.BUNFGeneral.asGeneral B).rules) :
    rhs.length≤2 := by
  unfold P13.BUNFGeneral.asGeneral at h
  rcases Finset.mem_union.mp h with h|h
  · rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨_,_,hE⟩ := Finset.mem_image.mp h
        rw [←(Prod.mk.inj hE).2]
        simp
      · obtain ⟨_,_,hE⟩ := Finset.mem_image.mp h
        rw [←(Prod.mk.inj hE).2]
        simp
    · obtain ⟨_,_,hE⟩ := Finset.mem_image.mp h
      rw [←(Prod.mk.inj hE).2]
      simp
  · obtain ⟨_,_,hE⟩ := Finset.mem_image.mp h
    rw [←(Prod.mk.inj hE).2]
    simp

theorem bunf_typed_thickness (B : RuleTable N A) (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (h : LocalGroup S) {e : S} (he : e*e=e) (heK : e∈K.carrier)
    {T : ℕ} (hT : B.raw.HasShort T) {X : N} (p : B.raw.Parse X) :
    ∃ q : B.raw.Parse X,val s q.yield=val s p.yield ∧
      q.yield.length≤(1+2*constant S e*(Fintype.card S+1)*Fintype.card N)*max 1 T := by
  have hOne {X : N} {u : List A} (hu : (P13.BUNFGeneral.asGeneral B).Parse [.inr X] u) :
      ∃ q : B.raw.Parse X,q.yield=u := by
    cases P13.BUNFGeneral.reverse_forest B hu with
    | child q hRest => cases hRest; exact ⟨q,(List.append_nil _).symm⟩
  have hg : (P13.BUNFGeneral.asGeneral B).HasShort (max 1 T) := by
    intro X w hW
    obtain ⟨q,_⟩ := hOne hW
    obtain ⟨r,hR⟩ := hT q
    exact ⟨_,P13.BUNFGeneral.forward B r,hR.trans (le_max_right _ _)⟩
  obtain ⟨v,hV,hTy,hLen⟩ :=
    short_typed_yield s ((P13.AppendixIdeal.localGroup_iff_idempotents K).mp h) he heK
      (fun _ : N => 2) (max 1 T) (le_max_left _ _) hg (bunf_rhs_le B) (P13.BUNFGeneral.forward B p)
  obtain ⟨q,hQ⟩ := hOne hV
  refine ⟨q,by rwa [hQ],?_⟩
  rw [hQ]
  simpa [Finset.sum_const,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hLen

end Binary
end P13.AppendixLG
