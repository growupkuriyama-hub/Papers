import P11.CFGAlternatingGuards
import P11.CFGSuperSeed

/-! The base-to-macro and macro-to-super derivations in §7.
The guard condition is exactly the hypothesis of the many-sentinel
lemma; these results do not use the later scale/interchange argument. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X : N} [Semigroup S]

def GuardHypothesis (s : FreeMonoid A →* WithOne S) (K : MinimalIdeal S) (a : A) (q : ℕ) : Prop :=
  ∀ w, Starts a w → Ends a w → Guards a q w → ∃ k ∈ K.carrier, s (ofList w) = (k : WithOne S)

private theorem guards_absorb (s : FreeMonoid A →* WithOne S) {a : A} {e k : S}
    (ha : s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    (w : List A) (hf : Starts a w) (hl : Ends a w) (hw : s (ofList w) = (k : WithOne S)) :
    e*k=k ∧ k*e=k := by
  constructor
  · apply Option.some.inj
    change (↑(e*k) : WithOne S) = ↑k
    rw [WithOne.coe_mul, ← hw]
    obtain ⟨t,ht⟩ := hf
    rw [ht]
    change (e : WithOne S) * s (FreeMonoid.of a * ofList t) =
      s (FreeMonoid.of a * ofList t)
    rw [map_mul,ha,← mul_assoc,← WithOne.coe_mul,he]
  · apply Option.some.inj
    change (↑(k*e) : WithOne S) = ↑k
    rw [WithOne.coe_mul, ← hw]
    obtain ⟨t,ht⟩ := hl
    rw [ht,ofList_append]
    change s (ofList t * FreeMonoid.of a) * (e : WithOne S) =
      s (ofList t * FreeMonoid.of a)
    rw [map_mul,ha,mul_assoc,← WithOne.coe_mul,he]

namespace Parse

/-- Replace every other one of the first 2q+1 base-seed occurrences
by its ordinary short nonpure derivation. The unchanged neighbors
supply disjoint guards and the whole derivation has no greater length. -/
theorem exists_macro_seed (s : FreeMonoid A →* WithOne S) (K : MinimalIdeal S)
    {a : A} {e : S} (ha : s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    {q T : ℕ} (hT : 1 ≤ T) (short : ShortChoice G T)
    (guard : GuardHypothesis s K a q)
    (p : Parse G X) (hp : p.PureBest a) (hc : 2*q+1 ≤ p.seedCount (baseLayer T)) :
    ∃ v : Parse G X, ∃ k ∈ K.carrier, s (ofList v.yield) = (k : WithOne S) ∧
      e*k=k ∧ k*e=k ∧ v.yield.length ≤ p.yield.length := by
  have hpos : 0 < p.seedCount (baseLayer T) := by omega
  obtain ⟨m,hm,hbase⟩ := p.exists_minimal_marks _ hpos
  let alt : {Y : N} → Parse G Y → Parse G Y := fun p => (short p).val
  let sel := m.candidates alt
  let plan := sel.compile short
  let w := plan.layout
  have ht : w.anchors = m.selected.map (Mark.Slot.useAlt alt) :=
    (sel.compile_selected short).trans (m.selected_candidates alt)
  have hlen : 2*q ≤ w.middle.length := by
    have hl := congrArg List.length ht
    simp only [Layout.anchors,List.length_cons,List.length_map,hm] at hl
    omega
  have data (x : Slot G) (hx : x ∈ w.anchors) :
      AllA a (x.word false) ∧ 2 ≤ (x.word false).length ∧
        (∃ b ∈ x.word true, b ≠ a) ∧
        (x.word true).length ≤ (x.word false).length := by
    rw [ht] at hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hl,hr⟩ := hbase v hv
    have hb := m.selected_before_best hp v hv
    obtain ⟨h₂,_,hT',hn⟩ := base_seed_alternative hT short v.2.before hb hl hr
    exact ⟨hb.pure,h₂,hn,hT'.trans (of_decide_eq_true hl).le⟩
  have hword : ∀ b ∈ w.seedWord (fun _ => false) 0, b=a := by
    rw [← plan.replaySeeds_yield, plan.replaySeeds_all_old, sel.compile_original]
    exact hp.pure
  obtain ⟨hf,hs,hg⟩ := w.seedGap_pure hword
  have hfirst := data w.first (by simp [Layout.anchors])
  have hframes (x : Layout.Frame G) (hx : x ∈ w.middle) : Layout.GoodFrame a x := by
    have hslot := data x.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    exact ⟨hg x hx,hslot.1,hslot.2.1,hslot.2.2.1⟩
  obtain ⟨hstart,hend,hcount⟩ := w.macroWord_guards a q hlen hframes
    (allA_append hf hfirst.1) (by
      have hh := hfirst.2.1
      simp only [List.length_append]
      omega) hs
  let out := plan.replaySeeds (Layout.oddPick q) 0
  have hy : out.yield = w.seedWord (Layout.oddPick q) 0 := plan.replaySeeds_yield _ _
  rw [← hy] at hstart hend hcount
  obtain ⟨k,hk,hkt⟩ := guard out.yield hstart hend hcount
  obtain ⟨hL,hR⟩ := guards_absorb s ha he out.yield hstart hend hkt
  have hbound : out.yield.length ≤ p.yield.length := by
    apply sel.replaySeeds_length short
    intro v hv
    have hsel : w.anchors = sel.selected := sel.compile_selected short
    have hmem : v ∈ w.anchors := by rwa [hsel]
    exact (data v hmem).2.2.2
  exact ⟨out,k,hk,hkt,hL,hR,hbound⟩

/-- A super-seed with the manuscript's threshold admits a short
idempotent sentinel under the stated guard hypothesis. The typed
replacement was built, not assumed. -/
theorem exists_super_seed [Fintype N] [DecidableEq N]
    (s : FreeMonoid A →* WithOne S) (K : MinimalIdeal S)
    {a : A} {e : S} (ha : s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    {q T : ℕ} (hT : 1 ≤ T) (short : ShortChoice G T) (guard : GuardHypothesis s K a q)
    {r : ℕ} (hr : 0 < r)
    (hi : ∀ y : S, (y : WithOne S)^r * (y : WithOne S)^r = (y : WithOne S)^r)
    (p : Parse G X) (hp : p.PureBest a)
    (hc : (r-1)*Fintype.card N+1 ≤ p.seedCount (nextLayer (baseLayer T) (2*q+1))) :
    ∃ v : Parse G X, ∃ k ∈ K.carrier, k*k=k ∧
      e*k=k ∧ k*e=k ∧ s (ofList v.yield) = (k : WithOne S) ∧
        v.yield.length ≤ p.yield.length := by
  have hpos : 0 < p.seedCount (nextLayer (baseLayer T) (2*q+1)) := by omega
  obtain ⟨m,hm,hmin⟩ := p.exists_minimal_marks _ hpos
  apply m.exists_amplified_seed K hp s e ha he r hr hi (by omega)
  intro v hv
  exact exists_macro_seed s K ha he hT short guard v.2.before (m.selected_before_best hp v hv)
    (of_decide_eq_true (hmin v hv).1)

end Parse
end P11.FixedTyping.BinaryCFG
