import P11.GuardedBlocks
import P11.MinimalCorner

/-! Connect arbitrary interleaved block guards to the raw product and
the minimal ideal. No constraints on the types of the intervening
gaps, and no rectangular-group assumption. -/

namespace P11.FixedTyping

open FreeMonoid

variable {S α : Type*} [Semigroup S]

/-- Raw type of a list of guarded factors, each preceded by its own
possibly empty gap, and followed by a final possibly empty gap. -/
def guardedRaw (s : PosWord α →ₙ* S) (a : α)
    (xs : List (WithOne S × PosWord α)) (tail : WithOne S) : WithOne S :=
  (xs.map (fun (gap,w) => gap * (s ((letter a*w)*letter a) : WithOne S))).prod * tail

theorem guardedRaw_cap (s : PosWord α →ₙ* S) {e : S} (he : e*e=e)
    {a : α} (ha : s (letter a) = e) (xs : List (WithOne S × PosWord α))
    (tail : WithOne S) :
    letI := Corner.monoid e he
    (((xs.map (fun (gap,w) => Corner.cap he gap * guardedValue s he w)).prod *
      Corner.cap he tail).val : WithOne S) =
        (e : WithOne S) * guardedRaw s a xs tail * (e : WithOne S) := by
  letI := Corner.monoid e he
  induction xs with
  | nil => simpa only [guardedRaw, List.map_nil, List.prod_nil, one_mul] using Corner.coe_cap he tail
  | cons x xs ih =>
    rcases x with ⟨u,w⟩
    let g := guardedValue s he w
    have hg : g.val = s ((letter a*w)*letter a) := by
      simp only [g, guardedValue, Corner.val_sandwich, map_mul, ha]
    have hl : (e : WithOne S) * (g.val : WithOne S) = g.val := by
      rw [← WithOne.coe_mul, g.property.1]
    have hr : (g.val : WithOne S) * (e : WithOne S) = g.val := by
      rw [← WithOne.coe_mul, g.property.2]
    simp only [List.map_cons, List.prod_cons]
    change ((((Corner.cap he u * g) *
      (xs.map (fun (gap,w) => Corner.cap he gap * guardedValue s he w)).prod) *
      Corner.cap he tail).val : WithOne S) = _
    rw [mul_assoc, mul_assoc, Corner.val_mul he, Corner.val_mul he,
      WithOne.coe_mul, WithOne.coe_mul, Corner.coe_cap, ih]
    have hraw : guardedRaw s a ((u,w)::xs) tail =
        u * (g.val : WithOne S) * guardedRaw s a xs tail := by
      simp only [guardedRaw, hg, List.map_cons, List.prod_cons, mul_assoc]
    rw [hraw]
    calc
      (_ : WithOne S) =
          ((e : WithOne S) * u) * ((e : WithOne S) * g.val * (e : WithOne S)) *
            guardedRaw s a xs tail * (e : WithOne S) := by simp only [mul_assoc]
      _ = _ := by rw [hl, hr]; simp only [mul_assoc]

/-- Raw form of the guarded threshold for a word beginning and ending
at the distinguished type. The list records a non-overlapping
factorization, and an empty gap is the fresh identity. -/
theorem guardedRaw_mem_minimal [Fintype S] [DecidableEq S]
    (s : PosWord α →ₙ* S) (onto : Function.Surjective s)
    (K : MinimalIdeal S) (hF : ∀ f (hf : f*f=f),
      (¬ (letI := Corner.monoid f hf; ∀ x : Corner f, IsUnit x)) → CommFibre s f)
    {e : S} (he : e*e=e) (heK : e ∉ K.carrier)
    {a : α} (ha : s (letter a) = e) (xs : List (WithOne S × PosWord α))
    (tail : WithOne S) (hn : ∀ p ∈ xs, ∃ b ∈ p.2.val.toList, b ≠ a)
    (hcard : Fintype.card S < xs.length)
    {t : S} (ht : guardedRaw s a xs tail = (t : WithOne S)) (hends : e*t*e=t) :
    t ∈ K.carrier := by
  letI := Corner.monoid e he
  have hK (f : S) (hf : f*f=f) (hfK : f ∉ K.carrier) : CommFibre s f :=
    hF f hf (fun h => hfK ((K.allUnits_corner_iff hf).mp h))
  let ys := xs.map (fun (u,w) => (Corner.cap he u,guardedValue s he w))
  have hys : ∀ p ∈ ys, ¬ IsUnit p.2 := by
    intro p hp
    simp only [ys, List.mem_map] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact guardedValue_nonunit s he (hK e he heK) ha _ (hn z hz)
  have hc := corner_interleaved_mem_ideal s onto K.carrier K.mul_mem_left K.mul_mem_right
    hK e he ys (Corner.cap he tail) hys (by simpa only [ys, List.length_map] using hcard)
  let z : Corner e := (ys.map (fun p => p.1*p.2)).prod * Corner.cap he tail
  have hz : (z.val : WithOne S) = (t : WithOne S) := by
    simp only [z, ys, List.map_map, Function.comp_def]
    rw [guardedRaw_cap s he ha, ht, ← WithOne.coe_mul, ← WithOne.coe_mul, hends]
  have heq : z.val = t := Option.some.inj hz
  exact heq ▸ hc

end P11.FixedTyping

namespace P11.FixedTyping

variable {S α : Type*} [Semigroup S]

/-- The isolated-letter corollary's local reduction: if every mixed
word containing a has one type k, that type actually belongs to the
minimal ideal. This does not assume that the minimal ideal is a group.
The case with no other letter has no mixed guarded factors. -/
theorem isolated_mixed_mem_minimal (s : PosWord α →ₙ* S) (onto : Function.Surjective s)
    (K : MinimalIdeal S) {a b : α} (hb : b ≠ a) {k : S}
    (h : ∀ w : PosWord α, a ∈ w.val.toList →
      (∃ c ∈ w.val.toList, c ≠ a) → s w = k) :
    k*k=k ∧ k ∈ K.carrier := by
  let w := letter a * letter b
  have ha : a ∈ w.val.toList := by
    change a ∈ [a,b]
    simp
  have hb' : b ∈ w.val.toList := by
    change b ∈ [a,b]
    simp
  have hw := h w ha ⟨b,hb',hb⟩
  have hmem (u : PosWord α) : s (w*u) = k := by
    exact h _ (List.mem_append_left _ ha) ⟨b,List.mem_append_left _ hb',hb⟩
  refine ⟨?_,?_⟩
  · simpa only [map_mul, hw] using hmem w
  · obtain ⟨z,hz⟩ := K.nonempty
    obtain ⟨u,hu⟩ := onto z
    have hk : k*(z*k) = k := calc
      _ = s w * (s u * s w) := by rw [hw, hu]
      _ = s (w*(u*w)) := by rw [map_mul s w (u*w), map_mul s u w]
      _ = k := hmem (u*w)
    exact hk ▸ K.mul_mem_left (K.mul_mem_right hz)

end P11.FixedTyping
