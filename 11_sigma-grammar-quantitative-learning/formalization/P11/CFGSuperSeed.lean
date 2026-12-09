import P11.CFGSeedReplace
import P11.UniformIdempotentPower

/-! Amplify a macro-seed alternative into an idempotent sentinel.
The same syntactic alternative is copied at the chosen label, not
inferred from equality of group coordinates. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N}

private theorem some_label_repeated [Fintype N] [DecidableEq N]
    (xs : List N) (r : ℕ) (h : (r-1)*Fintype.card N < xs.length) :
    ∃ y : N, r ≤ xs.count y := by
  classical
  by_contra! hc
  have hsum := Finset.sum_le_sum (s := xs.toFinset)
    (f := fun y => xs.count y) (g := fun _ => r-1) (fun y _ => show xs.count y ≤ r-1 by have := hc y; omega)
  rw [List.sum_toFinset_count_eq_length,Finset.sum_const, nsmul_eq_mul] at hsum
  have hh := Nat.mul_le_mul_left (r-1) (Finset.card_le_univ xs.toFinset)
  rw [Nat.mul_comm (r-1)] at h
  exact (Nat.not_le_of_gt h) (hsum.trans (by simpa only [Nat.mul_comm] using hh))

namespace Mark

def chooseLabel [DecidableEq N] (Y : N) (p : Parse G Y) : SeedChoice G :=
  fun {Z} _ => if h : Z=Y then some (h.symm ▸ p) else none

theorem hits_chooseLabel [DecidableEq N] {p : Parse G X} (m : Mark G p) (q : Parse G Y) :
    m.hits (chooseLabel Y q) = (m.selected.map Sigma.fst).count Y := by
  rw [hits_eq_countP,List.count_eq_countP,List.countP_map]
  apply congrArg (fun f => m.selected.countP f)
  funext z
  by_cases he : z.1=Y <;> simp [chooseLabel,he]

/-- All pure-best occurrences with the same label have the same
length, even if their derivation structures differ. Thus one
literal alternative chosen at any occurrence can be reinstalled
everywhere with no increase in length. -/
theorem pureBest_same_length {a : A} (p q : Parse G Y) (hp : p.PureBest a) (hq : q.PureBest a) :
    p.yield.length = q.yield.length :=
  le_antisymm (hp.shortest q hq.pure) (hq.shortest p hp.pure)

theorem chooseLabel_length [DecidableEq N] {p : Parse G X}
    (m : Mark G p) {a : A} (hp : p.PureBest a) (old new : Parse G Y)
    (ho : old.PureBest a) (hn : new.yield.length ≤ old.yield.length) (r : ℕ) :
    (m.replaceFirst (chooseLabel Y new) r).yield.length ≤ p.yield.length := by
  apply replaceFirst_length
  rintro ⟨Z,z⟩ hz t ht
  have hb := m.selected_before_best hp _ hz
  by_cases h : Z=Y
  · subst Z
    change chooseLabel Y new z.before = some t at ht
    simp [chooseLabel] at ht
    subst t
    exact hn.trans_eq (pureBest_same_length old z.before ho hb)
  · simp [chooseLabel,h] at ht

/-- If each marked macro occurrence admits a short alternative
with an ideal type absorbed on both sides by e, an r-fold repeated
label suffices to build an idempotent sentinel at the root.
Only one of those alternatives is chosen and copied. -/
theorem exists_amplified_seed [Fintype N] [DecidableEq N]
    {S : Type*} [Semigroup S] (K : MinimalIdeal S)
    {p : Parse G X} (m : Mark G p) {a : A} (hp : p.PureBest a)
    (s : FreeMonoid A →* WithOne S) (e : S) (ha : s (FreeMonoid.of a) = (e : WithOne S))
    (he : e*e=e) (r : ℕ) (hr : 0 < r)
    (hidem : ∀ x : S, (x : WithOne S)^r * (x : WithOne S)^r = (x : WithOne S)^r)
    (hmany : (r-1)*Fintype.card N < m.selected.length)
    (halts : ∀ v ∈ m.selected, ∃ q : Parse G v.1, ∃ k ∈ K.carrier,
      s (ofList q.yield) = (k : WithOne S) ∧ e*k=k ∧ k*e=k ∧
        q.yield.length ≤ v.2.before.yield.length) :
    ∃ q : Parse G X, ∃ k ∈ K.carrier, k*k=k ∧ e*k=k ∧ k*e=k ∧
      s (ofList q.yield) = (k : WithOne S) ∧ q.yield.length ≤ p.yield.length := by
  let xs := m.selected.map Sigma.fst
  have hs : (r-1)*Fintype.card N < xs.length := by simpa only [xs,List.length_map] using hmany
  obtain ⟨Y,hY⟩ := some_label_repeated xs r hs
  obtain ⟨⟨Z,v⟩, hv, heq⟩ := List.mem_map.mp (List.count_pos_iff.mp (hr.trans_le hY))
  change Z=Y at heq
  subst Z
  obtain ⟨alt,k,hk,ht,hL,hR,hlen⟩ := halts _ hv
  let f : SeedChoice G := fun {_} x => chooseLabel Y alt x
  have hcount : r ≤ m.hits f := by
    rw [show m.hits f = xs.count Y from hits_chooseLabel m alt]
    exact hY
  have half : ∀ {Z} (x y : Parse G Z), f x = some y → s (ofList y.yield) = (k : WithOne S) := by
    intro Z x y hh
    by_cases he : Z=Y
    · subst Z
      simp [f,chooseLabel] at hh
      subst y
      exact ht
    · simp [f,chooseLabel,he] at hh
  have htype := m.replaceFirst_type f s ha
    (show (e : WithOne S)*(e : WithOne S)=e by rw [← WithOne.coe_mul,he])
    (show (e : WithOne S)*(k : WithOne S)=k by rw [← WithOne.coe_mul,hL])
    (show (k : WithOne S)*(e : WithOne S)=k by rw [← WithOne.coe_mul,hR])
    (fun x y h => half x y h) hp.pure r
  rw [Nat.min_eq_left hcount,installedType,if_neg hr.ne'] at htype
  obtain ⟨z,hz,hpow⟩ := K.pos_pow_mem_coe hk hr
  have hzid : z*z=z := Option.some.inj (by
    have h := hidem k
    rw [hpow,← WithOne.coe_mul] at h
    exact h)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hzL : e*z=z := Option.some.inj (by
    change (↑(e*z) : WithOne S) = ↑z
    rw [WithOne.coe_mul,← hpow,pow_succ',← mul_assoc,← WithOne.coe_mul,hL])
  have hzR : z*e=z := Option.some.inj (by
    change (↑(z*e) : WithOne S) = ↑z
    rw [WithOne.coe_mul,← hpow,pow_succ,mul_assoc,← WithOne.coe_mul,hR])
  exact ⟨m.replaceFirst f _,z,hz,hzid,hzL,hzR,htype.trans hpow,
    m.chooseLabel_length hp v.before alt (m.selected_before_best hp _ hv) hlen _⟩

end Mark
end P11.FixedTyping.BinaryCFG
