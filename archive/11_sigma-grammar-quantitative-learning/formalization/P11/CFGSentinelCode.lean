import P11.CFGNeutralInterval
import P11.PositiveTyping

/-! Produce an actual short code from a marked parse, with its
distribution equivalence and precise dependence on the number of
shortened gaps. Seed density and the occupied-scale construction are
separate from this local result. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A}

theorem chain_cons (ω u : FreeMonoid A) (gs : List (FreeMonoid A)) :
    chain ω (u::gs) = (ω*u) * chain ω gs := by
  simp only [chain, List.map_cons, List.prod_cons, mul_assoc]

theorem chain_length_bound (ω : FreeMonoid A) (gs : List (FreeMonoid A)) (B : ℕ)
    (h : ∀ x ∈ gs, x.length ≤ B) :
    (chain ω gs).length ≤ (gs.length+1)*ω.length + gs.length*B := by
  induction gs with
  | nil => simp [chain]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [Nat.add_mul, Nat.one_mul] at ht
    simp only [chain_cons, length_mul, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Collapse each pure gap. The exponent records the sum of the
original start-to-start distances, never the length of the shortened
literal code. -/
theorem chain_pure {L : Set (FreeMonoid A)} {a ω : FreeMonoid A} {g d b : ℕ}
    (hcomm : WordDist L (ω*a^d) (a^d*ω))
    (hmin : WordDist L (ω*a^g*ω) (ω*a^(g+b))) (hd : d ∣ g+b)
    (xs : List ℕ) (hx : ∀ x ∈ xs, g ≤ x ∧ d ∣ x-g) :
    WordDist L (chain ω (xs.map (fun n => a^n)))
      (a^((xs.map (·+b)).sum)*ω) := by
  induction xs with
  | nil => simpa [chain] using (WordDist.refl (L := L) ω)
  | cons x xs ih =>
    have h := hx x (by simp)
    have hs := WordDist.pure_gap_collapse hcomm hmin hd x h.1 h.2
    rw [show x-g+(g+b) = x+b by omega] at hs
    have hrest := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hc₁ : WordDist L (chain ω ((x::xs).map (fun n => a^n)))
        (a^(x+b)*chain ω (xs.map (fun n => a^n))) := by
      simpa only [chain, List.map_cons, List.prod_cons, mul_assoc] using
        hs.append_right (((xs.map (fun n => a^n)).map (fun p => p*ω)).prod)
    exact hc₁.trans (by
      simpa only [List.map_cons, List.sum_cons, pow_add, mul_assoc] using
        hrest.append_left (a^(x+b)))

private theorem length_power (a : FreeMonoid A) (g : ℕ) : (a^g).length = a.length*g := by
  induction g with
  | zero => simp
  | succ g ih => rw [pow_succ, length_mul, ih, Nat.mul_succ]

private theorem cap_pow_of_absorption {S : Type*} [Semigroup S] {k e : S} (hk : k*k=k)
    (he : k*e=k) (g : ℕ) :
    Corner.cap hk ((e : WithOne S)^g) = (letI := Corner.monoid k hk; (1 : Corner k)) := by
  letI := Corner.monoid k hk
  apply Subtype.ext
  apply Option.some.inj
  change ((Corner.cap hk ((e : WithOne S)^g)).val : WithOne S) = (k : WithOne S)
  rw [Corner.coe_cap]
  have hpower (n : ℕ) : (k : WithOne S) * (e : WithOne S)^n = k := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, ← WithOne.coe_mul, he]
  rw [hpower, ← WithOne.coe_mul, hk]

namespace Mark

/-- The local short-code step of Lemma 7.2, for a retained list of
disjoint selected seed occurrences. Grammar-level acceptance is
proved, not supplied as an assumption for the two alternatives.
The same reaching context is used for both alternatives. -/
theorem exists_short_code {S : Type*} [Semigroup S] [Finite S] {T : ℕ} {X Y : N}
    {p : Parse G X} (m : Mark G p) (short : ShortChoice G T)
    (c : ParseContext G X Y) (hY : Y ∈ G.initial) (K : MinimalIdeal S)
    {k e : S} (hk : k*k=k) (hK : k ∈ K.carrier) (he : k*e=k)
    (s : PosWord A →ₙ* S) (hsub : PositiveWordSubst G.lang s)
    (a ω : FreeMonoid A) (ha : (extendTyping s) a = (e : WithOne S))
    (hω : (extendTyping s) ω = (k : WithOne S))
    (hωpos : 0 < ω.length)
    (hfirst : FreeMonoid.ofList ((m.compile short).layout.first.word true) = ω)
    (hseeds : ∀ x ∈ (m.compile short).layout.middle, FreeMonoid.ofList (x.2.word true) = ω)
    (hl : letI := Corner.monoid k hk; Nat.card (Corner k)ˣ ≤ (m.compile short).layout.middle.length)
    {g d b : ℕ} (hcomm : WordDist G.lang (ω*a^d) (a^d*ω))
    (hmin : WordDist G.lang (ω*a^g*ω) (ω*a^(g+b))) (hd : d ∣ g+b)
    (hp : ∀ x ∈ (m.compile short).layout.middle,
      let n := (Layout.gap x false).length
      Layout.gap x false = a^n ∧ g ≤ n ∧ d ∣ n-g) :
    ∃ (i j : ℕ) (code : FreeMonoid A), i < j ∧ j ≤ (m.compile short).layout.middle.length ∧
      0 < code.length ∧
      code.length ≤ (j-i+1)*ω.length + (j-i)*(2*p.height*T) + a.length*g ∧
      let D := ((((m.compile short).layout.middle.take j).drop i).map
        (fun x => (Layout.gap x false).length + b)).sum
      WordDist G.lang code (a^D*(ω*a^g)) := by
  let M := m.compile short
  have hc : ∀ x ∈ M.layout.middle,
      Corner.cap hk (extendTyping s (Layout.gap x false)) =
        (letI := Corner.monoid k hk; (1 : Corner k)) := by
    intro x hx
    obtain ⟨hx',_,_⟩ := hp x hx
    conv_lhs => rw [hx', map_pow, ha]
    exact cap_pow_of_absorption hk he _
  obtain ⟨i,j,hij,hj,hn⟩ := M.neutral_interval_same_distribution K hk hK (extendTyping s)
    (wordSubst_extendTyping hsub) c hY ω hω hfirst hseeds hc hl
  let mid := (M.layout.middle.take j).drop i
  let after := chain ω (mid.map (fun x => Layout.gap x true))
  let N := mid.map (fun x => (Layout.gap x false).length)
  have hmem : ∀ x ∈ mid, x ∈ M.layout.middle :=
    fun _ h => List.mem_of_mem_take (List.mem_of_mem_drop h)
  have heq : mid.map (fun x => Layout.gap x false) = N.map (fun n => a^n) := by
    simp only [N, List.map_map, Function.comp_def]
    exact List.map_congr_left (fun x hx => (hp x (hmem x hx)).1)
  have hdist : WordDist G.lang after (a^((N.map (·+b)).sum)*ω) := by
    apply WordDist.trans (WordDist.symm hn)
    rw [heq]
    apply chain_pure hcomm hmin hd
    intro n hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact (hp x (hmem x hx)).2
  refine ⟨i,j,after*a^g,hij,hj,?_,?_,?_⟩
  · change 0 < (chain ω _ * a^g).length
    rw [length_mul,chain,length_mul]
    omega
  · have hcount : mid.length = j-i := by
      simp only [mid,List.length_drop,List.length_take,Nat.min_eq_left hj]
    have hlength := chain_length_bound ω (mid.map (fun x => Layout.gap x true))
      (2*p.height*T) (by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
        exact m.gap_short_bound short (hmem v hv))
    rw [List.length_map, hcount] at hlength
    rw [length_mul, length_power]
    exact Nat.add_le_add_right hlength _
  · have ht := hdist.append_right (a^g)
    simpa only [N, List.map_map, Function.comp_def, mul_assoc] using ht

end Mark
end P11.FixedTyping.BinaryCFG
