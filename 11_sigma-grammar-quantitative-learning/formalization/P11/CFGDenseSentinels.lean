import P11.CFGSeedConstruction

/-! Conclude the dense same-label sentinel step from the size of a
pure-best derivation. Selection is by actual disjoint occurrences.
We reuse a single derivation across the same label, so we need not
choose a globally consistent shape for pure-best derivations. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X : N} [Semigroup S]

theorem some_label_dense [Fintype N] [DecidableEq N] [Nonempty N] (xs : List N)
    (hp : 0 < xs.length) : ∃ Y : N, 0 < xs.count Y ∧ xs.length ≤ xs.count Y * Fintype.card N := by
  let n := Fintype.card N
  have hn : 0 < n := Fintype.card_pos
  let r := (xs.length-1)/n
  have hd := Nat.div_mul_le_self (xs.length-1) n
  have hmod := Nat.mod_lt (xs.length-1) hn
  have he := Nat.mod_add_div (xs.length-1) n
  have ht : r*n < xs.length := by simpa only [r] using (show ((xs.length-1)/n)*n < xs.length by omega)
  obtain ⟨Y,hY⟩ := some_label_repeated xs (r+1) (by
    change (r+1-1)*n < xs.length
    simpa using ht)
  have hu : xs.length ≤ (r+1)*n := by
    rw [Nat.add_mul,Nat.one_mul]
    simp only [r]
    rw [Nat.mul_comm ((xs.length-1)/n) n]
    omega
  exact ⟨Y, (Nat.succ_pos r).trans_le hY, hu.trans (Nat.mul_le_mul_right _ hY)⟩

namespace Mark

/-- Restrict a given antichain to selected labels without promoting
the other occurrences to new selected nodes. -/
def keep (test : N → Bool) : {X : N} → {p : Parse G X} → Mark G p → Option (Mark G p)
  | X, _, .atRoot p z => if test X then some (.atRoot p z) else none
  | _, _, .unit m => (keep test m).map .unit
  | _, _, .left m => (keep test m).map .left
  | _, _, .right m => (keep test m).map .right
  | _, _, .both m n =>
    match keep test m, keep test n with
    | none, none => none
    | some u, none => some (.left u)
    | none, some v => some (.right v)
    | some u, some v => some (.both u v)

theorem selected_keep {p : Parse G X} (m : Mark G p) (test : N → Bool) :
    ((m.keep test).map selected).getD [] = m.selected.filter (fun v => test v.1) := by
  induction m with
  | @atRoot X p z =>
    cases h : test X <;> simp [keep,selected,h]
  | unit m ih =>
    cases h : keep test m <;> simpa [keep,selected,h] using ih
  | left m ih =>
    cases h : keep test m <;> simpa [keep,selected,h] using ih
  | right m ih =>
    cases h : keep test m <;> simpa [keep,selected,h] using ih
  | both m n ih₁ ih₂ =>
    cases h₁ : keep test m <;> cases h₂ : keep test n <;>
      simpa [keep,selected,h₁,h₂] using congrArg₂ List.append ih₁ ih₂

theorem keep_label_choice [DecidableEq N] {p : Parse G X} (m : Mark G p) (Y : N)
    (hy : 0 < (m.selected.map Sigma.fst).count Y) :
    ∃ m' : Mark G p,
      m'.selected = m.selected.filter (fun v => decide (v.1=Y)) ∧
      m'.selected.length = (m.selected.map Sigma.fst).count Y := by
  let f : N → Bool := fun Z => decide (Z=Y)
  have hc : (m.selected.filter (fun v => f v.1)).length =
      (m.selected.map Sigma.fst).count Y := by
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    congr 1
  have h := m.selected_keep f
  cases hh : m.keep f with
  | none =>
    rw [hh] at h
    have hh' : 0 = (m.selected.map Sigma.fst).count Y := by
      rw [← hc,← h]
      rfl
    omega
  | some n =>
    rw [hh] at h
    have h' : n.selected = m.selected.filter (fun v => f v.1) := h
    exact ⟨n,h',by rw [h',hc]⟩

end Mark

structure SharedSentinels (p : Parse G X) (s : FreeMonoid A →* WithOne S)
    (K : MinimalIdeal S) (e : S) (P U : ℕ) where
  mark : Mark G p
  label : N
  literal : List A
  pureLength : ℕ
  type : S
  type_minimal : type ∈ K.carrier
  type_idempotent : type*type=type
  absorbs_left : e*type=type
  absorbs_right : type*e=type
  evaluated : s (ofList literal) = (type : WithOne S)
  length_bound : literal.length ≤ 2*U
  dense : p.yield.length ≤ mark.selected.length*P
  at_least_three : 3 ≤ mark.selected.length
  same_choices : ∀ u ∈ mark.selected, u.1=label ∧
    u.2.before.yield.length=pureLength ∧ u.2.after.yield=literal

namespace Parse

/-- The dense shared-sentinel conclusion with explicit constants.
No equality of the shapes of two pure parses of the same label is
assumed: only their length and the grammar rule at the replacement
site matter. -/
theorem exists_dense_shared_sentinels [Fintype N] [DecidableEq N]
    (s : FreeMonoid A →* WithOne S) (K : MinimalIdeal S)
    {a : A} {e : S} (ha : s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    {q T : ℕ} (hT : 1 ≤ T) (short : ShortChoice G T) (guard : GuardHypothesis s K a q)
    {r : ℕ} (hr : 0 < r)
    (hi : ∀ y : S, (y : WithOne S)^r * (y : WithOne S)^r = (y : WithOne S)^r)
    (p : Parse G X) (hp : p.PureBest a) :
    let N₀ := Fintype.card N
    let U := ((r-1)*N₀+1)*(N₀+2)*((2*q+1)*(N₀+2)*T)
    let P := N₀*(N₀+2)*U
    2*P < p.yield.length → Nonempty (SharedSentinels p s K e P U) := by
  dsimp only
  let N₀ := Fintype.card N
  let threshold := (r-1)*N₀+1
  let U := threshold*(N₀+2)*((2*q+1)*(N₀+2)*T)
  let P := N₀*(N₀+2)*U
  intro hbig
  change 2*P < p.yield.length at hbig
  letI : Nonempty N := ⟨X⟩
  have hN : 0 < N₀ := Fintype.card_pos
  have hU : 0 < U := Nat.mul_pos (Nat.mul_pos (by dsimp [threshold]; omega) (by omega))
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  let lev : MarkTest G := fun {_} z => nextLayer (nextLayer (baseLayer T) (2*q+1)) threshold z
  have hz : ∀ {Y : N} (z : Parse G Y), z.PureBest a → z.seedCount lev=0 → z.yield.length≤U := by
    intro Y z hz hzero
    exact no_super_layer_bound hT (by omega)
      (show 1 ≤ threshold by dsimp [threshold]; omega) z hz hzero
  have hpos : 0 < p.seedCount lev := by
    by_contra! h
    have hlen := hz p hp (by omega)
    have hle : U ≤ P := by
      have hn : 1 ≤ N₀*(N₀+2) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hN.ne' (by omega))
      exact Nat.le_trans (by simp) (Nat.mul_le_mul_right U hn)
    omega
  obtain ⟨m,hm,hmarks⟩ := p.exists_minimal_marks lev hpos
  let xs := m.selected.map Sigma.fst
  have hx : 0 < xs.length := by simpa only [xs,List.length_map,hm] using hpos
  obtain ⟨Y,hY,hden⟩ := some_label_dense xs hx
  obtain ⟨⟨Z,u⟩,hu,heq⟩ := List.mem_map.mp (List.count_pos_iff.mp hY)
  change Z=Y at heq
  subst Z
  have huBest := m.selected_before_best hp ⟨Y,u⟩ hu
  obtain ⟨huFlag,huMin⟩ := hmarks ⟨Y,u⟩ hu
  have huThreshold : threshold ≤ u.before.seedCount (nextLayer (baseLayer T) (2*q+1)) :=
    of_decide_eq_true huFlag
  obtain ⟨alt,k,hK,hkk,hL,hR,htype,hlen⟩ :=
    exists_super_seed s K ha he hT short guard hr hi u.before huBest huThreshold
  obtain ⟨m',hsel,hcnt⟩ := m.keep_label_choice Y hY
  let repl : {Z : N} → Parse G Z → Parse G Z :=
    fun {Z} z => if h : Z=Y then h.symm ▸ alt else z
  let out := m'.candidates repl
  have hOut : out.selected.length = xs.count Y := by
    simpa only [out,m'.selected_candidates,List.length_map] using hcnt
  have hden' : p.yield.length ≤ out.selected.length*P := by
    have hseed := seedCount_density lev hU (fun z => hz z) p hp hpos
    have hheight : p.height ≤ N₀ := hp.height_le_card
    have hl : p.seedCount lev ≤ out.selected.length*N₀ := by
      simpa only [xs,List.length_map,hm,hOut] using hden
    exact hseed.trans (by
      change p.seedCount lev*(p.height+2)*U ≤ out.selected.length*(N₀*(N₀+2)*U)
      have ht := Nat.mul_le_mul_right U (Nat.mul_le_mul hl (show p.height+2 ≤ N₀+2 by omega))
      simpa only [Nat.mul_assoc] using ht)
  have hthree : 3 ≤ out.selected.length := by
    by_contra! h
    have ht := Nat.mul_le_mul_right P (show out.selected.length ≤ 2 by omega)
    exact (Nat.not_le_of_gt hbig) (hden'.trans ht)
  have hlen' : alt.yield.length ≤ 2*U :=
    hlen.trans (minimal_seed_length lev hU (fun z => hz z) u.before huBest huMin)
  refine ⟨⟨out,Y,alt.yield,u.before.yield.length,k,hK,hkk,hL,hR,htype,hlen',hden',hthree,?_⟩⟩
  intro v hv
  rw [m'.selected_candidates] at hv
  obtain ⟨⟨Z,z⟩, hz', rfl⟩ := List.mem_map.mp hv
  rw [hsel] at hz'
  obtain ⟨hzold,hzY⟩ := List.mem_filter.mp hz'
  have hZY : Z=Y := of_decide_eq_true hzY
  subst Z
  refine ⟨rfl,Mark.pureBest_same_length z.before u.before (m.selected_before_best hp _ hzold) huBest,?_⟩
  simp [Mark.Slot.useAlt,repl]

end Parse
end P11.FixedTyping.BinaryCFG
