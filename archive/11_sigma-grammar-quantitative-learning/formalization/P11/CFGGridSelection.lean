import P11.CFGCanonicalWindow
import P11.SentinelGrid

/-! Pull an occupied scale back to an actual marked derivation.
Absolute coordinates, original parse, and the selected alternatives
are all preserved on restricting to the desired starts. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

namespace Mark

def keepPositions (f : ℕ → Bool) : {X : N} → {p : Parse G X} → Mark G p → ℕ → Option (Mark G p)
  | _, _, .atRoot p z, i => if f i then some (.atRoot p z) else none
  | _, _, .unit m, i => (keepPositions f m i).map .unit
  | _, _, .left m, i => (keepPositions f m i).map .left
  | _, _, .right (p := p) m, i => (keepPositions f m (i+p.yield.length)).map .right
  | _, _, .both (p := p) m n, i =>
    match keepPositions f m i, keepPositions f n (i+p.yield.length) with
    | none, none => none
    | some u, none => some (.left u)
    | none, some v => some (.right v)
    | some u, some v => some (.both u v)

theorem locations_keepPositions {p : Parse G X} (m : Mark G p) (f : ℕ → Bool) (i : ℕ) :
    ((m.keepPositions f i).map (fun z => z.locations i)).getD [] =
      (m.locations i).filter (fun z => f z.1) := by
  induction m generalizing i with
  | atRoot p z => cases hf : f i <;> simp [keepPositions,locations,hf]
  | unit m ih =>
    cases h : keepPositions f m i <;> simpa [keepPositions,locations,h] using ih i
  | left m ih =>
    cases h : keepPositions f m i <;> simpa [keepPositions,locations,h] using ih i
  | @right X Y Z h p q m ih =>
    cases hh : keepPositions f m (i+p.yield.length) <;>
      simpa [keepPositions,locations,hh] using ih (i+p.yield.length)
  | @both X Y Z h p q m n ih₁ ih₂ =>
    cases h₁ : keepPositions f m i <;> cases h₂ : keepPositions f n (i+p.yield.length) <;>
      simpa [keepPositions,locations,h₁,h₂] using
        congrArg₂ List.append (ih₁ i) (ih₂ (i+p.yield.length))

theorem locate_subset {p : Parse G X} (m : Mark G p) {t : Finset ℕ}
    (ht : t ⊆ ((m.locations 0).map Prod.fst).toFinset) (hn : t.Nonempty) :
    ∃ m' : Mark G p, m'.locations 0 = (m.locations 0).filter (fun z => decide (z.1 ∈ t)) ∧
      ((m'.locations 0).map Prod.fst).toFinset=t ∧ m'.selected.length=t.card := by
  let f : ℕ → Bool := fun n => decide (n ∈ t)
  have hh := m.locations_keepPositions f 0
  cases he : m.keepPositions f 0 with
  | none =>
    obtain ⟨n,hn⟩ := hn
    have hm := List.mem_toFinset.mp (ht hn)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    have hz : x ∈ (m.locations 0).filter (fun z => f z.1) :=
      List.mem_filter.mpr ⟨hx,decide_eq_true hn⟩
    simp only [he,Option.map_none,Option.getD_none] at hh
    rw [← hh] at hz
    simp at hz
  | some m' =>
    simp only [he,Option.map_some,Option.getD_some] at hh
    change m'.locations 0 = (m.locations 0).filter (fun z => f z.1) at hh
    have hc : ((m'.locations 0).map Prod.fst).toFinset=t := by
      ext x
      rw [List.mem_toFinset,hh,List.mem_map]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hz).2
      · intro hx
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (ht hx))
        exact ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true hx⟩,rfl⟩
    have hnodup : ((m'.locations 0).map Prod.fst).Nodup :=
      (m'.locations_strict 0).imp (fun h => Nat.ne_of_lt h)
    refine ⟨m',hh,hc,?_⟩
    rw [← m'.locations_length 0, ← hc,List.toFinset_card_of_nodup hnodup,List.length_map]

end Mark

namespace SharedSentinels

variable {S : Type*} [Semigroup S] {p : Parse G X} {s : FreeMonoid A →* WithOne S}
variable {K : MinimalIdeal S} {e : S} {P U : ℕ}

theorem starts_card (v : SharedSentinels p s K e P U) :
    v.starts.toFinset.card=v.mark.selected.length := by
  have hn : v.starts.Nodup := (v.mark.locations_strict 0).imp Nat.ne_of_lt
  rw [List.toFinset_card_of_nodup hn,v.starts_length]

/-- Every good scale yields h+2 actual marked occurrences in the
same derivation, with all positive distances in that scale band. -/
theorem good_mark_subset (v : SharedSentinels p s K e P U)
    {B h i : ℕ} (hB : 0<B) (hg : Grid.Good B h v.starts.toFinset i) :
    ∃ m : Mark G p, m.selected.length=h+2 ∧
      (∀ z ∈ m.locations 0, z ∈ v.mark.locations 0) ∧
      (∀ D ∈ distances ((m.locations 0).map Prod.fst), B^i≤D ∧ D<B^(i+1)) := by
  obtain ⟨t,ht,hlen,hgap⟩ := Grid.good_separated_starts hB hg
  have ht₀ : t.Nonempty := Finset.card_pos.mp (by rw [hlen]; omega)
  obtain ⟨m,hm,hset,hc⟩ := v.mark.locate_subset ht ht₀
  refine ⟨m,hc.trans hlen,?_ ,?_⟩
  · intro z hz
    rw [hm] at hz
    exact (List.mem_filter.mp hz).1
  · intro D hD
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hD
    have he := orderedPairs_rel (m.locations_strict 0) hxy
    obtain ⟨pre,mid,post,h⟩ := mem_orderedPairs.mp hxy
    have hx : x ∈ t := by rw [← hset,List.mem_toFinset,h]; simp
    have hy : y ∈ t := by rw [← hset,List.mem_toFinset,h]; simp
    exact hgap x hx y hy he

/-- Apply the occupancy count to the actual distinct sentinel
starts with the density of the pure-best parse. -/
theorem bad_level_bound (v : SharedSentinels p s K e P U) (h J : ℕ) :
    let B := 4*(h+2)
    p.yield.length≤B^J → B^J≤B*p.yield.length → 2^(Grid.badCount B h v.starts.toFinset J)≤B*P := by
  dsimp only
  let B := 4*(h+2)
  intro htop hcover
  have hn : 0<v.starts.toFinset.card := by rw [v.starts_card]; have h := v.at_least_three; omega
  have hden : p.yield.length≤v.starts.toFinset.card*P := by rw [v.starts_card]; exact v.dense
  exact Grid.dense_bad_level_bound h v.starts.toFinset J _ P hn hden
    (fun x hx => (v.starts_lt x (List.mem_toFinset.mp hx)).trans_le htop) hcover

end SharedSentinels
end P11.FixedTyping.BinaryCFG
