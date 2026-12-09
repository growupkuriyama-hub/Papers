import P11.CFGInterchangeRecords

/-! Connect the quantitative scale-code construction and its fixed
allowed filler to the actual grammar interchange bound. -/

namespace P11.FixedTyping.BinaryCFG.SharedSentinels

open FreeMonoid P11.FixedTyping.Interchange.Literal

variable {N A S : Type*} [Fintype N] [DecidableEq N]
variable {G : BinaryCFG N A} {X Y : N} [Semigroup S] [Finite S]
variable {p : Parse G X} {s : PosWord A →ₙ* S}
variable {K : MinimalIdeal S} {e : S} {P U : ℕ}

private theorem rendered_length_le {I : Type*} {word : I → List A}
    (xs : List I) (limit : ℕ) (h : ∀ i ∈ xs, (word i).length ≤ limit) :
    (render word xs).length ≤ xs.length*limit := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have ht := ih (fun j hj => h j (by simp [hj]))
    simpa only [render_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,
      Nat.add_comm (xs.length*limit)] using Nat.add_le_add (h i (by simp)) ht

/-- The proof uses the actual occupied-scale codes, not a chosen
family satisfying only their virtual-value intervals. The resulting
bound is in terms of the number of retained levels and explicit size
parameters, prior to eliminating the scales. -/
theorem retained_interchange_bound
    (v : SharedSentinels p (extendTyping s) K e P U)
    {a : A} (hp : p.Pure a) (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S))
    (hsub : PositiveWordSubst G.lang s) {T : ℕ} (short : ShortChoice G T)
    (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    (w : CanonicalWindow G.lang (FreeMonoid.of a) (ofList v.literal) p.yield.length v.pureLength P
      (distanceGcd (distances v.starts)) (c.prefixWord.length+c.suffixWord.length))
    (hm : w.leastDistance ∈ distances v.starts)
    (hmin : ∀ D ∈ distances v.starts, w.leastDistance≤D)
    {B J Λ bit : ℕ} (hB : 8≤B) (hJ : p.yield.length≤B^J)
    (hΛ : 0<Λ) (hcap : Λ≤w.value)
    (hperiod : ∀ q>0, WordDist G.lang (FreeMonoid.of a) ((FreeMonoid.of a)^(1+q)) →
      (∀ t, w.leastDistance≤t → distanceGcd (distances v.starts) ∣ t →
        (w.leftWord*((FreeMonoid.of a)^(t-w.leastDistance)*
          (ofList v.literal*(FreeMonoid.of a)^(w.leastDistance-v.pureLength)))*w.rightWord ∈ G.lang ↔
          Nat.lcm (distanceGcd (distances v.starts)) q ∣ max w.value t - min w.value t)) →
        Λ≤Nat.lcm (distanceGcd (distances v.starts)) q)
    (levels : List ℕ) (hdesc : levels.Pairwise (· > ·)) (hn : 12≤levels.length)
    (hel : ∀ i ∈ levels, i<J ∧ Grid.Good B v.anchorGroupSize v.starts.toFinset i ∧
      i%2=bit ∧ w.leastDistance≤B^i ∧ B^(i+1)+w.leastDistance≤Λ/4) :
    let M := levels.length
    let bad := Grid.badCount B v.anchorGroupSize v.starts.toFinset J
    let bound := v.uniformCodeLength T w.leastDistance
    let filler := J*(B^(bad+2)+w.leastDistance)*bound+(B^(bad+1)+w.leastDistance)
    let lit := w.leftWord.length+w.rightWord.length+M*bound+filler
    2^(M/4) ≤ Fintype.card N*(lit+1)^2*(M*bound+1)^2*(M+1) := by
  classical
  let d := distanceGcd (distances v.starts)
  let g := w.leastDistance-v.pureLength
  let a₀ := FreeMonoid.of a
  let Ω := ofList v.literal
  let z := Ω*a₀^g
  let M := levels.length
  let bad := Grid.badCount B v.anchorGroupSize v.starts.toFinset J
  let bound := v.uniformCodeLength T w.leastDistance
  let filler := J*(B^(bad+2)+w.leastDistance)*bound+(B^(bad+1)+w.leastDistance)
  let lit := w.leftWord.length+w.rightWord.length+M*bound+filler
  change 2^(M/4) ≤ Fintype.card N*(lit+1)^2*(M*bound+1)^2*(M+1)
  have hB' : 0<B := by omega
  obtain ⟨d₀,hm₀,_,_,hb,hall,_,hcomm,hgap,_⟩ :=
    v.spacing_witnesses hp ha (wordSubst_extendTyping hsub) short c hy
  have he : d₀=w.leastDistance := le_antisymm (hall _ hm).1 (hmin d₀ hm₀)
  subst d₀
  have hex (i : ℕ) (hi : i ∈ levels) :
      ∃ q : CodePiece (FreeMonoid A), q.code=true ∧ q.Valid G.lang a₀ z d w.leastDistance ∧
        B^i+w.leastDistance≤q.value ∧ q.value<B^(i+1)+w.leastDistance ∧
          0<q.word.length ∧ q.word.length≤bound :=
    v.exists_scale_code hp ha hsub short c hy hb hmin w.divides_distance hcomm.1 hgap hB' (hel _ hi).2.1
  let choice (i : ℕ) : CodePiece (FreeMonoid A) :=
    if hi : i ∈ levels then (hex i hi).choose else ⟨1,0,false⟩
  have hchosen (i : ℕ) (hi : i ∈ levels) :
      (choice i).code=true ∧ (choice i).Valid G.lang a₀ z d w.leastDistance ∧
        B^i+w.leastDistance≤(choice i).value ∧ (choice i).value<B^(i+1)+w.leastDistance ∧
          0<(choice i).word.length ∧ (choice i).word.length≤bound := by
    simpa only [choice,dif_pos hi] using (hex i hi).choose_spec
  let code (i : Fin M) := choice (levels.get i)
  let xs := List.finRange M
  have hN : xs.Nodup := List.nodup_finRange _
  have hlen : xs.length=M := List.length_finRange
  have hmap : xs.map code=levels.map choice := by
    rw [show xs=List.ofFn id from (List.ofFn_id _).symm,List.map_ofFn,
      ← List.ofFn_get levels,List.map_ofFn]
    rfl
  have hvs : xs.map (weight code)=levels.map (fun i => (choice i).value) := by
    change xs.map (CodePiece.value ∘ code)=_
    rw [← List.map_map,hmap,List.map_map]
    rfl
  have ⟨hsi,hbound⟩ := Grid.parity_values_superincreasing hB hΛ levels (fun i => (choice i).value) hdesc (by
    intro i hi
    have hl := hel i hi
    have hv := hchosen i hi
    exact ⟨hl.2.2.1,hl.2.2.2.1,hv.2.2.1,hv.2.2.2.1,hl.2.2.2.2⟩)
  have hW : (xs.map (weight code)).sum<Λ := hvs ▸ hbound
  have hTot : CodePiece.total (xs.map code) = (xs.map (weight code)).sum := by
    simp only [CodePiece.total,List.map_map]
    rfl
  have hgood : ∃ i, i<J ∧ Grid.Good B v.anchorGroupSize v.starts.toFinset i := by
    have hh : levels ≠ [] := fun he => by simp [he] at hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil levels hh
    exact ⟨i,(hel i hi).1,(hel i hi).2.1⟩
  have hval (q) (hq : q ∈ xs.map code) :
      q.Valid G.lang a₀ z d w.leastDistance := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact (hchosen _ (List.get_mem _ i)).2.1
  have hhas : CodePiece.hasCode (xs.map code)=true := by
    let i : Fin M := ⟨0,by dsimp only [M]; omega⟩
    exact List.any_eq_true.mpr ⟨code i,List.mem_map.mpr ⟨i,by simp [xs],rfl⟩,
      (hchosen _ (List.get_mem _ i)).1⟩
  obtain ⟨fixed,hfixed,hrem,hfbound,_⟩ :=
    v.exists_filled_permutations hp ha hsub short c hy w hm hmin hB' hJ hgood
      (xs.map code) hval hhas (by rw [hTot]; omega)
  have ht : CodePiece.total (xs.map code++fixed)=w.value := by
    rw [CodePiece.total_append,hrem,hTot]
    omega
  have hc (i : Fin M) : (literalWord code i).length≤bound :=
    (hchosen _ (List.get_mem _ i)).2.2.2.2.2
  have hpos (i : Fin M) : 0<(literalWord code i).length :=
    (hchosen _ (List.get_mem _ i)).2.2.2.2.1
  have hcode (i : Fin M) : (code i).code=true := (hchosen _ (List.get_mem _ i)).1
  have hrec := GrammarCut.interchange_bound (code:=code) (w:=w) (fixed:=fixed) xs hN (by rwa [hlen]) hc
    (fun i _ => hpos i) (fun i _ => hcode i)
    (fun i hi => hval _ (List.mem_map.mpr ⟨i,hi,rfl⟩)) hfixed ht (hvs ▸ hsi)
    (by omega) (fun q hq hwd htest => hW.trans_le (hperiod q hq hwd htest))
  rw [hlen] at hrec
  apply hrec.trans
  have hlit : GrammarCut.wordLength code w fixed xs ≤ lit := by
    have hR := rendered_length_le xs bound (fun i _ => hc i)
    rw [hlen] at hR
    have hp' := FreeMonoid.length_mul (CodePiece.product fixed) w.rightWord
    change w.leftWord.length+(render (literalWord code) xs).length+
      (CodePiece.product fixed*w.rightWord).length ≤ _
    change (CodePiece.product fixed).length ≤ filler at hfbound
    dsimp only [lit]
    omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hlit 1) 2)))

end P11.FixedTyping.BinaryCFG.SharedSentinels
