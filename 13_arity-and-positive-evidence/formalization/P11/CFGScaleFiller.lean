import P11.CFGScaleCodes
import P11.SentinelScaleSchedule

/-! The codes used for the padding and the canonical acceptance
window use the *same* actual minimum distance. With a fixed target
value, every permutation of the selected code indices is accepted
with one common literal filler and one common exterior. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N} [Semigroup S]

namespace SharedSentinels

variable {p : Parse G X} {s : PosWord A →ₙ* S}
variable {K : MinimalIdeal S} {e : S} {P U : ℕ}

noncomputable def uniformCodeLength (v : SharedSentinels p (extendTyping s) K e P U) (T d₀ : ℕ) : ℕ :=
  (v.anchorGroupSize+2)*v.literal.length + (v.anchorGroupSize+1)*(2*p.height*T) + (d₀-v.pureLength)

theorem exists_filled_permutations [Finite S]
    (v : SharedSentinels p (extendTyping s) K e P U)
    {a : A} (hp : p.Pure a) (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S))
    (hsub : PositiveWordSubst G.lang s) {T : ℕ} (short : ShortChoice G T)
    (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    (w : CanonicalWindow G.lang (FreeMonoid.of a) (ofList v.literal) p.yield.length v.pureLength P
      (distanceGcd (distances v.starts)) (c.prefixWord.length+c.suffixWord.length))
    (hm : w.leastDistance ∈ distances v.starts)
    (hmin : ∀ D ∈ distances v.starts, w.leastDistance≤D)
    {B J : ℕ} (hB : 0<B) (hJ : p.yield.length≤B^J)
    (hgood : ∃ i, i<J ∧ Grid.Good B v.anchorGroupSize v.starts.toFinset i)
    (sel : List (CodePiece (FreeMonoid A)))
    (hsel : ∀ q ∈ sel,
      q.Valid G.lang (FreeMonoid.of a) (ofList v.literal*(FreeMonoid.of a)^(w.leastDistance-v.pureLength))
        (distanceGcd (distances v.starts)) w.leastDistance)
    (hc : CodePiece.hasCode sel=true)
    (hW : CodePiece.total sel≤w.value) :
    let bad := Grid.badCount B v.anchorGroupSize v.starts.toFinset J
    ∃ fixed : List (CodePiece (FreeMonoid A)),
      (∀ q ∈ fixed, q.Valid G.lang (FreeMonoid.of a)
        (ofList v.literal*(FreeMonoid.of a)^(w.leastDistance-v.pureLength))
        (distanceGcd (distances v.starts)) w.leastDistance) ∧
      CodePiece.total fixed=w.value-CodePiece.total sel ∧
      (CodePiece.product fixed).length≤
        J*(B^(bad+2)+w.leastDistance)*v.uniformCodeLength T w.leastDistance +
            (B^(bad+1)+w.leastDistance) ∧
      ∀ qs : List (CodePiece (FreeMonoid A)), qs.Perm sel →
        w.leftWord*(CodePiece.product (qs++fixed))*w.rightWord ∈ G.lang := by
  let d := distanceGcd (distances v.starts)
  let a₀ := FreeMonoid.of a
  let z := ofList v.literal*a₀^(w.leastDistance-v.pureLength)
  let R := w.value-CodePiece.total sel
  let bad := Grid.badCount B v.anchorGroupSize v.starts.toFinset J
  have hR : R≤B^J := (Nat.sub_le ..).trans (w.value_le.trans hJ)
  obtain ⟨d₀,hm₀,_,_,hb,hall,_,hcomm,hgap,_⟩ :=
    v.spacing_witnesses hp ha (wordSubst_extendTyping hsub) short c hy
  have he : d₀=w.leastDistance := le_antisymm (hall _ hm).1 (hmin d₀ hm₀)
  subst d₀
  have totalDiv (ps : List (CodePiece (FreeMonoid A)))
      (hp : ∀ q ∈ ps, d ∣ q.value) : d ∣ CodePiece.total ps := by
    induction ps with
    | nil => exact dvd_zero _
    | cons q qs ih =>
      exact Nat.dvd_add (hp q (by simp)) (ih (fun p hq => hp p (List.mem_cons_of_mem _ hq)))
  have htotal : d ∣ CodePiece.total sel := totalDiv sel (fun q hq => (hsel q hq).1)
  have hdR : d ∣ R := Nat.dvd_sub w.value_multiple htotal
  have hcodes (i) (_ : i<J) (hg : Grid.Good B v.anchorGroupSize v.starts.toFinset i) :
      ∃ q : CodePiece (FreeMonoid A), q.Valid G.lang a₀ z d w.leastDistance ∧
        B^i+w.leastDistance≤q.value ∧ q.value<B^(i+1)+w.leastDistance ∧
          q.word.length≤v.uniformCodeLength T w.leastDistance := by
    obtain ⟨q,_,hv,hl,hu,_,hlen⟩ := v.exists_scale_code hp ha hsub short c hy hb
      hmin w.divides_distance hcomm.1 hgap hB hg
    exact ⟨q,hv,hl,hu,hlen⟩
  obtain ⟨fixed,hv,hvalid,hlen⟩ :=
    Grid.exists_grid_filler v.starts.toFinset hB hgood hR hdR hcodes
  have hlen' : (CodePiece.product fixed).length≤
      J*(B^(bad+2)+w.leastDistance)*v.uniformCodeLength T w.leastDistance+
        (B^(bad+1)+w.leastDistance) := by
    simpa only [a₀,FreeMonoid.length_of,Nat.one_mul] using hlen
  refine ⟨fixed,hvalid,hv,hlen',?_⟩
  intro qs hperm
  have hh (p : CodePiece (FreeMonoid A)) (hp : p ∈ sel++fixed) :
      p.Valid G.lang a₀ z d w.leastDistance :=
    (List.mem_append.mp hp).elim (hsel p) (hvalid p)
  have hval : CodePiece.total (sel++fixed)=w.value := by
    rw [CodePiece.total_append,hv]; dsimp only [R]; omega
  have hcode : CodePiece.hasCode (sel++fixed)=true := by
    simp only [CodePiece.hasCode,List.any_append]
    change (CodePiece.hasCode sel || CodePiece.hasCode fixed) = true
    rw [hc]
    rfl
  exact CodePiece.permutations_accepted w.commutes w.collapses w.divides_distance hh hval hcode
    (hperm.append_right fixed) w.accepted

end SharedSentinels
end P11.FixedTyping.BinaryCFG
