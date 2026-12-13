import P11.CFGMarkCompile
import P11.SentinelProduct
import P11.WitnessedPeriods

/-! Connect the neutral-group interval to actual accepted words.
Outside the changed interval the two words have exactly the same
literal prefix, suffix, and still-installed sentinels. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A}

/-- Include the two endpoint seeds, rather than just the gaps. -/
def chain (ω : FreeMonoid A) (gs : List (FreeMonoid A)) : FreeMonoid A :=
  ω * (gs.map (fun g => g*ω)).prod

theorem chain_eq_left (ω : FreeMonoid A) (gs : List (FreeMonoid A)) :
    chain ω gs = (gs.map (fun g => ω*g)).prod * ω := by
  induction gs with
  | nil => simp [chain]
  | cons g gs ih =>
    simp only [chain, List.map_cons, List.prod_cons] at *
    calc
      _ = (ω*g) * (ω * (gs.map (fun g => g*ω)).prod) := by simp only [mul_assoc]
      _ = _ := by rw [ih, ← mul_assoc]

theorem chain_raw {S : Type*} [Semigroup S]
    (s : FreeMonoid A →* WithOne S) {ω : FreeMonoid A} {k : S} (hk : s ω = (k : WithOne S))
    (gs : List (FreeMonoid A)) :
    s (chain ω gs) = anchoredProduct k (gs.map s) := by
  induction gs with
  | nil => simp [chain, anchoredProduct, hk]
  | cons g gs ih =>
    simp only [chain, List.map_cons, List.prod_cons] at ih ⊢
    have he : ω * ((g*ω) * (gs.map (fun g => g*ω)).prod) =
      (ω*g) * (ω * (gs.map (fun g => g*ω)).prod) := by simp only [mul_assoc]
    rw [he, map_mul, map_mul, hk, ih]
    rfl

namespace Layout

def gap (g : List (Slot G) × Slot G) (b : Bool) : FreeMonoid A :=
  FreeMonoid.ofList (gapWord g.1 b)

private theorem ofList_body_uniform (f : ℕ → Bool) (xs : List (List (Slot G) × Slot G)) (i : ℕ)
    (b : Bool) (ω : FreeMonoid A)
    (hf : ∀ j < xs.length, f (i+j) = b)
    (hseed : ∀ x ∈ xs, FreeMonoid.ofList (x.2.word true) = ω) :
    FreeMonoid.ofList (body f true xs i) = (xs.map (fun g => gap g b * ω)).prod := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,p⟩ := x
    have him := hf 0 (by simp)
    simp only [Nat.add_zero] at him
    have hs := hseed (g,p) (by simp)
    have htail : ∀ j < xs.length, f (i+1+j) = b := by
      intro j hj
      have ht := hf (j+1) (by simpa using hj)
      simpa only [show i+1+j = i+(j+1) by omega] using ht
    have hp := ih (i+1) htail (fun q hq => hseed q (List.mem_cons_of_mem _ hq))
    simp only [body, ofList_append, List.map_cons, List.prod_cons, him, hs, hp, gap]

/-- A closed expression for the exterior of a consecutive interval
of gaps. The prefix ends immediately before the left anchoring
seed; the suffix begins immediately after the right anchoring seed. -/
def leftExterior (w : Layout G) (ω : FreeMonoid A)
    (pre : List (List (Slot G) × Slot G)) : FreeMonoid A :=
  FreeMonoid.ofList (gapWord w.front false) * (pre.map (fun g => ω*gap g false)).prod

def rightExterior (w : Layout G) (ω : FreeMonoid A)
    (post : List (List (Slot G) × Slot G)) : FreeMonoid A :=
  (post.map (fun g => gap g false*ω)).prod * FreeMonoid.ofList (gapWord w.back false)

theorem word_split (w : Layout G) (ω : FreeMonoid A)
    (hfirst : FreeMonoid.ofList (w.first.word true) = ω)
    (hseeds : ∀ x ∈ w.middle, FreeMonoid.ofList (x.2.word true) = ω)
    (pre mid post : List (List (Slot G) × Slot G))
    (h : w.middle = pre ++ mid ++ post) (b : Bool) :
    let f := fun j : ℕ => if pre.length+1 ≤ j ∧ j < pre.length+1+mid.length then b else false
    FreeMonoid.ofList (w.word f true 0) =
      w.leftExterior ω pre * chain ω (mid.map (fun g => gap g b)) *
        w.rightExterior ω post := by
  dsimp only
  let f : ℕ → Bool := fun j =>
    if pre.length+1 ≤ j ∧ j < pre.length+1+mid.length then b else false
  change FreeMonoid.ofList (w.word f true 0) = _
  have hmem₁ (x : List (Slot G) × Slot G) (hx : x ∈ pre) : x ∈ w.middle :=
    h ▸ List.mem_append_left _ (List.mem_append_left _ hx)
  have hmem₂ (x : List (Slot G) × Slot G) (hx : x ∈ mid) : x ∈ w.middle :=
    h ▸ List.mem_append_left _ (List.mem_append_right _ hx)
  have hmem₃ (x : List (Slot G) × Slot G) (hx : x ∈ post) : x ∈ w.middle :=
    h ▸ List.mem_append_right _ hx
  have hb₁ (j : ℕ) (hj : j < pre.length) : f (1+j) = false := by
    have hn : ¬(pre.length+1 ≤ 1+j ∧ 1+j < pre.length+1+mid.length) := by omega
    exact if_neg hn
  have hb₂ (j : ℕ) (hj : j < mid.length) : f (1+pre.length+j) = b := by
    have hn : pre.length+1 ≤ 1+pre.length+j ∧
        1+pre.length+j < pre.length+1+mid.length := by omega
    exact if_pos hn
  have hb₃ (j : ℕ) (_ : j < post.length) : f (1+(pre++mid).length+j) = false := by
    have hn : ¬(pre.length+1 ≤ 1+(pre++mid).length+j ∧
        1+(pre++mid).length+j < pre.length+1+mid.length) := by
      simp only [List.length_append]
      omega
    exact if_neg hn
  have hfront : f 0 = false := if_neg (by omega)
  have hback : f (1+(pre++mid++post).length) = false := if_neg (by
    simp only [List.length_append]
    omega)
  have hpre := ofList_body_uniform f pre 1 false ω hb₁ (fun x hx => hseeds x (hmem₁ x hx))
  have hmid := ofList_body_uniform f mid (1+pre.length) b ω hb₂ (fun x hx => hseeds x (hmem₂ x hx))
  have hpost := ofList_body_uniform f post (1+(pre++mid).length) false ω hb₃
    (fun x hx => hseeds x (hmem₃ x hx))
  simp only [word, Nat.zero_add, h, body_append, ofList_append, hfront, hback, hfirst,
    hpre, hmid, hpost, leftExterior, rightExterior]
  have hshift : ω * (pre.map (fun g => gap g false*ω)).prod =
      (pre.map (fun g => ω*gap g false)).prod * ω := by
    simpa only [chain, List.map_map, Function.comp_def] using
      chain_eq_left ω (pre.map (fun g => gap g false))
  calc
    _ = FreeMonoid.ofList (gapWord w.front false) *
        (ω * (pre.map (fun g => gap g false*ω)).prod) *
        (mid.map (fun g => gap g b*ω)).prod *
        ((post.map (fun g => gap g false*ω)).prod *
          FreeMonoid.ofList (gapWord w.back false)) := by simp only [mul_assoc]
    _ = _ := by
      rw [hshift]
      simp only [chain, List.map_map, Function.comp_def, mul_assoc]

end Layout

namespace Plan

variable {X : N}

theorem split_mem_lang (m : Plan G X) {Y : N} (c : ParseContext G X Y)
    (hY : Y ∈ G.initial) (ω : FreeMonoid A)
    (hf : FreeMonoid.ofList (m.layout.first.word true) = ω)
    (hs : ∀ x ∈ m.layout.middle, FreeMonoid.ofList (x.2.word true) = ω)
    (pre mid post : List (List (Slot G) × Slot G))
    (h : m.layout.middle = pre ++ mid ++ post) (b : Bool) :
    (ofList c.prefixWord * m.layout.leftExterior ω pre) *
      chain ω (mid.map (fun x => Layout.gap x b)) *
        (m.layout.rightExterior ω post * ofList c.suffixWord) ∈ G.lang := by
  let f : ℕ → Bool := fun j =>
    if pre.length+1 ≤ j ∧ j < pre.length+1+mid.length then b else false
  have hm := c.plug_mem_lang hY (m.replay f true 0)
  rw [m.replay_yield, Layout.word_split m.layout ω hf hs pre mid post h b] at hm
  simpa only [mul_assoc] using hm

/-- Actual gap replacements chosen by the group argument lie in
one distribution class in the full CFG language. -/
theorem neutral_interval_same_distribution {S : Type*} [Semigroup S] [Finite S]
    (K : MinimalIdeal S) {k : S} (hk : k*k=k) (hK : k ∈ K.carrier)
    (s : FreeMonoid A →* WithOne S) (hsub : WordSubst G.lang s)
    (m : Plan G X) {Y : N} (c : ParseContext G X Y) (hY : Y ∈ G.initial)
    (ω : FreeMonoid A) (ht : s ω = (k : WithOne S))
    (hf : FreeMonoid.ofList (m.layout.first.word true) = ω)
    (hs : ∀ x ∈ m.layout.middle, FreeMonoid.ofList (x.2.word true) = ω)
    (hpure : ∀ x ∈ m.layout.middle,
      Corner.cap hk (s (Layout.gap x false)) = (letI := Corner.monoid k hk; (1 : Corner k)))
    (hl : letI := Corner.monoid k hk; Nat.card (Corner k)ˣ ≤ m.layout.middle.length) :
    ∃ i j, i < j ∧ j ≤ m.layout.middle.length ∧
      let mid := (m.layout.middle.take j).drop i
      WordDist G.lang (chain ω (mid.map (fun x => Layout.gap x false)))
        (chain ω (mid.map (fun x => Layout.gap x true))) := by
  let xs := m.layout.middle
  let values := xs.map (fun x => s (Layout.gap x true))
  obtain ⟨i,j,hij,hj,hv⟩ := K.exists_neutral_anchored_interval hk hK values
    (by simpa only [values, List.length_map] using hl)
  have hj' : j ≤ xs.length := by simpa only [values, List.length_map] using hj
  let pre := xs.take i
  let mid := (xs.take j).drop i
  let post := xs.drop j
  have hsplit : xs = pre ++ mid ++ post := by
    have h₁ : pre ++ mid = xs.take j := by
      simpa only [pre, mid, List.take_take, Nat.min_eq_left hij.le] using
        List.take_append_drop i (xs.take j)
    rw [h₁]
    exact (List.take_append_drop j xs).symm
  refine ⟨i,j,hij,hj',hsub ?_ ⟨ofList c.prefixWord * m.layout.leftExterior ω pre,
    m.layout.rightExterior ω post * ofList c.suffixWord,?_,?_⟩⟩
  · rw [chain_raw s ht, chain_raw s ht]
    have ha : anchoredProduct k ((mid.map (fun x => Layout.gap x false)).map s) =
        (k : WithOne S) := by
      apply anchoredProduct_of_pure hk
      intro x hx
      simp only [List.map_map, Function.comp_def, List.mem_map] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact hpure y (List.mem_of_mem_take (List.mem_of_mem_drop hy))
    rw [ha]
    simpa only [values, ← List.map_take, ← List.map_drop, List.map_map, Function.comp_def, mid] using hv.symm
  · exact m.split_mem_lang c hY ω hf hs pre mid post hsplit false
  · exact m.split_mem_lang c hY ω hf hs pre mid post hsplit true

end Plan

end P11.FixedTyping.BinaryCFG
