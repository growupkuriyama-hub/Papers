import P11.CFGRetainSeeds
import P11.CFGTwoSentinels

/-! Extract any two chosen sentinel positions and start the
distributional period argument from genuine accepting derivations. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N} [Semigroup S]

theorem allA_power {a : A} {w : List A} (h : AllA a w) :
    ofList w = (FreeMonoid.of a)^w.length := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    have he := h b (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change FreeMonoid.of b * ofList bs = (FreeMonoid.of a)^(bs.length+1)
    rw [he, ht, pow_succ']

namespace SharedSentinels

theorem retained_pair_witnesses {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U T : ℕ}
    (v : SharedSentinels p s K e P U) {a : A} (hp : p.Pure a)
    (ha : s (FreeMonoid.of a) = (e : WithOne S)) (hsub : WordSubst G.lang s)
    (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    {i j : Slot G} (hi : i ∈ v.mark.selected) (hj : j ∈ v.mark.selected)
    (m : Mark G p) (hm : m.selected=[i,j]) :
    ∃ (gap : List (Slot G)) (g : ℕ),
      (m.compile short).layout.middle = [(gap,j)] ∧ g=(Layout.oldGap gap).length ∧
      WitnessedCommute G.lang (FreeMonoid.of a) (ofList v.literal) (g+v.pureLength) ∧
      WordDist G.lang (ofList v.literal * (FreeMonoid.of a)^g * ofList v.literal)
        (ofList v.literal * (FreeMonoid.of a)^(g+v.pureLength)) := by
  let pₘ := m.compile short
  have hanch : pₘ.layout.anchors = [i,j] := (m.compile_selected short).trans hm
  have hhead : pₘ.layout.first = i := (List.cons.inj hanch).1
  have hrest : pₘ.layout.middle.map Prod.snd = [j] := (List.cons.inj hanch).2
  obtain ⟨gap, hl⟩ : ∃ gap, pₘ.layout.middle = [(gap,j)] := by
    cases hl : pₘ.layout.middle with
    | nil => simp [hl] at hrest
    | cons h t =>
      obtain ⟨gap,tail⟩ := h
      simp only [hl,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at hrest
      obtain ⟨rfl,rfl⟩ := hrest
      exact ⟨gap,rfl⟩
  let g := (Layout.oldGap gap).length
  have hpure : AllA a (pₘ.layout.seedWord (fun _ => false) 0) := by
    intro b hb
    apply hp b
    rwa [← m.compile_original short, ← pₘ.replaySeeds_all_old 0, pₘ.replaySeeds_yield]
  have hg : ofList (Layout.oldGap gap) = (FreeMonoid.of a)^g := by
    apply allA_power
    have hgood := (pₘ.layout.seedGap_pure hpure).2.2 (gap,j) (by simp [hl])
    exact hgood
  have hbase (x : Slot G) (hx : x ∈ v.mark.selected) (hx' : x ∈ pₘ.layout.anchors) :
      ofList (x.word false) = (FreeMonoid.of a)^v.pureLength ∧
        ofList (x.word true) = ofList v.literal := by
    obtain ⟨_,hl,hr⟩ := v.same_choices x hx
    have hw : AllA a (x.word false) := by
      rw [hanch] at hx'
      rcases List.mem_cons.mp hx' with hx' | hx'
      · subst x
        rw [← hhead]
        intro b hb
        exact hpure b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))
      · obtain rfl := List.mem_singleton.mp hx'
        intro b hb
        apply hpure b
        simp only [Layout.seedWord,hl,Layout.seedBody,List.append_nil]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb))
    refine ⟨(allA_power hw).trans ?_,?_⟩
    · rw [show (x.word false).length = x.2.before.yield.length from rfl,hl]
    · exact congrArg ofList hr
  obtain ⟨hi₁,hi₂⟩ := hbase i hi (by simp [hanch])
  obtain ⟨hj₁,hj₂⟩ := hbase j hj (by simp [hanch])
  have heL : s (FreeMonoid.of a) * s (ofList v.literal) = s (ofList v.literal) := by
    rw [ha,v.evaluated,← WithOne.coe_mul,v.absorbs_left]
  have heR : s (ofList v.literal) * s (FreeMonoid.of a) = s (ofList v.literal) := by
    rw [ha,v.evaluated,← WithOne.coe_mul,v.absorbs_right]
  have heK : s (ofList v.literal) * s (ofList v.literal) = s (ofList v.literal) := by
    rw [v.evaluated,← WithOne.coe_mul,v.type_idempotent]
  rw [← hhead] at hi₁ hi₂
  exact ⟨gap,g,hl,rfl,pₘ.two_sentinel_identities s hsub c hy _ _ hl hi₁ hj₁ hi₂ hj₂
    hg heL heR heK⟩

theorem pair_witnesses {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U T : ℕ}
    (v : SharedSentinels p s K e P U) {a : A} (hp : p.Pure a)
    (ha : s (FreeMonoid.of a) = (e : WithOne S)) (hsub : WordSubst G.lang s)
    (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    {pre mid post : List (Slot G)} {i j : Slot G}
    (h : v.mark.selected = pre ++ [i] ++ mid ++ [j] ++ post) :
    ∃ (m : Mark G p) (gap : List (Slot G)) (g : ℕ),
      m.selected=[i,j] ∧ (m.compile short).layout.middle = [(gap,j)] ∧
      g=(Layout.oldGap gap).length ∧
      WitnessedCommute G.lang (FreeMonoid.of a) (ofList v.literal) (g+v.pureLength) ∧
      WordDist G.lang (ofList v.literal * (FreeMonoid.of a)^g * ofList v.literal)
        (ofList v.literal * (FreeMonoid.of a)^(g+v.pureLength)) := by
  have hi : i ∈ v.mark.selected := by rw [h]; simp
  have hj : j ∈ v.mark.selected := by rw [h]; simp
  obtain ⟨m,hm⟩ := v.mark.retain_pair h
  obtain ⟨gap,g,hl,hg,hw,hc⟩ :=
    v.retained_pair_witnesses hp ha hsub short c hy hi hj m hm
  exact ⟨m,gap,g,hm,hl,hg,hw,hc⟩

end SharedSentinels
end P11.FixedTyping.BinaryCFG
