import P11.LocalPeriodSitePath

/-! The distance code lives in the actual distribution congruence,
not just in the observer. A common accepting context is assembled
from the same original parse for both tested factors. -/

namespace P11.FixedTyping.LocalPeriod.SitePath

open BinaryCFG BinaryCFG.CutFrontier FreeMonoid

variable {N A S : Type*} [Semigroup S] {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ} {v w : FramedSite p Y a copies base}
variable {psi : List A} {H : ℕ}

theorem short_return_factor {T : ℕ} (short : ShortChoice G T)
    (alt : Parse G Y) {pre post : List A} (hb : pre.length=base)
    (hp : p.yield=pre++powerWord a copies++post) (ha : 0<a.length) (env : AcceptingEnvelope G X)
    (q : SitePath psi H v w) (hv : v.replacement alt=psi)
    (hwid : v.hi-v.lo=w.hi-w.lo)
    (s : FreeMonoid A →* WithOne S) (k : S) (hk : s (ofList psi)=(k : WithOne S))
    (hret : MinimumAnchorSplice.anchored k (q.types s k) true=(k : WithOne S)) :
    ∃ u : List A,
      u.length≤psi.length+q.len*(H+psi.length) ∧
      s (ofList u)=s (ofList psi) ∧
      CommonContext G.lang (ofList u) (ofList psi*(ofList a)^((w.lo-v.lo)/a.length)) := by
  have hvl := v.aligned_le
  have hwl := w.aligned_le
  have hspan := q.monotone_hi
  have hwH := w.hi_bounded hb hp
  obtain ⟨left,_,_⟩ := Region.exists_short short p (Nat.zero_le v.lo) (hvl.trans (hspan.trans hwH))
  obtain ⟨right,_,_⟩ := Region.exists_short short p hwH le_rfl
  obtain ⟨r,hr⟩ := v.replacement_recipe short alt hb hp
  obtain ⟨old,hold,_⟩ := Region.exists_short short p hspan hwH
  rw [v.aligned_factor w hb hp ha hspan,show w.hi-v.hi=w.lo-v.lo by omega] at hold
  let t := r.run (q.tail true)
  let b := r.run (.add old false (.empty _))
  have ht : t.word=psi++(q.tail true).word := by simp only [t,Recipe.word_run,hr,hv]
  have he : b.word=psi++powerWord a ((w.lo-v.lo)/a.length) := by
    simp only [b,Recipe.word_run,Recipe.word,hr,hv,hold,List.append_nil]
  refine ⟨t.word,?_,?_,?_⟩
  · rw [ht,List.length_append]
    exact Nat.add_le_add_left q.short_length _
  · rw [ht,ofList_append,map_mul,hk,q.tail_type s k hk true]
    exact hret
  · simpa only [ofList_append,powerWord_ofList] using FramedSite.recipes_share_context
      (.add left false (.empty _)) (.add right false (.empty _)) t b rfl he env

/-- Any sufficiently large prescribed collection of disjoint, equal
width and equal replacement sites contains endpoints furnishing a
short distance code. Both membership of the endpoints and their
positive physical ordering are carried through the path slice. -/
theorem exists_short_code [Finite S] (K : MinimalIdeal S) (k : S) (hkK : k∈K.carrier)
    (s : FreeMonoid A →* WithOne S) (hL : WordSubst G.lang s)
    (hk : s (ofList psi)=(k : WithOne S))
    (hLtype : s (ofList a)*s (ofList psi)=s (ofList psi))
    (hRtype : s (ofList psi)*s (ofList a)=s (ofList psi))
    {T : ℕ} (short : ShortChoice G T) (alt : Parse G Y)
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (ha : 0<a.length) (env : AcceptingEnvelope G X)
    (q : SitePath psi H v w) (hN : (Nat.card K.carrier)^2≤q.len)
    (hψ : ∀ u∈q.vertices, u.replacement alt=psi)
    (hWidth : ∀ u∈q.vertices, ∀ t∈q.vertices, u.hi-u.lo=t.hi-t.lo)
    (g : ℕ) :
    ∃ u∈q.vertices, ∃ t∈q.vertices, u.hi≤t.lo ∧ ∃ code : List A,
      0<code.length ∧ code.length≤psi.length+q.len*(H+psi.length)+g*a.length ∧
      WordDist G.lang (ofList code)
        ((ofList a)^((t.lo-u.lo)/a.length)*(ofList psi*(ofList a)^g)) := by
  obtain ⟨u,t,r,hr,hrLen,hs,hret⟩ := q.exists_returning_slice K k hkK s hN
  have hu := hs r.first_mem_vertices
  have ht := hs r.last_mem_vertices
  have hdis := r.forward hr
  have hw := hWidth u hu t ht
  obtain ⟨c,hc,htype,hcc⟩ := r.short_return_factor short alt hb hp ha env (hψ u hu)
    hw s k hk (hret true)
  have hOne := FramedSite.single_installations_share_context u t alt hb hp env ha hdis hw
    (hψ u hu) (hψ t ht)
  simp only [powerWord_ofList] at hOne
  have hcom := padded_commutation hL hLtype hRtype hOne g
  have hPos : 0<c.length := by
    refine List.length_pos_iff.mpr ?_
    intro hz
    rw [hz,ofList_nil,map_one,hk] at htype
    exact WithOne.one_ne_coe htype
  refine ⟨u,hu,t,ht,hdis,c++powerWord a g,?_,?_,?_⟩
  · simp only [List.length_append]
    omega
  · rw [List.length_append,powerWord_length]
    exact Nat.add_le_add_right (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrLen) _)) _
  · simpa only [ofList_append,powerWord_ofList] using code_of_neutral_return hL hRtype htype hcc hcom

end P11.FixedTyping.LocalPeriod.SitePath
