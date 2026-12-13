import P11.LocalPeriodSiteRecipes
import P11.MinimumSimultaneousReturns

/-! A chain of actual frames with independently prepared short gaps.
Its tail records those gaps in their physical order. Neither
the derivation nor the choices depend on test-word length. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG BinaryCFG.CutFrontier FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

abbrev Site := FramedSite p Y a copies base

/-- A directed consecutive path, with the recipe for each next site
stored together with a shortenable region directly before it. -/
inductive SitePath (psi : List A) (H : ℕ) :
    Site (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base) →
    Site (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base) → Type _ where
  | nil (v) : SitePath psi H v v
  | cons {v w z : FramedSite p Y a copies base}
    (disjoint : v.hi≤w.lo) (gap : Region p v.hi w.lo)
    (gapBound : (gap.word true).length≤H)
    (anchor : Recipe p w.lo w.hi) (anchorWord : anchor.word=psi)
    (rest : SitePath psi H w z) : SitePath psi H v z

namespace SitePath

variable {psi : List A} {H : ℕ} {v w z : FramedSite p Y a copies base}

def tail : {v w : FramedSite p Y a copies base} → SitePath psi H v w → Bool → Recipe p v.hi w.hi
  | _, _, .nil _, _ => .empty _
  | _, _, .cons _ gap _ site _ rest, b => .add gap b (site.run (rest.tail b))

def len : {v w : FramedSite p Y a copies base} → SitePath psi H v w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ _ _ q => q.len+1

def vertices : {v w : FramedSite p Y a copies base} →
    SitePath psi H v w → List (FramedSite p Y a copies base)
  | _, _, .nil v => [v]
  | v, _, .cons _ _ _ _ _ q => v::q.vertices

theorem first_mem_vertices (q : SitePath psi H v w) : v∈q.vertices := by
  cases q <;> exact List.mem_cons_self

theorem last_mem_vertices (q : SitePath psi H v w) : w∈q.vertices := by
  induction q with
  | nil => exact List.mem_cons_self
  | cons _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The old and new words in a gap are from one true interval.
Selections of disjoint sites need not be contiguous in the original
larger group. -/
theorem exists_from_list {T : ℕ} (short : ShortChoice G T) (alt : Parse G Y)
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (v : FramedSite p Y a copies base) (vs : List (FramedSite p Y a copies base))
    (hdis : (v::vs).Pairwise (fun i j => i.hi≤j.lo))
    (hspell : ∀ i∈v::vs, i.replacement alt=psi)
    (hH : (2*p.height+1)*T≤H) :
    ∃ (w : FramedSite p Y a copies base) (q : SitePath psi H v w),
      q.vertices=v::vs ∧ q.len=vs.length := by
  induction vs generalizing v with
  | nil => exact ⟨v,.nil v,rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨endSite,q,hq,hl⟩ := ih u hdis.tail (fun i hi => hspell i (List.mem_cons_of_mem v hi))
    have hvu := (List.pairwise_cons.mp hdis).1 u List.mem_cons_self
    obtain ⟨gap,_,hg⟩ := Region.exists_short short p hvu (u.aligned_le.trans (u.hi_bounded hb hp))
    obtain ⟨r,hr⟩ := u.replacement_recipe short alt hb hp
    have hψ := hspell u (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨endSite,.cons hvu gap (hg.trans hH) r (hr.trans hψ) q,?_,?_⟩
    · simp only [vertices,hq]
    · simp only [len,hl,List.length_cons]

theorem monotone_hi (q : SitePath psi H v w) : v.hi≤w.hi := by
  induction q with
  | nil => rfl
  | @cons v w z h gap hB r hW s ih =>
    exact h.trans (w.aligned_le.trans ih)

theorem forward (q : SitePath psi H v w) (hne : 0<q.len) : v.hi≤w.lo := by
  induction q with
  | nil => simp [len] at hne
  | @cons v w z hv gap hB r hW s ih =>
    cases s with
    | nil => exact hv
    | cons h _ _ _ _ _ =>
      have hh := ih (Nat.succ_pos _)
      exact hv.trans (w.aligned_le.trans hh)

theorem short_length (q : SitePath psi H v w) :
    (q.tail true).word.length≤q.len*(H+psi.length) := by
  induction q with
  | nil => simp [tail,len,Recipe.word]
  | cons _ g hg u hu qs ih =>
    simp only [tail,Recipe.word,Recipe.word_run,List.length_append,hu,len,Nat.add_mul,Nat.one_mul]
    omega

variable {S : Type*} [Semigroup S]

def types (s : FreeMonoid A →* WithOne S) (k : S) :
    {v w : FramedSite p Y a copies base} → SitePath psi H v w → List (MinimumAnchorSplice.Step S)
  | _, _, .nil _ => []
  | _, _, .cons _ g _ _ _ q => ⟨s (ofList (g.word false)),s (ofList (g.word true)),k⟩ :: q.types s k

theorem types_length (q : SitePath psi H v w) (s : FreeMonoid A →* WithOne S) (k : S) :
    (q.types s k).length=q.len := by
  induction q with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp only [types,List.length_cons,ih,len]

theorem types_anchor (q : SitePath psi H v w) (s : FreeMonoid A →* WithOne S) (k : S)
    (u : MinimumAnchorSplice.Step S) (hu : u∈q.types s k) : u.anchor=k := by
  induction q with
  | nil => cases hu
  | cons _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hu with rfl|hu
    · rfl
    · exact ih hu

theorem tail_type (q : SitePath psi H v w) (s : FreeMonoid A →* WithOne S) (k : S)
    (hk : s (ofList psi)=(k : WithOne S)) (b : Bool) :
    s (ofList (q.tail b).word)=(MinimumAnchorSplice.values (q.types s k) b).prod := by
  induction q with
  | nil => simp [tail,Recipe.word,types,MinimumAnchorSplice.values]
  | cons _ g _ r hr u ih =>
    have hg : s (ofList (g.word b))=(if b then s (ofList (g.word true))
      else s (ofList (g.word false))) := by cases b <;> rfl
    simp only [tail,Recipe.word,Recipe.word_run,ofList_append,map_mul,hr,hk,ih,types,
      MinimumAnchorSplice.values,List.map_cons,List.prod_cons,MinimumAnchorSplice.Step.value]
    rw [hg,←mul_assoc]

/-- Every suffix after i steps is again a physical path, with exactly
the dropped sequence of typed gap operations. -/
theorem drop_path (q : SitePath psi H v w) (s : FreeMonoid A →* WithOne S) (k : S)
    (i : ℕ) (hi : i≤q.len) :
    ∃ (u : FramedSite p Y a copies base) (r : SitePath psi H u w),
      r.types s k=(q.types s k).drop i ∧ r.vertices ⊆ q.vertices := by
  induction q generalizing i with
  | nil u => exact ⟨u,.nil u,by simp [types],fun _ h => h⟩
  | @cons v w z h g hg u hu q ih =>
    cases i with
    | zero => exact ⟨v,.cons h g hg u hu q,rfl,fun _ h => h⟩
    | succ i =>
      obtain ⟨start,t,ht,hsub⟩ := ih i (by simp only [len] at hi; omega)
      exact ⟨start,t,ht,fun _ hx => List.mem_cons_of_mem _ (hsub hx)⟩

/-- Every prefix of a physical path is realized with some actual
ending site. The length agrees with the chosen number of links. -/
theorem take_path (q : SitePath psi H v w) (s : FreeMonoid A →* WithOne S) (k : S)
    (j : ℕ) (hj : j≤q.len) :
    ∃ (u : FramedSite p Y a copies base) (r : SitePath psi H v u),
      r.types s k=(q.types s k).take j ∧ r.vertices ⊆ q.vertices := by
  induction q generalizing j with
  | nil v => exact ⟨v,.nil v,by simp [types],fun _ h => h⟩
  | @cons v w z h g hg u hu q ih =>
    cases j with
    | zero => exact ⟨v,.nil v,rfl,by simp [vertices]⟩
    | succ j =>
      obtain ⟨endSite,t,ht,hsub⟩ := ih j (by simp only [len] at hj; omega)
      refine ⟨endSite,.cons h g hg u hu t,?_,?_⟩
      · simp only [types,List.take_succ_cons,ht]
      · exact List.cons_subset_cons v hsub

theorem slice_path (q : SitePath psi H v w) (s : FreeMonoid A →* WithOne S) (k : S)
    {i j : ℕ} (hij : i<j) (hj : j≤q.len) :
    ∃ (u t : FramedSite p Y a copies base) (r : SitePath psi H u t),
      r.types s k=((q.types s k).take j).drop i ∧ r.len=j-i ∧ r.vertices ⊆ q.vertices := by
  obtain ⟨t,q',ht,hs⟩ := q.take_path s k j hj
  have hlen : q'.len=j := by
    rw [←q'.types_length s k,ht,List.length_take,q.types_length s k,Nat.min_eq_left hj]
  obtain ⟨u,r,hr,hs'⟩ := q'.drop_path s k i (by omega)
  rw [ht] at hr
  exact ⟨u,t,r,hr,by rw [←r.types_length s k,hr,List.length_drop,List.length_take,
    q.types_length s k,Nat.min_eq_left hj],hs'.trans hs⟩

private theorem steady_anchor (q : SitePath psi H v w) (s : FreeMonoid A →* WithOne S)
    (k : S) (i : ℕ) : MinimumAnchorSplice.endAnchor k ((q.types s k).take i)=k := by
  induction q generalizing i with
  | nil => simp [types,MinimumAnchorSplice.endAnchor]
  | cons _ _ _ _ _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- A nonempty short contiguous run whose combined typed factor returns
to the initial anchor, obtained from the simultaneous-return lemma. -/
theorem exists_returning_slice [Finite S] (K : MinimalIdeal S) (k : S) (hk : k∈K.carrier)
    (s : FreeMonoid A →* WithOne S) (q : SitePath psi H v w)
    (hN : (Nat.card K.carrier)^2≤q.len) :
    ∃ (u t : FramedSite p Y a copies base) (r : SitePath psi H u t),
      0<r.len ∧ r.len≤q.len ∧ r.vertices ⊆ q.vertices ∧
      ∀ b, MinimumAnchorSplice.anchored k (r.types s k) b=(k : WithOne S) := by
  obtain ⟨i,j,hij,hj,h⟩ := MinimumAnchorSplice.simultaneous_anchor_returns K hk (q.types s k)
    (fun u hu => (q.types_anchor s k u hu).symm ▸ hk)
    (by rwa [q.types_length s k])
  rw [q.types_length s k] at hj
  obtain ⟨u,t,r,hr,hLen,hs⟩ := q.slice_path s k hij hj
  refine ⟨u,t,r,by omega,by omega,hs,?_⟩
  rw [q.steady_anchor s k i] at h
  rw [hr]
  exact h

end SitePath
end P11.FixedTyping.LocalPeriod
