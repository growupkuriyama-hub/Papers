import P11.MinimumAnchorSplice
import P11.AlignedOutsideFibres
import Mathlib.Data.List.Forall2

/-! At the literal word level, pair consecutive long constituents,
protect every second one, and shorten a nonempty interval of the
remaining positions. Fixed material is attached to its preceding
constituent, and hence remains literally unchanged. -/

namespace P11.FixedTyping.MinimumAnchorWords

open FreeMonoid
open AlignedBlocks (liftedIdeal)
open MinimumAnchorSplice (Step values anchored)
variable {A S : Type*} [Semigroup S]

structure Part (A : Type*) where
  old : List A
  short : List A

def Part.pick (p : Part A) (b : Bool) := if b then p.short else p.old

def Permits (p : Part A) (w : List A) : Prop := w=p.old ∨ w=p.short

abbrev Pairing (A : Type*) := Part A × Part A

def slots (xs : List (Pairing A)) : List (Part A) := xs.flatMap (fun t => [t.1,t.2])

def render (xs : List (Pairing A)) (b : Bool) : List (List A) :=
  xs.flatMap (fun t => [t.1.pick b,t.2.old])

theorem pair_partition (xs : List (Part A)) :
    ∃ ps : List (Pairing A), ∃ rest : List (Part A),
      xs=slots ps++rest ∧ rest.length≤1 := by
  match xs with
  | [] => exact ⟨[],[],rfl,by simp⟩
  | [a] => exact ⟨[],[a],rfl,by simp⟩
  | a::b::xs =>
    obtain ⟨ps,r,he,hr⟩ := pair_partition xs
    exact ⟨(a,b)::ps,r,by simp [slots,he],hr⟩

theorem slots_append (xs ys : List (Pairing A)) : slots (xs++ys)=slots xs++slots ys :=
  List.flatMap_append

theorem slots_length (xs : List (Pairing A)) : (slots xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [slots] at ih ⊢; omega

theorem render_rel (xs : List (Pairing A)) (b : Bool) :
    List.Forall₂ Permits (slots xs) (render xs b) := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    exact .cons (by cases b; exact Or.inl rfl; exact Or.inr rfl) (.cons (Or.inl rfl) ih)

theorem render_old (xs : List (Pairing A)) : render xs false=(slots xs).map Part.old := by
  induction xs <;> simp_all [render,slots,Part.pick]

theorem render_short_lt (xs : List (Pairing A)) (hn : xs≠[])
    (hs : ∀ t ∈ xs, t.1.short.length<t.1.old.length) :
    (render xs true).flatten.length < (render xs false).flatten.length := by
  induction xs with
  | nil => exact (hn rfl).elim
  | cons t xs ih =>
    have h := hs t (by simp)
    have hrest : (render xs true).flatten.length≤(render xs false).flatten.length := by
      by_cases he : xs=[]
      · subst xs; exact le_rfl
      · exact (ih he (fun p hp => hs p (List.mem_cons_of_mem _ hp))).le
    change (t.1.short ++ (t.2.old ++ (render xs true).flatten)).length <
      (t.1.old ++ (t.2.old ++ (render xs false).flatten)).length
    simp only [List.length_append]
    omega

def decode (a : S) (m : WithOne S) : S := WithOne.recOneCoe a id m

def step (s : FreeMonoid A →* WithOne S) (a : S) (p : Pairing A) : Step S :=
  ⟨s (ofList p.1.old),s (ofList p.1.short),decode a (s (ofList p.2.old))⟩

theorem step_anchor (K : MinimalIdeal S) (s : FreeMonoid A →* WithOne S) (a : S)
    (p : Pairing A) (hp : liftedIdeal K (s (ofList p.2.old))) :
    (step s a p).anchor ∈ K.carrier ∧
      ((step s a p).anchor : WithOne S)=s (ofList p.2.old) := by
  obtain ⟨k,hk,he⟩ := hp
  constructor
  · simpa [step,decode,he] using hk
  · simp [step,decode,he]

theorem render_value (K : MinimalIdeal S) (s : FreeMonoid A →* WithOne S) (a : S)
    (xs : List (Pairing A)) (b : Bool)
    (hs : ∀ p ∈ xs, liftedIdeal K (s (ofList p.2.old))) :
    s (ofList (render xs b).flatten) = (values (xs.map (step s a)) b).prod := by
  induction xs with
  | nil => simp [render,values]
  | cons p xs ih =>
    have h := (step_anchor K s a p (hs p (by simp))).2
    have ht := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    change s (ofList (p.1.pick b ++ (p.2.old ++ (render xs b).flatten))) =
      (step s a p).value b * (values (xs.map (step s a)) b).prod
    rw [ofList_append,ofList_append,map_mul,map_mul,ht]
    unfold Step.value
    rw [h]
    have hp : s (ofList (p.1.pick b)) =
      (if b then (step s a p).newGap else (step s a p).oldGap) := by cases b <;> rfl
    rw [hp,mul_assoc]

/-- No commutation of the observed products is assumed. The output
is a pointwise legal spelling of the same ordered slots, strictly
shorter and of the same full type. -/
theorem word_shorten [Finite S] (K : MinimalIdeal S) (s : FreeMonoid A →* WithOne S)
    (xs : List (Part A)) (hn : 2*(Nat.card K.carrier)^2+1≤xs.length)
    (hK : ∀ p ∈ xs, liftedIdeal K (s (ofList p.old)))
    (hs : ∀ p ∈ xs, p.short.length<p.old.length) :
    ∃ ws : List (List A), List.Forall₂ Permits xs ws ∧
      ws.flatten.length < (xs.map Part.old).flatten.length ∧
      s (ofList ws.flatten)=s (ofList (xs.map Part.old).flatten) := by
  cases xs with
  | nil => simp at hn
  | cons first xs =>
    obtain ⟨a,ha,hfirst⟩ := hK first (by simp)
    obtain ⟨ps,rest,hxs,hrest⟩ := pair_partition xs
    have hcount : (Nat.card K.carrier)^2≤ps.length := by
      have he := congrArg List.length hxs
      simp only [List.length_append,slots_length] at he
      simp only [List.length_cons] at hn
      omega
    have hmem (p : Pairing A) (hp : p ∈ ps) : p.1 ∈ first::xs ∧ p.2 ∈ first::xs := by
      constructor
      · apply List.mem_cons_of_mem
        rw [hxs]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
      · apply List.mem_cons_of_mem
        rw [hxs]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
    have hk (p : Pairing A) (hp : p ∈ ps) := hK p.2 (hmem p hp).2
    obtain ⟨pre,mid,post,hp,hm,hvalue⟩ := MinimumAnchorSplice.exists_neutral_interval K ha
      (ps.map (step s a)) (by
        intro t ht
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
        exact (step_anchor K s a p (hk p hp)).1) (by simpa using hcount)
    obtain ⟨lm,r,hall,hlm,hr⟩ := List.map_eq_append_iff.mp hp
    obtain ⟨l,m,hlmEq,hl,hml⟩ := List.map_eq_append_iff.mp hlm
    subst lm
    have hnmid : m≠[] := fun h => hm (hml.symm.trans (by simp [h]))
    have hps : ps=l++m++r := by simpa [List.append_assoc] using hall
    have hlmem {p} (h : p ∈ l) : p ∈ ps := by simp [hps,h]
    have hmmem {p} (h : p ∈ m) : p ∈ ps := by simp [hps,h]
    have hrmem {p} (h : p ∈ r) : p ∈ ps := by simp [hps,h]
    refine ⟨first.old :: (render l false++render m true++render r false++rest.map Part.old),?_,?_,?_⟩
    · refine List.Forall₂.cons (R:=Permits) (Or.inl rfl) ?_
      rw [hxs,hps]
      simp only [slots_append]
      exact List.rel_append (List.rel_append (List.rel_append
        (render_rel l false) (render_rel m true)) (render_rel r false))
        (by induction rest <;> simp_all [List.Forall₂,Permits])
    · rw [hxs,hps]
      have hd := render_short_lt m hnmid (fun p hp => hs p.1 (hmem _ (hmmem hp)).1)
      simp only [slots_append,List.map_cons,List.map_append,
        List.flatten_cons,List.flatten_append,List.length_append] at *
      rw [← render_old l,← render_old m,← render_old r]
      omega
    · change s (ofList (first.old ++ (render l false++render m true++render r false++rest.map Part.old).flatten)) = _
      rw [hxs,hps]
      simp only [List.flatten_append,ofList_append,List.map_cons,List.flatten_cons,map_mul,
        slots_append,List.map_append]
      rw [← render_old l,← render_old m,← render_old r]
      rw [hfirst]
      rw [← hl,← hml,← hr] at hvalue
      simp only [anchored,values,List.map_append,hps] at hvalue
      have hvₗ := render_value K s a l false (fun p h => hk p (hlmem h))
      have hvₘ := render_value K s a m true (fun p h => hk p (hmmem h))
      have hvᵣ := render_value K s a r false (fun p h => hk p (hrmem h))
      have hwₘ := render_value K s a m false (fun p h => hk p (hmmem h))
      rw [hvₗ,hvₘ,hvᵣ,hwₘ]
      simpa only [values,List.map_append,List.prod_append,mul_assoc] using
        congrArg (· * s (ofList (rest.map Part.old).flatten)) hvalue

end P11.FixedTyping.MinimumAnchorWords
