import P13.AppendixSimpleRoutes
import P11.TypedNullableCFG

/-! Literal right-side contexts for the manuscript's BUNF conversion.
Accounting is done in the original rule, before artificial suffix
labels are introduced. -/
namespace P13.AppendixLG
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.OriginalThickness
open scoped BigOperators
variable {A N : Type*} [DecidableEq A] [DecidableEq N] (G : GeneralCFG N A)

abbrev old (X : N) : G.Label := .inl X
abbrev wrap (a : A) : G.Label := .inr (.inl a)
abbrev tail (r : G.RuleName) (ss : List (A⊕N)) (h : ss <:+ r.val.2) : G.Label :=
  .inr (.inr ⟨r,ss,h⟩)
def label : A⊕N → G.Label
  | .inl a => wrap G a
  | .inr X => old G X

theorem initial_old (X : N) (h : X∈G.initial) : old G X∈G.binary.initial :=
  Finset.mem_image_of_mem _ h

theorem unit_enter (r : G.RuleName) :
    G.binary.single (old G r.val.1) (tail G r r.val.2 (List.suffix_refl _)) :=
  Finset.mem_image_of_mem _ (Finset.mem_univ r)

theorem fork_tail (r : G.RuleName) (x : A⊕N) (ss : List (A⊕N)) (h : x::ss <:+ r.val.2) :
    G.binary.pair (tail G r (x::ss) h) (label G x) (tail G r ss ((List.suffix_cons _ _).trans h)) := by
  apply (Finset.mem_filterMap _).mpr
  · exact ⟨⟨r,x::ss,h⟩,Finset.mem_univ _,by cases x <;> rfl⟩
  · intro a b t ha hb
    rcases a with ⟨r₁,w₁,h₁⟩
    rcases b with ⟨r₂,w₂,h₂⟩
    cases w₁ with
    | nil => change t ∈ (none : Option (G.Label×G.Label×G.Label)) at ha; simp at ha
    | cons z₁ v₁ =>
      cases w₂ with
      | nil => change t ∈ (none : Option (G.Label×G.Label×G.Label)) at hb; simp at hb
      | cons z₂ v₂ =>
        have qa : tail G r₁ (z₁::v₁) h₁=t.1 := by
          cases z₁ with
          | inl a =>
            change t ∈ some (tail G r₁ (.inl a::v₁) h₁,wrap G a,tail G r₁ v₁ ((List.suffix_cons _ _).trans h₁)) at ha
            exact congrArg Prod.fst (Option.mem_some.mp ha)
          | inr X =>
            change t ∈ some (tail G r₁ (.inr X::v₁) h₁,old G X,tail G r₁ v₁ ((List.suffix_cons _ _).trans h₁)) at ha
            exact congrArg Prod.fst (Option.mem_some.mp ha)
        have qb : tail G r₂ (z₂::v₂) h₂=t.1 := by
          cases z₂ with
          | inl a =>
            change t ∈ some (tail G r₂ (.inl a::v₂) h₂,wrap G a,tail G r₂ v₂ ((List.suffix_cons _ _).trans h₂)) at hb
            exact congrArg Prod.fst (Option.mem_some.mp hb)
          | inr X =>
            change t ∈ some (tail G r₂ (.inr X::v₂) h₂,old G X,tail G r₂ v₂ ((List.suffix_cons _ _).trans h₂)) at hb
            exact congrArg Prod.fst (Option.mem_some.mp hb)
        exact Sum.inr.inj (Sum.inr.inj (qa.trans qb.symm))

def exteriorLen {L : Type*} {B : NullableBinaryCFG L A} {X Y : L} (c : B.Context X Y) :=
  c.exterior.1.length+c.exterior.2.length

omit [DecidableEq A] in
theorem comp_len {L : Type*} {B : NullableBinaryCFG L A} {X Y Z : L}
    (c : B.Context Y Z) (d : B.Context X Y) : exteriorLen (c.comp d)=exteriorLen c+exteriorLen d := by
  induction c with
  | hole => simp [exteriorLen,Context.comp,Context.exterior]
  | step edge q ih =>
    cases edge with
    | unit h => exact ih
    | left h p =>
      simp only [Context.comp,exteriorLen,Context.exterior,FreeMonoid.length_mul] at ih ⊢
      omega
    | right h p =>
      simp only [Context.comp,exteriorLen,Context.exterior,FreeMonoid.length_mul] at ih ⊢
      omega

omit [DecidableEq A] in
theorem cast_root_len {L : Type*} {B : NullableBinaryCFG L A} {X Y Z : L}
    (h : Y=Z) (c : B.Context X Y) : exteriorLen (h ▸ c : B.Context X Z)=exteriorLen c := by
  cases h
  rfl

omit [DecidableEq A] in
theorem cast_hole_len {L : Type*} {B : NullableBinaryCFG L A} {X Y Z : L}
    (h : X=Y) (c : B.Context X Z) : exteriorLen (h ▸ c : B.Context Y Z)=exteriorLen c := by
  cases h
  rfl

theorem short_symbol (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    (r : G.RuleName) {x : A⊕N} (hX : x∈r.val.2) :
    ∃ p : G.binary.Parse (label G x),p.yield.length≤max 1 T := by
  cases x with
  | inl a =>
    have ha := (G.terminals_spec a).mpr ⟨r.val,r.property,hX⟩
    have h : G.binary.terminal (wrap G a) a := Finset.mem_image_of_mem _ ha
    exact ⟨.leaf h,le_max_left _ _⟩
  | inr X =>
    obtain ⟨w,hw⟩ := P X
    obtain ⟨u,hu,hLen⟩ := hT hw
    obtain ⟨p,hp⟩ := G.encode_old hu
    exact ⟨p,by rw [hp]; exact hLen.trans (le_max_right _ _)⟩

theorem skip_prefix (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    (r : G.RuleName) (pre post : List (A⊕N)) (h : pre++post <:+ r.val.2) :
    ∃ c : G.binary.Context (tail G r post ((List.suffix_append ..).trans h))
      (tail G r (pre++post) h), exteriorLen c≤pre.length*max 1 T := by
  induction pre with
  | nil => exact ⟨.hole,Nat.zero_le _⟩
  | cons a pre ih =>
    have hA : a∈r.val.2 := h.subset List.mem_cons_self
    obtain ⟨p,hP⟩ := short_symbol G P hT r hA
    obtain ⟨c,hC⟩ := ih ((List.suffix_cons a (pre++post)).trans h)
    let d : G.binary.Context (tail G r post ((List.suffix_append ..).trans h))
      (tail G r ((a::pre)++post) h) :=
      .step (.right (fork_tail G r a (pre++post) h) p) c
    refine ⟨d,?_⟩
    change ((FreeMonoid.ofList p.yield*c.exterior.1).length+c.exterior.2.length)≤
      (pre.length+1)*max 1 T
    rw [FreeMonoid.length_mul,Nat.add_mul,Nat.one_mul]
    change p.yield.length+c.exterior.1.length+c.exterior.2.length≤_
    unfold exteriorLen at hC
    omega

theorem reach_suffix (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    (r : G.RuleName) (ss : List (A⊕N)) (h : ss <:+ r.val.2) :
    ∃ c : G.binary.Context (tail G r ss h) (old G r.val.1),
      exteriorLen c≤r.val.2.length*max 1 T := by
  obtain ⟨pre,he⟩ := h
  have hA : pre++ss <:+ r.val.2 := he.symm ▸ List.suffix_refl _
  obtain ⟨c,hC⟩ := skip_prefix G P hT r pre ss hA
  have heQ : tail G r (pre++ss) hA=tail G r r.val.2 (List.suffix_refl _) := by
    congr
  let q := (heQ ▸ c : G.binary.Context (tail G r ss ⟨pre,he⟩) (tail G r r.val.2 (List.suffix_refl _)))
  refine ⟨.step (.unit (unit_enter G r)) q,?_⟩
  have hQ : exteriorLen q=exteriorLen c := cast_root_len heQ c
  change exteriorLen q≤_
  rw [hQ]
  exact hC.trans (Nat.mul_le_mul_right _ (by rw [←he,List.length_append]; omega))

theorem reach_slot (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    (r : G.RuleName) {x : A⊕N} (hx : x∈r.val.2) :
    ∃ c : G.binary.Context (label G x) (old G r.val.1),exteriorLen c≤r.val.2.length*max 1 T := by
  obtain ⟨pre,post,he⟩ := List.append_of_mem hx
  have hh : x::post <:+ r.val.2 := ⟨pre,he.symm⟩
  have hTail : post <:+ r.val.2 := (List.suffix_cons x post).trans hh
  have hLong : pre++x::post <:+ r.val.2 := he ▸ List.suffix_refl _
  obtain ⟨u,hu⟩ := P.list_parse post
  obtain ⟨v,hv,hLen⟩ := G.shorten_list hT hu
  obtain ⟨q,hQ⟩ := G.encode hv r hTail
  obtain ⟨c,hC⟩ := skip_prefix G P hT r pre (x::post) hLong
  let p : G.binary.Context (label G x) (tail G r (x::post) hh) :=
    .step (.left (fork_tail G r x post hh) q) .hole
  have hE : exteriorLen p=q.yield.length := by simp [p,exteriorLen,Context.exterior]; rfl
  have hCast : tail G r (pre++x::post) hLong=tail G r r.val.2 (List.suffix_refl _) := by congr; exact he.symm
  let c' := (hCast ▸ c : G.binary.Context (tail G r (x::post) hh) (tail G r r.val.2 (List.suffix_refl _)))
  have hC' : exteriorLen c'=exteriorLen c := cast_root_len hCast c
  refine ⟨.step (.unit (unit_enter G r)) (c'.comp p),?_⟩
  change exteriorLen (c'.comp p)≤_
  rw [comp_len,hC',hE,hQ]
  have hB : pre.length+post.length≤r.val.2.length := by rw [he,List.length_append,List.length_cons]; omega
  exact (Nat.add_le_add hC hLen).trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ hB)

theorem reach_route (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    {X Y : N} (r : Route G X Y) :
    ∃ c : G.binary.Context (old G Y) (old G X),
      exteriorLen c≤(r.sources.map (maxWidth G)).sum*max 1 T := by
  induction r with
  | nil X => exact ⟨.hole,Nat.zero_le _⟩
  | @cons X Y Z rhs hR hY r ih =>
    obtain ⟨c,hC⟩ := reach_slot G P hT ⟨(X,rhs),hR⟩ hY
    obtain ⟨d,hD⟩ := ih
    refine ⟨c.comp d,?_⟩
    rw [comp_len]
    change exteriorLen c+exteriorLen d≤(maxWidth G X+(r.sources.map (maxWidth G)).sum)*max 1 T
    rw [Nat.add_mul]
    exact Nat.add_le_add (hC.trans (Nat.mul_le_mul_right _ (width_ge G hR))) hD

end P13.AppendixLG
