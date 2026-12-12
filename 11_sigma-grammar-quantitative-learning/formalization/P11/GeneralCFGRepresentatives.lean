import P11.GeneralCFG
import P11.WitnessedPeriods

/-! Adding only literal representatives to an arbitrary CFG. No binary
form or non-nullability assumption is needed for this local proof. -/
namespace P11.FixedTyping.GeneralCFG

open FreeMonoid
variable {N A M : Type*} [DecidableEq N] [DecidableEq A] [Monoid M]

def withLiterals (G : GeneralCFG N A) (R : Finset (N × List A)) : GeneralCFG N A :=
  ⟨G.initial,G.rules ∪ R.image (fun r => (r.1,r.2.map Sum.inl))⟩

def SafeRepresentatives (G : GeneralCFG N A) (R : Finset (N × List A))
    (s : FreeMonoid A →* M) : Prop :=
  ∀ X w, (X,w) ∈ R → w ≠ [] ∧ ∃ v, G.Parse [.inr X] v ∧
    s (ofList v) = s (ofList w) ∧ WordDist G.lang (ofList v) (ofList w)

theorem Parse.withLiterals {G : GeneralCFG N A} (R : Finset (N × List A))
    {l : List (A ⊕ N)} {w : List A} (p : G.Parse l w) : (G.withLiterals R).Parse l w := by
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter ih
  | step hr _ _ ih iq => exact .step (Finset.mem_union_left _ hr) ih iq

omit [DecidableEq N] [DecidableEq A] in
private theorem literal_yield {G : GeneralCFG N A} {w u : List A}
    (p : G.Parse (w.map Sum.inl) u) : u = w := by
  induction w generalizing u with
  | nil => cases p; rfl
  | cons a w ih =>
    cases p with
    | letter q => rw [ih q]

/-- Restore each newly added literal in one derivation while retaining the
type and full syntactic distribution of its entire yield. -/
theorem Parse.restoreRepresentatives {G : GeneralCFG N A} {R : Finset (N × List A)}
    {s : FreeMonoid A →* M} (safe : G.SafeRepresentatives R s)
    {l : List (A ⊕ N)} {w : List A} (p : (G.withLiterals R).Parse l w) :
    ∃ v, G.Parse l v ∧ s (ofList v) = s (ofList w) ∧ WordDist G.lang (ofList v) (ofList w) := by
  induction p with
  | nil => exact ⟨[],.nil,rfl,WordDist.refl _⟩
  | letter p ih =>
    obtain ⟨v,hv,he,hd⟩ := ih
    refine ⟨_ :: v,.letter hv,?_,?_⟩
    · simp only [ofList_cons,map_mul,he]
    · simpa only [ofList_cons] using hd.append_left (of _)
  | @step X rhs rs u w hr p q ihp ihq =>
    obtain ⟨v,hv,hvtype,hvdist⟩ := ihq
    obtain ⟨u',hu',ht,hd⟩ : ∃ u', G.Parse [.inr X] u' ∧
        s (ofList u') = s (ofList u) ∧ WordDist G.lang (ofList u') (ofList u) := by
      rcases Finset.mem_union.mp hr with h | h
      · obtain ⟨q,hq,ht,hd⟩ := ihp
        exact ⟨q,by simpa only [List.append_nil] using Parse.step h hq Parse.nil,ht,hd⟩
      · obtain ⟨⟨Y,t⟩,ht,hh⟩ := Finset.mem_image.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl,rfl⟩ := hh
        have hU := literal_yield p
        subst u
        exact (safe Y t ht).2
    refine ⟨u'++v, hu'.append hv, ?_, ?_⟩
    · simp only [ofList_append,map_mul,ht,hvtype]
    · simp only [ofList_append]
      exact (hd.append_right _).trans (hvdist.append_left _)

/-- Lemma 2.6: same terminal language, same realized pairs, and each
new yield has an old one in exactly its type and distribution. -/
theorem adding_representatives {G : GeneralCFG N A} {R : Finset (N × List A)}
    {s : FreeMonoid A →* M} (safe : G.SafeRepresentatives R s) :
    (G.withLiterals R).lang = G.lang ∧
    (∀ X p, (∃ w, (G.withLiterals R).Parse [.inr X] w ∧ s (ofList w) = p) ↔
      ∃ v, G.Parse [.inr X] v ∧ s (ofList v) = p) ∧
    (∀ X w, (G.withLiterals R).Parse [.inr X] w →
      ∃ v, G.Parse [.inr X] v ∧ s (ofList v) = s (ofList w) ∧
        WordDist G.lang (ofList v) (ofList w)) := by
  refine ⟨Set.Subset.antisymm ?_ ?_,?_,fun _ _ h => h.restoreRepresentatives safe⟩
  · rintro _ ⟨X,hX,w,hw,rfl⟩
    obtain ⟨v,hv,_,hd⟩ := hw.restoreRepresentatives safe
    have hh : ofList v ∈ G.lang := ⟨X,hX,v,hv,rfl⟩
    simpa only [one_mul,mul_one] using (hd 1 1).mp (by simpa only [one_mul,mul_one] using hh)
  · rintro _ ⟨X,hX,w,hw,rfl⟩
    exact ⟨X,hX,w,hw.withLiterals R,rfl⟩
  · intro X p
    constructor
    · rintro ⟨w,hw,ht⟩
      obtain ⟨v,hv,he,_⟩ := hw.restoreRepresentatives safe
      exact ⟨v,hv,he.trans ht⟩
    · rintro ⟨w,hw,ht⟩
      exact ⟨w,hw.withLiterals R,ht⟩

end P11.FixedTyping.GeneralCFG
