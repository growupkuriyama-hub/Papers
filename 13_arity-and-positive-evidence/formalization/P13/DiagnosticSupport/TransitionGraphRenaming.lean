import P13.DiagnosticSupport.TransitionBoundedBranch

/-! Literal-label and state bijections preserve the transition test.
The label bijection matters because parallel labelled arcs count
separately even when they have the same target. -/
namespace P11.FixedTyping.LabelledGraph

variable {Q R A B : Type*} {d : Q → A → Q} {e : R → B → R}
    (v : Q ≃ R) (l : A ≃ B)
    (iso : ∀ p a, v (d p a) = e (v p) (l a))

include v l iso

theorem read_rename (p : Q) (w : List A) :
    v (read d p w) = read e (v p) (w.map l) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [read_cons,List.map_cons,← iso]
    exact ih _

theorem reach_rename (p q : Q) : Reach d p q ↔ Reach e (v p) (v q) := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.map l,(read_rename v l iso p w).symm.trans (congrArg v hw)⟩
  · rintro ⟨w,hw⟩
    refine ⟨w.map l.symm,v.injective ?_⟩
    rw [read_rename v l iso,List.map_map]
    simpa [Function.comp_def] using hw

theorem pairStep_rename (p : Q × Q) (a : A) :
    (v.prodCongr v) (pairStep d p a) = pairStep e (v.prodCongr v p) (l a) :=
  Prod.ext (iso p.1 a) (iso p.2 a)

theorem mergeable_rename (p : Q × Q) : Mergeable d p ↔ Mergeable e (v.prodCongr v p) := by
  constructor
  · rintro ⟨hp,z,hz⟩
    exact ⟨fun h => hp (v.injective h),v z,
      (reach_rename (v.prodCongr v) l (pairStep_rename v l iso) _ _).mp hz⟩
  · rintro ⟨hp,z,hz⟩
    refine ⟨fun h => hp (congrArg v h),v.symm z,?_⟩
    apply (reach_rename (v.prodCongr v) l (pairStep_rename v l iso) _ _).mpr
    simpa using hz

theorem internal_rename (p : Q × Q) :
    InternalBranch (pairStep d) p ↔ InternalBranch (pairStep e) (v.prodCongr v p) := by
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    have ht := reach_rename (v.prodCongr v) l (pairStep_rename v l iso)
    exact ⟨l a,l b,fun h => hab (l.injective h),
      (pairStep_rename v l iso p a) ▸ (ht _ _).mp ha,
      (pairStep_rename v l iso p b) ▸ (ht _ _).mp hb⟩
  · rintro ⟨a,b,hab,ha,hb⟩
    have ht := reach_rename (v.prodCongr v) l (pairStep_rename v l iso)
    refine ⟨l.symm a,l.symm b,fun h => hab (l.symm.injective h),(ht _ _).mpr ?_,(ht _ _).mpr ?_⟩
    · simpa only [pairStep_rename v l iso,Equiv.apply_symm_apply] using ha
    · simpa only [pairStep_rename v l iso,Equiv.apply_symm_apply] using hb

theorem exists_branch_rename :
    (∃ p, Mergeable d p ∧ InternalBranch (pairStep d) p) ↔
      ∃ p, Mergeable e p ∧ InternalBranch (pairStep e) p := by
  constructor
  · rintro ⟨p,hm,hb⟩
    exact ⟨v.prodCongr v p,(mergeable_rename v l iso p).mp hm,(internal_rename v l iso p).mp hb⟩
  · rintro ⟨p,hm,hb⟩
    let u := (v.prodCongr v).symm p
    refine ⟨u,(mergeable_rename v l iso u).mpr ?_,(internal_rename v l iso u).mpr ?_⟩
    · simpa only [u,Equiv.apply_symm_apply] using hm
    · simpa only [u,Equiv.apply_symm_apply] using hb

end P11.FixedTyping.LabelledGraph
