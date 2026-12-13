import P13.LowerFiveSource

/-! The first and last differing source symbols delimit a
nontrivial exchange on both sides, with at least one strictly
interior token. This handles unequal source lengths and does not
assume the two literal cuts align with codewords. -/
namespace P13.Lower
open SourceParser

private theorem shared_prefix_to_disagreement {B : Type*} [DecidableEq B]
    (x y : List B) (h : x≠y) :
    ∃ p u v, x=p++u ∧ y=p++v ∧ u.head?≠v.head? := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact (h rfl).elim
    | cons b ys => exact ⟨[],[],b::ys,rfl,rfl,by simp⟩
  | cons a xs ih =>
    cases y with
    | nil => exact ⟨[],a::xs,[],rfl,rfl,by simp⟩
    | cons b ys =>
      by_cases e : a=b
      · subst b
        obtain ⟨p,u,v,hx,hy,hh⟩ := ih ys (fun hh => h (congrArg (a::·) hh))
        exact ⟨a::p,u,v,congrArg (a::·) hx,congrArg (a::·) hy,hh⟩
      · exact ⟨[],a::xs,b::ys,rfl,rfl,by simpa using e⟩

theorem source_band {n : ℕ} {x y : List Source} (hx : SrcWord n x)
    (hy : SrcWord n y) (hne : x≠y) :
    ∃ l u v r, x=l++u++r ∧ y=l++v++r ∧
      u.head?≠v.head? ∧ u.getLast?≠v.getLast? ∧ 3≤u.length ∧ 3≤v.length ∧
      ∀ p q, SrcWord n (p++u++q) ↔ SrcWord n (p++v++q) := by
  obtain ⟨l,x',y',hx',hy',hh⟩ := shared_prefix_to_disagreement x y hne
  have hv : x'.reverse≠y'.reverse := by
    intro he
    exact hh (congrArg List.head? (List.reverse_injective he))
  obtain ⟨r,u,v,hu,hv,hLast⟩ := shared_prefix_to_disagreement x'.reverse y'.reverse hv
  have hU : x'=u.reverse++r.reverse := by
    simpa only [List.reverse_reverse,List.reverse_append] using congrArg List.reverse hu
  have hV : y'=v.reverse++r.reverse := by
    simpa only [List.reverse_reverse,List.reverse_append] using congrArg List.reverse hv
  have hx'' : x=l++u.reverse++r.reverse := by rw [hx',hU,List.append_assoc]
  have hy'' : y=l++v.reverse++r.reverse := by rw [hy',hV,List.append_assoc]
  refine ⟨l,u.reverse,v.reverse,r.reverse,hx'',hy'',?_,?_,?_⟩
  · have hLv : u.reverse.getLast?≠v.reverse.getLast? := by
      simpa only [←List.head?_reverse,List.reverse_reverse] using hLast
    have hne' : u.reverse≠v.reverse := fun h => hLv (congrArg List.getLast? h)
    have hLength := (source_substitution (hx'' ▸ hx) (hy'' ▸ hy)).2 hne'
    rw [hU,hV,List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0<u.reverse.length)),
      List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0<v.reverse.length))] at hh
    exact hh
  · simpa only [←List.head?_reverse,List.reverse_reverse] using hLast
  · have hLv : u.reverse.getLast?≠v.reverse.getLast? := by
      simpa only [←List.head?_reverse,List.reverse_reverse] using hLast
    have h := source_substitution (hx'' ▸ hx) (hy'' ▸ hy)
    exact ⟨(h.2 (fun e => hLv (congrArg List.getLast? e))).1,
      (h.2 (fun e => hLv (congrArg List.getLast? e))).2,h.1⟩

end P13.Lower
