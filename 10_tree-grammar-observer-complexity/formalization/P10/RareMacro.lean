import P10.MacroContexts
import Mathlib.Data.Finset.Dedup

namespace P10

def Template.nodeSubterms {S : Signature.{0}} {X : Type} :
    Template S X → List (Template S X)
  | .var _ => []
  | .node f ps => .node f ps :: (List.ofFn fun i => (ps i).nodeSubterms).flatten

theorem Template.node_of_mem_nodeSubterms {S : Signature.{0}} {X : Type}
    {u t : Template S X} (h : u ∈ t.nodeSubterms) :
    ∃ f ps, u = .node f ps := by
  induction t with
  | var x => simp [nodeSubterms] at h
  | node f ps ih =>
    simp only [nodeSubterms, List.mem_cons, List.mem_flatten, List.mem_ofFn] at h
    rcases h with rfl | ⟨p,⟨j,rfl⟩,hp⟩
    · exact ⟨f,ps,rfl⟩
    · exact ih j hp

theorem Template.child_nodeSubterms_subset {S : Signature.{0}} {X : Type}
    {t : Template S X} {f : S.Symbol} {ps : Fin (S.arity f) → Template S X}
    (hr : Template.node f ps ∈ t.nodeSubterms) (i : Fin (S.arity f)) :
    ∀ u, u ∈ (ps i).nodeSubterms → u ∈ t.nodeSubterms := by
  induction t with
  | var x => simp [nodeSubterms] at hr
  | node g cs ih =>
    simp only [nodeSubterms, List.mem_cons, List.mem_flatten, List.mem_ofFn] at hr ⊢
    intro u hu
    rcases hr with he | ⟨p,⟨j,rfl⟩,hj⟩
    · cases he
      exact .inr ⟨(ps i).nodeSubterms,⟨i,rfl⟩,hu⟩
    · exact .inr ⟨(cs j).nodeSubterms, ⟨j,rfl⟩, ih j hj u hu⟩

def RareTemplates {S : Signature.{0}} (r : Rooted2 S) (seed good bad : Term S)
    (n : Nat) (i : Fin (n+1)) : List (Template S (Fin (n+1))) :=
  if h : i.val = 0 then [Template.ground seed]
  else
    let p := Template.var (⟨i.val-1, by have := i.isLt; omega⟩ : Fin (n+1))
    [Template.applyPair r p p, Template.spoil r good bad p]

theorem rareTemplates_equations {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (i : Fin (n+1)) (t : Term S) :
    r.level seed good bad i.val t ↔
      ∃ p ∈ RareTemplates r seed good bad n i,
        Template.Matches (fun j : Fin (n+1) => r.level seed good bad j.val) p t := by
  by_cases h : i.val = 0
  · simp [RareTemplates,h,Rooted2.level,Template.matches_ground]
  · simp only [RareTemplates, dif_neg h, List.mem_cons, List.mem_singleton]
    conv_lhs => rw [show i.val = (i.val-1)+1 by omega]
    simp [Rooted2.level, Template.matches_pair, Template.matches_spoil,
      Template.matches_var_iff, or_and_right, exists_or]

noncomputable def rareMacro {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) : MacroGrammar S (Fin (n+1)) :=
  open Classical in
  { initial := fun i => i.val = n
    templates := fun i f ps => Template.node f ps ∈ RareTemplates r seed good bad n i
    aux := ((List.ofFn (RareTemplates r seed good bad n)).flatten.flatMap Template.nodeSubterms).toFinset }

theorem rareTemplates_nonvar {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (i : Fin (n+1))
    (p : Template S (Fin (n+1))) (hp : p ∈ RareTemplates r seed good bad n i) :
    ∃ f ps, p = .node f ps := by
  by_cases h : i.val = 0
  · have he : p = Template.ground seed := by simpa [RareTemplates,h] using hp
    subst p
    cases seed with
    | node f cs => exact ⟨f,_,rfl⟩
  · simp only [RareTemplates,dif_neg h,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp
    · exact ⟨r.symbol,_,hp⟩
    · exact ⟨r.symbol,_,hp⟩

theorem rareMacro_equations {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    (rareMacro r seed good bad n).Equations (fun i => r.level seed good bad i.val) := by
  intro i t
  change r.level seed good bad i.val t ↔ _
  rw [rareTemplates_equations]
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨f,ps,rfl⟩ := rareTemplates_nonvar r seed good bad n i p hp
    exact ⟨f,ps,hp,hm⟩
  · rintro ⟨f,ps,hp,hm⟩
    exact ⟨.node f ps,hp,hm⟩

theorem mem_rareMacro_aux {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (p : Template S (Fin (n+1))) :
    p ∈ (rareMacro r seed good bad n).aux ↔
      ∃ i root, root ∈ RareTemplates r seed good bad n i ∧ p ∈ root.nodeSubterms := by
  classical
  simp only [rareMacro, List.mem_toFinset, List.mem_flatMap, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨root,⟨l,⟨i,rfl⟩,hi⟩,hr⟩
    exact ⟨i,root,hi,hr⟩
  · rintro ⟨i,root,hi,hr⟩
    exact ⟨root,⟨_,⟨i,rfl⟩,hi⟩,hr⟩

theorem rareMacro_aux_nonvar {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    ∀ p ∈ (rareMacro r seed good bad n).aux, ∃ f ps, p = Template.node f ps := by
  intro p hp
  obtain ⟨i,root,hr,hs⟩ := (mem_rareMacro_aux r seed good bad n p).mp hp
  exact Template.node_of_mem_nodeSubterms hs

theorem rareMacro_closed {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) : (rareMacro r seed good bad n).Closed := by
  let m := rareMacro r seed good bad n
  intro q f ps hq j
  have hroot : Template.node f ps ∈ m.aux := by
    cases q with
    | inl x =>
      apply (mem_rareMacro_aux r seed good bad n _).mpr
      exact ⟨x, .node f ps, hq, by simp [Template.nodeSubterms]⟩
    | inr x =>
      change x.val = Template.node f ps at hq
      exact hq ▸ x.property
  cases hj : ps j with
  | var k => exact ⟨.inl k, rfl⟩
  | node g cs =>
    obtain ⟨i,root,hi,hr⟩ := (mem_rareMacro_aux r seed good bad n _).mp hroot
    have hm : Template.node g cs ∈ m.aux := (mem_rareMacro_aux r seed good bad n _).mpr
      ⟨i,root,hi,Template.child_nodeSubterms_subset hr j _ (by simp [hj, Template.nodeSubterms])⟩
    exact ⟨.inr ⟨_,hm⟩,rfl⟩

theorem rareMacro_language {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    (rareMacro r seed good bad n).compile.lang = r.level seed good bad n := by
  rw [(rareMacro r seed good bad n).compile_initial_language
    (rareMacro_equations r seed good bad n)
    (rareMacro_aux_nonvar r seed good bad n) (rareMacro_closed r seed good bad n)]
  funext t
  apply propext
  constructor
  · rintro ⟨i,hi,ht⟩
    change i.val = n at hi
    simpa [hi] using ht
  · intro ht
    exact ⟨⟨n,by omega⟩,rfl,ht⟩

theorem Rooted2.level_regular {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    Regular (r.level seed good bad n) :=
  ⟨(rareMacro r seed good bad n).State, inferInstance,
    (rareMacro r seed good bad n).compile, rareMacro_language r seed good bad n⟩

end P10
