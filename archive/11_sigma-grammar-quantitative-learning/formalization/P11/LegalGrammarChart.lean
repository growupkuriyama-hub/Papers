import P11.RankedAlphabet

namespace P11.GroundTrees.MarkerDecoder

universe u v
variable {k : Nat} {ranks : Nat → Option Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → LegalValue ranks i.val → B i}

abbrev LegalOp (ranks : Nat → Option Nat)
    (h : (i : Fin (k+1)) → LegalValue ranks i.val → B i) :=
  TypedOp (fun i => LegalValue ranks i.val) B h

namespace LegalOp

def profile (f : LegalOp ranks h) : List Nat :=
  List.ofFn fun i => (f.arg i).val

def input (f : LegalOp ranks h) (xs : (j : Fin f.arity) → LegalValue ranks (f.arg j).val)
    (j : Nat) : Option Tree :=
  if hj : j < f.arity then some (xs ⟨j,hj⟩).val.val else none

mutual
  /-- Source checks that depend only on the template, not on a choice of
      operands. Every call's arguments are indexed by the full profile. -/
  def Shape (ranks : Nat → Option Nat) (profile : List Nat) : Outer → Prop
    | .param _ => True
    | .term f ts => ranks f = some ts.length ∧ ForestShape ranks profile ts
    | .call i as => profile[i]? = some as.length ∧
      (as.map Prod.fst).Perm (List.range as.length) ∧ ArgsShape ranks profile as
  def ForestShape (ranks : Nat → Option Nat) (profile : List Nat) : List Outer → Prop
    | [] => True
    | t::ts => Shape ranks profile t ∧ ForestShape ranks profile ts
  def ArgsShape (ranks : Nat → Option Nat) (profile : List Nat) : List (Nat × Outer) → Prop
    | [] => True
    | (_,t)::ts => Shape ranks profile t ∧ ArgsShape ranks profile ts
end

mutual
  theorem ready_of_shape (f : LegalOp ranks h) (xs : (j : Fin f.arity) → LegalValue ranks (f.arg j).val) :
      ∀ o, Shape ranks f.profile o → SourceReady ranks (f.input xs) o
    | .param _,_ => trivial
    | .term _ os,H => ⟨H.1,forestReady_of_shape f xs os H.2⟩
    | .call i as,H => by
      obtain ⟨hp,hperm,hargs⟩ := H
      have hi : i < f.arity := by
        by_contra hn
        have he : f.profile[i]? = none := List.getElem?_eq_none (by simpa [profile] using hn)
        simp [he] at hp
      have he : (f.arg ⟨i,hi⟩).val = as.length := by
        rw [List.getElem?_eq_getElem (by simpa [profile] using hi : i < f.profile.length)] at hp
        simpa [profile] using hp
      exact ⟨hperm,argsReady_of_shape f xs as hargs,(xs ⟨i,hi⟩).val.val,
        by simp [input,hi],he ▸ (xs ⟨i,hi⟩).val.property,(xs ⟨i,hi⟩).property⟩
  theorem forestReady_of_shape (f : LegalOp ranks h)
      (xs : (j : Fin f.arity) → LegalValue ranks (f.arg j).val) :
      ∀ os, ForestShape ranks f.profile os → SourceForestReady ranks (f.input xs) os
    | [],_ => trivial
    | o::os,H => ⟨ready_of_shape f xs o H.1,forestReady_of_shape f xs os H.2⟩
  theorem argsReady_of_shape (f : LegalOp ranks h)
      (xs : (j : Fin f.arity) → LegalValue ranks (f.arg j).val) :
      ∀ os, ArgsShape ranks f.profile os → SourceArgsReady ranks (f.input xs) os
    | [],_ => trivial
    | (_,o)::os,H => ⟨ready_of_shape f xs o H.1,argsReady_of_shape f xs os H.2⟩
end

structure Source (f : LegalOp ranks h) where
  outer : Outer
  shape : Shape ranks f.profile outer
  calls : (sourceInfo outer).calls.Perm (expectedProfile f.profile)
  params : (sourceInfo outer).params.Perm (List.range f.out.val)
  correct : ∀ xs, evalDetached (f.input xs) outer = some (f.eval xs).val.val

theorem Source.input_fragment {f : LegalOp ranks h} (P : f.Source)
    (xs : (j : Fin f.arity) → LegalValue ranks (f.arg j).val) (j : Fin f.arity) :
    Fragment k (xs j).val.val (f.eval xs).val.val := by
  obtain ⟨t,ht,he,hr⟩ := compile_source ranks (f.input xs) f.profile f.out.val P.outer
    (ready_of_shape f xs P.outer P.shape) P.calls P.params
  have hv := (recoveredTemplates_sound hr).2
  have heq := Option.some.inj (he.symm.trans (P.correct xs))
  have hj : j.val < f.profile.length := by simp [profile]
  obtain ⟨a,ha,hai,_,_⟩ := lookup_operand ranks f.profile f.out.val t hv ⟨j.val,hj⟩
  have hval := inline_uses_env (f.input xs) _ _ ht a ha
  change a.index = j.val at hai
  rw [hai, input, dif_pos j.isLt] at hval
  have hs : a.tree = (xs j).val.val := (Option.some.inj hval).symm
  have hk : ∀ l ∈ f.profile, l ≤ k := by
    intro l hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    have hi := (f.arg i).isLt
    omega
  have hfrag := operand_fragment k t ((valid_profile_spec _ _ _ _).mp hv).1
    (valid_operand_bounded hv hk) ha
  simpa only [hs,heq] using hfrag

end LegalOp

variable {N : Fin (k+1) → Type v} {obs : Fin (k+1)}
variable {G : Grammar h N obs}

/-- Rank- and alphabet-correct query cover from independent static
    syntax and operation semantics. No readiness obligation on arbitrary
    raw trees is needed, even inside the reconstructed chart. -/
def legalChartCover (sources : ∀ r ∈ G.rules, LegalOp.Source r.op)
    (x : LegalValue ranks obs.val) : G.DownwardCover x where
  values i := legalChoices (by have := i.isLt; omega : i.val ≤ k) x
  root := (legalChoices_exact _ x _).mpr (Fragment.of_subtree (.refl _))
  child := by
    intro a ha j
    apply (legalChoices_exact _ x _).mpr
    exact ((sources a.rule a.allowed).input_fragment a.args j).trans
      ((legalChoices_exact _ x _).mp ha)

theorem legalChart_correct [DecidableEq (Grammar.Cell N (fun i => LegalValue ranks i.val))]
    (P : G.FinitePresentation) (sources : ∀ r ∈ G.rules, LegalOp.Source r.op)
    (x : LegalValue ranks obs.val) :
    (P.compile (legalChartCover sources x)).run = true ↔ x ∈ G.lang :=
  P.compile_correct (legalChartCover sources x)

end P11.GroundTrees.MarkerDecoder
