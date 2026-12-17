import P11.FinitePruneCover

namespace P11.GroundTrees.MarkerDecoder

universe u v
variable {k : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}
variable {N : Fin (k+1) → Type v} {obs : Fin (k+1)}

theorem profile_rank_mem {ks : List Nat} {i j off : Nat}
    (h : (i,j) ∈ expectedProfile ks off) : j ∈ ks := by
  induction ks generalizing off with
  | nil => simp [expectedProfile] at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with he | ht
    · exact List.mem_cons.mpr (Or.inl (Prod.mk.inj he).2)
    · exact List.mem_cons_of_mem _ (ih ht)

theorem valid_operand_bounded {ranks : Nat → Option Nat} {ks : List Nat} {j : Nat}
    {t : Template} (hv : valid ranks ks j t = true) (hk : ∀ r ∈ ks, r ≤ k) :
    ∀ a ∈ operands t, a.rank ≤ k := by
  intro a ha
  have hh := ((valid_profile_spec _ _ _ _).mp hv).2.1
  rw [← operand_profile ranks t] at hh
  exact hk _ (profile_rank_mem (hh.mem_iff.mp (List.mem_map_of_mem ha)))

/-- The rule's operands are fragments of its output under ordinary
    source-readiness conditions. The marker encoding itself is generated
    by the proved source compiler, not supplied as a hypothesis. -/
theorem RankedOp.input_fragment {f : RankedOp h} (ranks : Nat → Option Nat)
    (p : f.Presentation) (xs : (i : Fin f.arity) → RankValue (f.arg i).val)
    (hr : SourceReady ranks (f.inputEnv xs) p.outer)
    (hc : (sourceInfo p.outer).calls.Perm (expectedProfile f.profile))
    (hp : (sourceInfo p.outer).params.Perm (List.range f.out.val))
    (i : Fin f.arity) : Fragment k (xs i).val (f.eval xs).val := by
  obtain ⟨t,_,hr⟩ := RankedOp.source_application_recovered ranks p xs hr hc hp
  obtain ⟨⟨he,hv⟩,_,hinputs⟩ := (RankedOp.searchNormalized_spec ranks p xs t).mp hr
  have hi : i.val < f.profile.length := by simp
  obtain ⟨a,ha,_,_,hs⟩ :=
    lookup_operand ranks f.profile f.out.val t hv ⟨i.val,hi⟩
  have hin := hinputs i
  have hl : lookup (operands t) Operand.index i.val = some a := hs
  have hval : a.tree = (xs i).val := by
    simpa [operandEnv,hl] using hin
  have hk : ∀ l ∈ f.profile, l ≤ k := by
    intro l hh
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hh
    have hq := (f.arg q).isLt
    omega
  have hf := operand_fragment k t ((valid_profile_spec _ _ _ _).mp hv).1
    (valid_operand_bounded hv hk) ha
  simpa [hval,he] using hf

/-- The source-legal applications of the finite grammar. The remaining
    concrete-signature task is discharging these ordinary syntactic
    readiness assumptions uniformly; no cut or encoding certificate is a field. -/
structure GrammarSources (G : Grammar h N obs) (ranks : Nat → Option Nat) where
  presentation : (r : Rule h N) → r ∈ G.rules → RankedOp.Presentation r.op
  ready : ∀ a : G.App, SourceReady ranks (RankedOp.inputEnv a.rule.op a.args)
    (presentation a.rule a.allowed).outer
  profile : ∀ a : G.App, (sourceInfo (presentation a.rule a.allowed).outer).calls.Perm
    (expectedProfile (RankedOp.profile a.rule.op))
  output : ∀ a : G.App, (sourceInfo (presentation a.rule a.allowed).outer).params.Perm
    (List.range a.rule.op.out.val)

namespace GrammarSources

variable {G : Grammar h N obs} {ranks : Nat → Option Nat} (gs : GrammarSources G ranks)

def cover (x : RankValue obs.val) : G.DownwardCover x where
  values := fun i => rankedFragmentChoices k i.val x.val
  root := (rankedFragmentChoices_exact k _ _ _).mpr (Fragment.of_subtree (.refl _))
  child := by
    intro a ha j
    apply (rankedFragmentChoices_exact k _ _ _).mpr
    exact (RankedOp.input_fragment ranks (gs.presentation a.rule a.allowed) a.args
      (gs.ready a) (gs.profile a) (gs.output a) j).trans
      ((rankedFragmentChoices_exact k _ _ _).mp ha)

theorem compile_source_grammar [DecidableEq (Grammar.Cell N (fun i => RankValue i.val))]
    (P : G.FinitePresentation) (x : RankValue obs.val) :
    (P.compile (gs.cover x)).run = true ↔ x ∈ G.lang :=
  P.compile_correct (gs.cover x)

end GrammarSources
end P11.GroundTrees.MarkerDecoder
