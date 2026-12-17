import P11.RankedDecomposition

namespace P11.GroundTrees.MarkerDecoder

universe u
variable {k b : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}
variable {ops : Set (RankedOp h)} {obs : Fin (k+1)} {ranks : Nat → Option Nat}

/-- A single marked operand uses slot zero; its arguments use their
    ordinary numeric keys independently of their traversal order. -/
def unaryInput {j : Nat} (x : RankValue j) (i : Nat) : Option Tree :=
  if i = 0 then some x.val else none

/-- The ordinary source statement needed for a frozen context. Agreement
    is extensional, including on inputs which were not observed. -/
structure UnarySource {i : Fin (k+1)} (ranks : Nat → Option Nat)
    (c : RankValue i.val → RankValue obs.val) where
  outer : Outer
  ready : ∀ x : RankValue i.val, SourceReady ranks (unaryInput x) outer
  oneCall : (sourceInfo outer).calls.Perm (expectedProfile [i.val])
  params : (sourceInfo outer).params.Perm (List.range obs.val)
  agrees : ∀ x, evalDetached (unaryInput x) outer = some (c x).val

theorem UnarySource.recover {i : Fin (k+1)} {c : RankValue i.val → RankValue obs.val}
    (P : UnarySource ranks c) (x : RankValue i.val) :
    ∃ t ∈ recoveredTemplates ranks [i.val] obs.val (c x).val,
      normalOuter (detach t) = normalOuter P.outer := by
  obtain ⟨t,hi,he,hv⟩ := compile_source ranks (unaryInput x) [i.val] obs.val
    P.outer (P.ready x) P.oneCall P.params
  have eq := Option.some.inj (he.symm.trans (P.agrees x))
  exact ⟨t,eq ▸ hv,inline_normal ranks _ _ _ (P.ready x) hi⟩

namespace SemanticDecoder
variable (A : SemanticDecoder ops obs)

theorem adequate_of_unary_sources (Q : RankedSources ops ranks b)
    (values : ∀ i (x : RankValue i.val) (hx : Generated ops i x), A.value i x = some ⟨x,hx⟩)
    (operations : ∀ f (hf : f ∈ ops),
      A.operation f.out f.profile (normalOuter (Q.source f hf).outer) = some ⟨f,hf⟩)
    (unary : ∀ i (c : RankValue i.val → RankValue obs.val) (hc : LinearContext ops i obs c),
      ∃ P : UnarySource ranks c, A.context i (normalOuter P.outer) = some ⟨c,hc⟩) :
    A.Adequate Q where
  values := values
  operations := operations
  unary := by
    intro i c hc x _
    obtain ⟨P,hP⟩ := unary i c hc
    obtain ⟨t,ht,he⟩ := P.recover x
    exact ⟨t,(recoveredTemplates_exact _ _ _ _ _).mp ht |>.1,
      (recoveredTemplates_exact _ _ _ _ _).mp ht |>.2,he.symm ▸ hP⟩

variable [∀ i, DecidableEq (B i)]

theorem compiled_textLearner (Q : RankedSources ops ranks b) (H : A.Adequate Q)
    {L : Set (RankValue obs.val)} (gen : ∀ x ∈ L, Generated ops obs x)
    (sub : (termModel ops obs).Substitutable L)
    {K : Finset (RankValue obs.val)}
    (hk : CharSample (fun D => (((A.extract ranks b).family.ofSample D).reconstruct D).lang) id L K)
    (hne : K.Nonempty) (size : RankValue obs.val → Nat) :
    TxtExOn (A.machine Q).charts.machine.hyp (A.machine Q).charts.machine.lang L ∧
      ∃ s, SemanticLock (A.machine Q).charts.machine.hyp (A.machine Q).charts.machine.lang L s ∧
        (s.map size).sum ≤ 2 * ∑ x ∈ K, size x :=
  (A.machine Q).textLearner ((A.extract ranks b).complete (A.extract_complete Q H)) gen sub hk hne size

end SemanticDecoder
end P11.GroundTrees.MarkerDecoder
