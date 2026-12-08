import P11.UnaryContextBridge
import P11.RankedPlug

namespace P11.GroundTrees.MarkerDecoder

mutual
  def alphabetDecision (ranks : Nat → Option Nat) : ∀ t, Decidable (alphabetTree ranks t)
    | .node f ts => by
      unfold alphabetTree
      split
      · letI := forestAlphabetDecision ranks ts
        infer_instance
      · infer_instance
  def forestAlphabetDecision (ranks : Nat → Option Nat) : ∀ ts, Decidable (alphabetForest ranks ts)
    | [] => isTrue trivial
    | t::ts => by
      letI := alphabetDecision ranks t
      letI := forestAlphabetDecision ranks ts
      exact inferInstanceAs (Decidable (alphabetTree ranks t ∧ alphabetForest ranks ts))
end

theorem alphabetForest_mem {ranks : Nat → Option Nat} {ts : List Tree}
    (h : alphabetForest ranks ts) {t : Tree} (ht : t ∈ ts) : alphabetTree ranks t := by
  induction ts with
  | nil => simp at ht
  | cons s ss ih =>
    rcases List.mem_cons.mp ht with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem alphabet_subtree {ranks : Nat → Option Nat} {s t : Tree}
    (hs : Subtree s t) (ht : alphabetTree ranks t) : alphabetTree ranks s := by
  induction hs with
  | refl => exact ht
  | @descend y f ts hm hh ih =>
    by_cases hf : f % 2 = 0
    · have h : ranks (f/2) = some ts.length ∧ alphabetForest ranks ts := by
        simpa [alphabetTree,hf] using ht
      exact ih (alphabetForest_mem h.2 hm)
    · have he : ts = [] := by simpa [alphabetTree,hf] using ht
      simp [he] at hm

private theorem pruneForest_length {k : Nat} {xs ys : List Tree}
    (p : PrunesForest k xs ys) : xs.length = ys.length := by
  cases p with
  | nil => rfl
  | cons p q => simp [pruneForest_length q]

mutual
  theorem alphabet_prunes {ranks : Nat → Option Nat} {k : Nat} {s t : Tree}
      (hs : Prunes k s t) (ht : alphabetTree ranks t) : alphabetTree ranks s := by
    cases hs with
    | hole i hi t =>
      simp [alphabetTree,parameter]
    | @keep f xs ys hp =>
      by_cases hf : f % 2 = 0
      · obtain ⟨hr,ha⟩ : ranks (f/2) = some ys.length ∧ alphabetForest ranks ys := by
          simpa [alphabetTree,hf] using ht
        have he : xs.length = ys.length := pruneForest_length hp
        simp [alphabetTree,hf,he,hr,alphabet_prunesForest hp ha]
      · have e : ys = [] := by simpa [alphabetTree,hf] using ht
        subst ys
        cases hp
        simp [alphabetTree,hf]
  theorem alphabet_prunesForest {ranks : Nat → Option Nat} {k : Nat} {ss ts : List Tree}
      (hs : PrunesForest k ss ts) (ht : alphabetForest ranks ts) : alphabetForest ranks ss := by
    cases hs with
    | nil => trivial
    | cons h₁ h₂ => exact ⟨alphabet_prunes h₁ ht.1,alphabet_prunesForest h₂ ht.2⟩
end

theorem alphabet_fragment {ranks : Nat → Option Nat} {k : Nat} {s t : Tree}
    (hs : Fragment k s t) (ht : alphabetTree ranks t) : alphabetTree ranks s := by
  obtain ⟨x,hx,hp⟩ := hs
  exact alphabet_prunes hp (alphabet_subtree hx ht)

/-- Rank alone checks the parameter labels, not terminal arities. This
    carrier is the actual ranked alphabet domain, with both checks. -/
abbrev LegalValue (ranks : Nat → Option Nat) (j : Nat) :=
  {x : RankValue j // alphabetTree ranks x.val}

/-- Every enumerated fragment of a legal query is legal automatically. -/
def legalChoices {ranks : Nat → Option Nat} {k i j : Nat} (hi : i ≤ k)
    (t : LegalValue ranks j) : List (LegalValue ranks i) :=
  (rankedAddressChoices k i t.val.val).attach.map fun s =>
    ⟨s.val,alphabet_fragment ((rankedAddressChoices_exact hi _ _).mp s.property) t.property⟩

theorem legalChoices_exact {ranks : Nat → Option Nat} {k i j : Nat} (hi : i ≤ k)
    (t : LegalValue ranks j) (s : LegalValue ranks i) :
    s ∈ legalChoices hi t ↔ Fragment k s.val.val t.val.val := by
  rw [← rankedAddressChoices_exact hi t.val.val s.val]
  constructor
  · intro hs
    obtain ⟨a,_,he⟩ := List.mem_map.mp hs
    exact (congrArg Subtype.val he) ▸ a.property
  · intro hs
    exact List.mem_map.mpr ⟨⟨s.val,hs⟩,List.mem_attach _ _,rfl⟩

theorem legalChoices_count {ranks : Nat → Option Nat} {k i j : Nat} (hi : i ≤ k)
    (t : LegalValue ranks j) :
    (legalChoices hi t).length ≤ nodeCount t.val.val * (nodeCount t.val.val * k + 1)^k := by
  simpa [legalChoices] using rankedAddressChoices_count k i t.val.val

mutual
  theorem alphabet_instantiate {ranks : Nat → Option Nat} {env : Nat → Option Tree}
      (H : ∀ j w, env j = some w → alphabetTree ranks w) :
      ∀ s w, alphabetTree ranks s → instantiate env s = some w → alphabetTree ranks w
    | .node f ts,w,hs,he => by
      by_cases hf : f % 2 = 0
      · obtain ⟨hn,ha⟩ : ranks (f/2) = some ts.length ∧ alphabetForest ranks ts := by
          simpa [alphabetTree,hf] using hs
        cases h : instantiateForest env ts with
        | none => simp [instantiate,hf,h] at he
        | some ws =>
          have eq : Tree.node f ws = w := by simpa [instantiate,hf,h] using he
          subst w
          have ⟨hl,hvalid⟩ := alphabet_instantiateForest H ts ws ha h
          exact (by simpa [alphabetTree,hf,hl] using And.intro hn hvalid)
      · cases ts with
        | nil => exact H _ _ (by simpa [instantiate,hf] using he)
        | cons x xs => simp [instantiate,hf] at he
  theorem alphabet_instantiateForest {ranks : Nat → Option Nat} {env : Nat → Option Tree}
      (H : ∀ j w, env j = some w → alphabetTree ranks w) :
      ∀ ss ws, alphabetForest ranks ss → instantiateForest env ss = some ws →
        ws.length = ss.length ∧ alphabetForest ranks ws
    | [],ws,_,h => by cases h; exact ⟨rfl,trivial⟩
    | s::ss,ws,hs,h => by
      cases ht : instantiate env s with
      | none => simp [instantiateForest,ht] at h
      | some t =>
        cases hu : instantiateForest env ss with
        | none => simp [instantiateForest,ht,hu] at h
        | some ts =>
          have eq : t::ts = ws := by simpa [instantiateForest,ht,hu] using h
          subst ws
          obtain ⟨hl,ha⟩ := alphabet_instantiateForest H ss ts hs.2 hu
          exact ⟨by simp [hl],alphabet_instantiate H s t hs.1 ht,ha⟩
end

def legalPlugOne {ranks : Nat → Option Nat} (s : LegalValue ranks 1) (x : LegalValue ranks 0) :
    LegalValue ranks 0 :=
  ⟨plugOne s.val x.val,alphabet_instantiate (fun j w hw => by
    by_cases hj : j = 0
    · have eq : x.val.val = w := by simpa [oneEnv,hj] using hw
      exact eq ▸ x.property
    · simp [oneEnv,hj] at hw) _ _ s.property (plugOne_spec s.val x.val)⟩

/-- On the actual ranked-alphabet carrier, readiness can be proved
    without assuming that an arbitrary arity-invalid tree is legal. -/
structure LegalUnarySource {k : Nat} {i out : Fin (k+1)}
    (ranks : Nat → Option Nat) (c : LegalValue ranks i.val → LegalValue ranks out.val) where
  outer : Outer
  ready : ∀ x : LegalValue ranks i.val, SourceReady ranks (unaryInput x.val) outer
  oneCall : (sourceInfo outer).calls.Perm (expectedProfile [i.val])
  params : (sourceInfo outer).params.Perm (List.range out.val)
  agrees : ∀ x, evalDetached (unaryInput x.val) outer = some (c x).val.val

theorem LegalUnarySource.recover {k : Nat} {i out : Fin (k+1)} {ranks : Nat → Option Nat}
    {c : LegalValue ranks i.val → LegalValue ranks out.val} (P : LegalUnarySource ranks c)
    (x : LegalValue ranks i.val) :
    ∃ t ∈ recoveredTemplates ranks [i.val] out.val (c x).val.val,
      normalOuter (detach t) = normalOuter P.outer := by
  obtain ⟨t,hi,he,hv⟩ := compile_source ranks (unaryInput x.val) [i.val] out.val
    P.outer (P.ready x) P.oneCall P.params
  have eq := Option.some.inj (he.symm.trans (P.agrees x))
  exact ⟨t,eq ▸ hv,inline_normal ranks _ _ _ (P.ready x) hi⟩

/-- A wrong terminal arity really prevents full source readiness, even
    when parameter rank is 0. This is not a parsing or marker issue. -/
theorem call_requires_legal {ranks : Nat → Option Nat} {j : Nat}
    (x : RankValue j) (as : List (Nat × Outer))
    (hx : ¬ alphabetTree ranks x.val) :
    ¬ SourceReady ranks (unaryInput x) (.call 0 as) := by
  intro h
  obtain ⟨_,_,y,hy,_,ha⟩ := h
  have e : x.val = y := Option.some.inj (by simpa [unaryInput] using hy)
  exact hx (e.symm ▸ ha)

end P11.GroundTrees.MarkerDecoder
