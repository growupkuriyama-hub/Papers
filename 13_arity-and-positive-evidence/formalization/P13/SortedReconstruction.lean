import P13.SortedLearningLaw
import P13.OperatorTexts

/-! Soundness of the general sorted rule test. The mathematical
lookup relation is deliberately separate from finite enumeration. -/
namespace P13.SortedLearning

universe u v w x z
variable {I : Type u} {O : I→Type v}
variable (M : Signature.{u,v,w,x} O)

inductive FromTests (c : O M.root→O M.root) (K : Set (O M.root)) :
    {i : I} → O i → O i → Prop
  | node {n : ℕ} {src : Fin n→I} {dst : I} {p : M.Op n src dst}
      {a : O dst} {names values : (j : Fin n)→O (src j)}
      (test : M.Test c K a (M.apply p names))
      (kids : ∀ j, FromTests c K (names j) (values j)) :
      FromTests c K a (M.apply p values)

def TestLanguage (c : O M.root→O M.root) (K : Set (O M.root)) : Set (O M.root) :=
  {w | ∃ x, c x∈K ∧ FromTests M c K x w}

theorem FromTests.sound {c : O M.root→O M.root} {K L : Set (O M.root)}
    (hK : K⊆L) (hC : M.DataOK c L) (hL : M.Promise L)
    {i : I} {a b : O i} (d : FromTests M c K a b) : M.Equiv L a b := by
  induction d with
  | node test children ih =>
    exact Signature.Equiv.trans M (Signature.Test.sound M hK hC hL test) (M.equiv_apply _ ih)

theorem test_language_sound {c : O M.root→O M.root} {K L : Set (O M.root)}
    (hK : K⊆L) (hC : M.DataOK c L) (hL : M.Promise L) :
    TestLanguage M c K⊆L := by
  rintro w ⟨x,hX,t⟩
  have he := FromTests.sound M hK hC hL t
  have hw : x∈L := (hC _).mp (hK hX)
  simpa only [M.identity_fill] using (he.2 M.identity).mp (by simpa only [M.identity_fill] using hw)

structure Production (N : I→Type z) (i : I) where
  rank : ℕ
  src : Fin rank→I
  op : M.Op rank src i
  children : (j : Fin rank)→N (src j)

structure Grammar where
  Label : I→Type z
  start : Label M.root
  rules : ∀ {i}, Label i→Set (Production M Label i)

namespace Grammar
variable {M} (G : Grammar.{u,v,w,x,z} M)

inductive Parses : {i : I} → G.Label i → O i → Prop
  | node {i : I} {X : G.Label i} {p : Production M G.Label i} (hp : p∈G.rules X)
      {values : ∀ j, O (p.src j)} (kids : ∀ j, Parses (p.children j) (values j)) :
      Parses X (M.apply p.op values)

def lang : Set (O M.root) := {w | G.Parses G.start w}

abbrev AllLabels := Sigma G.Label
abbrev AllRules := (X : AllLabels G) × Production M G.Label X.1

structure FinitePresentation where
  labels : Finset (AllLabels G)
  table : Finset (AllRules G)
  labels_complete : ∀ i (X : G.Label i), ⟨i,X⟩∈labels
  table_exact : ∀ (r : AllRules G), r∈table ↔ r.2∈G.rules r.1.2

/-- Chosen names need only appear in the same context and type
as their yields. They need not be derivable in the grammar. -/
structure Names where
  name : ∀ {i}, G.Label i→O i
  context : ∀ {i}, G.Label i→M.Ctx i
  start_context : context G.start=M.identity
  name_accepted : ∀ i (X : G.Label i), M.fill (context X) (name X)∈G.lang
  yields_accepted : ∀ i (X : G.Label i) (w : O i), G.Parses X w →
    M.fill (context X) w∈G.lang
  yields_type : ∀ i (X : G.Label i) (w : O i), G.Parses X w → M.ty w=M.ty (name X)

variable {G}

theorem Names.yield_equiv (D : Names G) (h : M.Promise G.lang)
    {i : I} {X : G.Label i} {w : O i} (p : G.Parses X w) :
    M.Equiv G.lang w (D.name X) :=
  h (D.yields_type i X w p) ⟨_,D.yields_accepted i X w p,D.name_accepted i X⟩

def Names.labelExample (D : Names G) (c : O M.root→O M.root) (X : AllLabels G) :=
  c (M.fill (D.context X.2) (D.name X.2))

def Names.ruleExample (D : Names G) (c : O M.root→O M.root) (r : AllRules G) :=
  c (M.fill (D.context r.1.2) (M.apply r.2.op (fun j => D.name (r.2.children j))))

def Names.witnesses [DecidableEq (O M.root)] (D : Names G) (P : FinitePresentation G)
    (c : O M.root→O M.root) : Finset (O M.root) :=
  (P.labels.image (D.labelExample c)) ∪ (P.table.image (D.ruleExample c))

variable (G)

theorem rule_names_equiv (D : Names G) (hSub : M.Promise G.lang) {i : I}
    {X : G.Label i} {p : Production M G.Label i} (hp : p∈G.rules X)
    (productive : ∀ i (X : G.Label i), ∃ w, G.Parses X w) :
    M.Equiv G.lang (M.apply p.op (fun j => D.name (p.children j))) (D.name X) := by
  classical
  choose values hV using (fun j => productive (p.src j) (p.children j))
  have ha := M.equiv_apply p.op (fun j => D.yield_equiv hSub (hV j))
  have hb := D.yield_equiv hSub (Parses.node hp hV)
  exact Signature.Equiv.trans M (Signature.Equiv.symm M ha) hb

theorem witnesses_subset [DecidableEq (O M.root)] (D : Names G) (P : FinitePresentation G)
    (c : O M.root→O M.root) (hC : M.DataOK c G.lang) (hSub : M.Promise G.lang)
    (productive : ∀ i (X : G.Label i), ∃ w, G.Parses X w) :
    (D.witnesses P c : Set (O M.root))⊆G.lang := by
  intro w hw
  change w∈D.witnesses P c at hw
  rw [Names.witnesses,Finset.mem_union] at hw
  rcases hw with h|h
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp h
    exact (hC _).mpr (D.name_accepted _ _)
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    have he := rule_names_equiv G D hSub ((P.table_exact r).mp hr) productive
    exact (hC _).mpr ((he.2 (D.context r.1.2)).mpr (D.name_accepted _ _))

theorem witnesses_include [DecidableEq (O M.root)] (D : Names G) (P : FinitePresentation G)
    (c : O M.root→O M.root) (hSub : M.Promise G.lang)
    (productive : ∀ i (X : G.Label i), ∃ w, G.Parses X w)
    {K : Set (O M.root)} (hK : (D.witnesses P c : Set (O M.root))⊆K) :
    G.lang⊆TestLanguage M c K := by
  have hRule {i : I} {X : G.Label i} {p : Production M G.Label i} (hp : p∈G.rules X) :
      M.Test c K (D.name X) (M.apply p.op (fun j => D.name (p.children j))) := by
    have hl : (⟨i,X⟩ : AllLabels G)∈P.labels := P.labels_complete i X
    have hr : (⟨⟨i,X⟩,p⟩ : AllRules G)∈P.table := (P.table_exact _).mpr hp
    refine ⟨(rule_names_equiv G D hSub hp productive).1.symm,D.context X,?_,?_⟩
    · exact hK (Finset.mem_union_left _ (Finset.mem_image_of_mem (D.labelExample c) hl))
    · exact hK (Finset.mem_union_right _ (Finset.mem_image_of_mem (D.ruleExample c) hr))
  have from_parse {i : I} {X : G.Label i} {w : O i} (h : G.Parses X w) :
      FromTests M c K (D.name X) w := by
    induction h with
    | node hp kids ih => exact FromTests.node (hRule hp) ih
  intro w hw
  refine ⟨D.name G.start,?_,from_parse hw⟩
  have hE : c (M.fill (D.context G.start) (D.name G.start))∈K :=
    hK (Finset.mem_union_left _ (Finset.mem_image_of_mem (D.labelExample c) (P.labels_complete _ G.start)))
  simpa only [D.start_context,M.identity_fill] using hE

theorem witnesses_characteristic [DecidableEq (O M.root)]
    (D : Names G) (P : FinitePresentation G) (c : O M.root→O M.root)
    (hC : M.DataOK c G.lang) (hSub : M.Promise G.lang)
    (productive : ∀ i (X : G.Label i), ∃ w, G.Parses X w) :
    P11.CharSample (TestLanguage M c) id G.lang (D.witnesses P c : Set (O M.root)) := by
  refine ⟨(D.witnesses P c).finite_toSet,witnesses_subset G D P c hC hSub productive,?_⟩
  intro K _ hK hKL
  exact Set.Subset.antisymm (test_language_sound M hKL hC hSub)
    (witnesses_include G D P c hSub productive hK)

end Grammar
end P13.SortedLearning
