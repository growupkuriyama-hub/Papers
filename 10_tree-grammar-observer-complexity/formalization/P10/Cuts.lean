import P10.BigNodes

namespace P10

open scoped BigOperators
universe u v

-- A keep node protects an entire subtree. A hole selects its root, with
-- no descendant holes. A fork combines cuts of distinct children.
inductive RTG.Cut {S : Signature.{u}} {Q : Type v} (g : RTG S Q) :
    Q → Term S → Type (max u v)
  | keep {q t} (h : g.Derives q t) : Cut g q t
  | hole {q t} (h : g.Derives q t) : Cut g q t
  | fork {q f qs cs} (hr : g.rule q f qs)
      (children : ∀ i, Cut g (qs i) (cs i)) : Cut g q (.node f cs)

def RTG.Cut.holes {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} : g.Cut q t → Type (max u v)
  | .keep _ => PEmpty
  | .hole _ => PUnit
  | .fork _ children => Sigma fun i => (children i).holes

def RTG.Cut.focus {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} : (c : g.Cut q t) → c.holes → Q × Term S
  | .keep _, i => nomatch i
  | .hole _, _ => (q, t)
  | .fork _ children, i => (children i.1).focus i.2

def RTG.Cut.plug {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} : (c : g.Cut q t) → (c.holes → Term S) → Term S
  | .keep _, _ => t
  | .hole _, a => a PUnit.unit
  | @fork _ _ _ _ f _ _ _ children, a =>
    .node f fun i => (children i).plug fun h => a ⟨i,h⟩

theorem RTG.Cut.plug_derives {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} (c : g.Cut q t) (a : c.holes → Term S)
    (h : ∀ i, g.Derives (c.focus i).1 (a i)) : g.Derives q (c.plug a) := by
  induction c with
  | keep ht => exact ht
  | hole ht => exact h PUnit.unit
  | fork hr children ih => exact .node hr (fun i => ih i _ (fun j => h ⟨i,j⟩))

theorem RTG.Cut.plug_original {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} (c : g.Cut q t) : c.plug (fun i => (c.focus i).2) = t := by
  induction c with
  | keep => rfl
  | hole => rfl
  | fork hr children ih =>
    simp only [plug, focus]
    congr 1
    exact funext ih

def RTG.Cut.holeCount {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} : g.Cut q t → Nat
  | .keep _ => 0
  | .hole _ => 1
  | .fork _ cs => ∑ i, (cs i).holeCount

noncomputable def RTG.Cut.finiteHoles {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} : (c : g.Cut q t) → Fintype c.holes
  | .keep _ => inferInstanceAs (Fintype PEmpty)
  | .hole _ => inferInstanceAs (Fintype PUnit)
  | .fork _ cs =>
    letI := fun i => (cs i).finiteHoles
    inferInstanceAs (Fintype (Sigma fun i => (cs i).holes))

theorem RTG.Cut.card_holes {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} (c : g.Cut q t) :
    @Fintype.card c.holes c.finiteHoles = c.holeCount := by
  induction c with
  | keep => rfl
  | hole => rfl
  | fork hr cs ih =>
    letI := fun i => (cs i).finiteHoles
    change Fintype.card (Sigma fun i => (cs i).holes) = ∑ i, (cs i).holeCount
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => ih i

theorem RTG.Cut.focus_derives {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} (c : g.Cut q t) (i : c.holes) :
    g.Derives (c.focus i).1 (c.focus i).2 := by
  induction c with
  | keep => exact PEmpty.elim i
  | hole ht => exact ht
  | fork hr cs ih => exact ih i.1 i.2

def RTG.Cut.shellNodes {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} : g.Cut q t → Nat
  | .keep _ => t.nodes
  | .hole _ => 0
  | .fork _ cs => 1 + ∑ i, (cs i).shellNodes

theorem RTG.Cut.nodes_plug {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} (c : g.Cut q t) (a : c.holes → Term S) :
    letI := c.finiteHoles
    (c.plug a).nodes = c.shellNodes + ∑ i, (a i).nodes := by
  induction c with
  | @keep q t ht =>
    change t.nodes = t.nodes + ∑ i : PEmpty, (a i).nodes
    simp
  | hole ht =>
    change (a PUnit.unit).nodes = 0 + ∑ i : PUnit, (a i).nodes
    simp
  | fork hr cs ih =>
    letI := fun i => (cs i).finiteHoles
    simp only [plug, Term.nodes_node, shellNodes]
    change 1 + (∑ i, ((cs i).plug (fun j => a ⟨i,j⟩)).nodes) =
      (1 + ∑ i, (cs i).shellNodes) + ∑ j : Sigma (fun i => (cs i).holes), (a j).nodes
    rw [show (∑ j : Sigma (fun i => (cs i).holes), (a j).nodes) = ∑ i, ∑ j, (a ⟨i,j⟩).nodes from Fintype.sum_sigma _]
    simp_rw [ih]
    rw [Finset.sum_add_distrib, Nat.add_assoc]

theorem RTG.Cut.nodes_plug_lt {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} (c : g.Cut q t) (a b : c.holes → Term S)
    (hle : ∀ i, (a i).nodes ≤ (b i).nodes)
    (hlt : ∃ i, (a i).nodes < (b i).nodes) :
    (c.plug a).nodes < (c.plug b).nodes := by
  letI := c.finiteHoles
  rw [c.nodes_plug, c.nodes_plug]
  exact Nat.add_lt_add_left
    (Finset.sum_lt_sum (fun i _ => hle i) (by simpa using hlt)) _

def Term.BottomBig {S : Signature} (threshold : Nat) (t : Term S) : Prop :=
  threshold < t.nodes ∧ match t with
    | .node _ cs => ∀ i, (cs i).nodes ≤ threshold

theorem RTG.frontier_cut {S : Signature.{u}} {Q : Type v} {g : RTG S Q}
    {q : Q} {t : Term S} (h : g.Derives q t) (threshold : Nat) :
    ∃ c : g.Cut q t, c.holeCount = t.bigLeaves threshold ∧
      ∀ i : c.holes, (c.focus i).2.BottomBig threshold := by
  classical
  induction h with
  | @node q f qs cs hr hc ih =>
    let t := Term.node f cs
    by_cases hbig : threshold < t.nodes
    · by_cases hchild : ∃ j, threshold < (cs j).nodes
      · choose cuts hcounts hbottom using ih
        have hpos : 1 ≤ ∑ i, (cs i).bigLeaves threshold := by
          obtain ⟨j, hj⟩ := hchild
          have hj' : 1 ≤ (cs j).bigLeaves threshold := by
            generalize he : cs j = u at hj ⊢
            cases u with
            | node f' cs' =>
              simp only [Term.bigLeaves, hj, if_true]
              exact le_max_left _ _
          exact hj'.trans (Finset.single_le_sum (f := fun i => (cs i).bigLeaves threshold)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        refine ⟨.fork hr cuts, ?_, fun i => hbottom i.1 i.2⟩
        simp only [RTG.Cut.holeCount, hcounts, Term.bigLeaves, show threshold < (Term.node f cs).nodes from hbig,
          if_true, max_eq_right hpos]
      · have hsmall : ∀ i, (cs i).nodes ≤ threshold :=
          fun i => Nat.le_of_not_gt (fun h => hchild ⟨i,h⟩)
        have hb : ∀ i, (cs i).bigLeaves threshold = 0 := by
          intro i
          have hh := hsmall i
          generalize he : cs i = u at hh ⊢
          cases u with
          | node f' cs' => simp [Term.bigLeaves, Nat.not_lt.mpr hh]
        refine ⟨.hole (.node hr hc), ?_, fun _ => ⟨hbig,hsmall⟩⟩
        simp [RTG.Cut.holeCount, Term.bigLeaves, show threshold < (Term.node f cs).nodes from hbig, hb]
    · refine ⟨.keep (.node hr hc), ?_, fun i => PEmpty.elim i⟩
      simp [RTG.Cut.holeCount, Term.bigLeaves, show ¬ threshold < (Term.node f cs).nodes from hbig]

end P10
