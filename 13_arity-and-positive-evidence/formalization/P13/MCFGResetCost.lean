import P13.MCFGHeight

/-! The local cost of a postorder reset is charged to a short
*successful use of the original rule*, not to a typed or tested
shortest yield. All trees used here are ordinary grammar trees. -/
namespace P13.MCFG

universe u v
variable {A : Type u} {N : Type v}

structure ShortPlan (G : Grammar A N) where
  tree : ∀ X, Tree G X
  least : ∀ X (t : Tree G X), (tree X).weight ≤ t.weight

namespace ShortPlan

variable {G : Grammar A N}

def τ (P : ShortPlan G) (X : N) : ℕ := (P.tree X).weight

theorem τ_positive (P : ShortPlan G) (X : N) : 0<P.τ X := (P.tree X).weight_positive

theorem exists_of_productive (h : ∀ X, Nonempty (Tree G X)) :
    Nonempty (ShortPlan G) := by
  classical
  have weights (X : N) : ∃ n, ∃ a : Tree G X, a.weight=n := by
    obtain ⟨a⟩ := h X
    exact ⟨a.weight,a,rfl⟩
  choose tree hTree using (fun X => Nat.find_spec (weights X))
  refine ⟨⟨tree,fun X a => ?_⟩⟩
  change (tree X).weight ≤ a.weight
  rw [hTree X]
  exact Nat.find_min' (weights X) ⟨a,rfl⟩

def resetChildren (P : ShortPlan G) {X : N}
    (r : Shape A N G.fan X) (hr : r∈G.rules X) : Tree G X :=
  .node r hr (fun i => P.tree (r.child i))

def ruleWeight (P : ShortPlan G) {X : N} (r : Shape A N G.fan X) : ℕ :=
  letters (List.ofFn r.template.body).flatten + (List.ofFn fun i => P.τ (r.child i)).sum

theorem resetChildren_weight (P : ShortPlan G) {X : N}
    (r : Shape A N G.fan X) (hr : r∈G.rules X) :
    (P.resetChildren r hr).weight=P.ruleWeight r :=
  Tree.node_weight r hr _

theorem ruleWeight_le_of_use (P : ShortPlan G) {X : N}
    (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) :
    P.ruleWeight r ≤ (Tree.node r hr kids).weight := by
  change (_ : ℕ) ≤ P13.TupleContext.totalLength (Tree.node r hr kids).eval
  rw [Tree.node_weight]
  simp only [ruleWeight,List.sum_ofFn]
  exact Nat.add_le_add_left (Finset.sum_le_sum
    (fun i _ => P.least (r.child i) (kids i))) _

end ShortPlan

/-- An occurrence of a particular legal rule, at any depth. The
actual children at that occurrence are not fixed in advance. -/
inductive Uses {G : Grammar A N} {X : N} (r : Shape A N G.fan X) :
    {Y : N} → Tree G Y → Prop
  | root (h : r∈G.rules X) (kids : (i : Fin r.rank) → Tree G (r.child i)) :
      Uses r (.node r h kids)
  | down {Y : N} {q : Shape A N G.fan Y} {h : q∈G.rules Y}
      {kids : (i : Fin q.rank) → Tree G (q.child i)} (i : Fin q.rank) :
      Uses r (kids i) → Uses r (.node q h kids)

theorem Uses.local_weight_le {G : Grammar A N} {X Y : N}
    {r : Shape A N G.fan X} {t : Tree G Y} (h : Uses r t) (P : ShortPlan G) :
    P.ruleWeight r ≤ t.weight := by
  induction h with
  | root h kids => exact P.ruleWeight_le_of_use r h kids
  | @down Y q h kids i sub ih => exact ih.trans (Tree.child_weight_le q h kids i)

/-- Rule thickness at a start symbol, used only as an upper bound.
A short successful parse is required separately for every rule. -/
def ThicknessLE (G : Grammar A N) (start : N) (T : ℕ) : Prop :=
  ∀ X (r : Shape A N G.fan X), r∈G.rules X → ∃ t : Tree G start, Uses r t ∧ t.weight≤T

theorem ShortPlan.ruleWeight_le_thickness {G : Grammar A N}
    (P : ShortPlan G) {start : N} {T : ℕ} (h : ThicknessLE G start T) {X : N}
    (r : Shape A N G.fan X) (hr : r∈G.rules X) :
    P.ruleWeight r≤T := by
  obtain ⟨t,ht,hT⟩ := h X r hr
  exact (ht.local_weight_le P).trans hT

theorem ShortPlan.τ_le_thickness {G : Grammar A N}
    (P : ShortPlan G) {start : N} {T : ℕ} (h : ThicknessLE G start T) (X : N) :
    P.τ X≤T := by
  cases P.tree X with
  | node r hr kids =>
    have hmin := P.least X (P.resetChildren r hr)
    rw [P.resetChildren_weight] at hmin
    exact hmin.trans (P.ruleWeight_le_thickness h r hr)

namespace ShortPlan

variable {G : Grammar A N}

def debit (P : ShortPlan G) {X : N} (r : Shape A N G.fan X) : ℕ :=
  P.ruleWeight r - P.τ X

theorem local_reset_balance (P : ShortPlan G) {X : N}
    (r : Shape A N G.fan X) (hr : r∈G.rules X) :
    (P.resetChildren r hr).weight = (P.tree X).weight + P.debit r := by
  have h := P.least X (P.resetChildren r hr)
  rw [P.resetChildren_weight]
  unfold debit
  change P.ruleWeight r = P.τ X + (P.ruleWeight r - P.τ X)
  change P.τ X ≤ (P.resetChildren r hr).weight at h
  rw [P.resetChildren_weight] at h
  omega

theorem debit_le_thickness (P : ShortPlan G) {start : N} {T : ℕ}
    (h : ThicknessLE G start T) {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X) :
    P.debit r≤T :=
  (Nat.sub_le ..).trans (P.ruleWeight_le_thickness h r hr)

end ShortPlan

/-- A grammar-tree context with one subtree missing. Any ordinary
derivation at the hole symbol can be plugged in. This is independent
of the NFA annotation, because intermediate resets need not pass the
slot tests. -/
inductive TreeFrame (G : Grammar A N) : N → N → Type (max u v)
  | hole (X : N) : TreeFrame G X X
  | node {X Y : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
      (kids : (i : Fin r.rank) → Tree G (r.child i)) (j : Fin r.rank)
      (inner : TreeFrame G (r.child j) Y) : TreeFrame G X Y

namespace TreeFrame

variable {G : Grammar A N}

def plug : {X Y : N} → TreeFrame G X Y → Tree G Y → Tree G X
  | _, _, .hole _, t => t
  | _, _, .node r hr kids i inner, t => .node r hr (Function.update kids i (inner.plug t))

private theorem update_weight_sum {X : N} (r : Shape A N G.fan X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (j : Fin r.rank)
    (b c : Tree G (r.child j)) :
    (∑ i, (Function.update kids j b i).weight) + c.weight =
      (∑ i, (Function.update kids j c i).weight) + b.weight := by
  let E := (Finset.univ : Finset (Fin r.rank))
  have hb := Finset.sum_erase_add E (fun i => (Function.update kids j b i).weight)
    (Finset.mem_univ j)
  have hc := Finset.sum_erase_add E (fun i => (Function.update kids j c i).weight)
    (Finset.mem_univ j)
  have he : ∑ i ∈ E.erase j, (Function.update kids j b i).weight =
      ∑ i ∈ E.erase j, (Function.update kids j c i).weight := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp only [Function.update_self,he] at hb
  simp only [Function.update_self] at hc
  change (∑ i ∈ E, (Function.update kids j b i).weight) + c.weight =
    (∑ i ∈ E, (Function.update kids j c i).weight) + b.weight
  omega

private theorem node_weight_sum {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) :
    (Tree.node r hr kids).weight =
      letters (List.ofFn r.template.body).flatten + ∑ i, (kids i).weight := by
  change P13.TupleContext.totalLength (Tree.node r hr kids).eval = _
  rw [Tree.node_weight,List.sum_ofFn]
  rfl

private theorem balance_add {x y a b f g l : ℕ}
    (h1 : f+b=g+a) (h2 : a+y=b+x) : l+f+y=l+g+x := by omega

/-- Linearity makes the whole-tree difference exactly the difference
in the hole. No weighted loss is duplicated or dropped by ancestors. -/
theorem plug_balance {X Y : N} (F : TreeFrame G X Y) (a b : Tree G Y) :
    (F.plug a).weight + b.weight = (F.plug b).weight + a.weight := by
  induction F with
  | hole X =>
    change a.weight + b.weight = b.weight + a.weight
    exact Nat.add_comm _ _
  | node r hr kids i inner ih =>
    change (Tree.node r hr (Function.update kids i (inner.plug a))).weight + b.weight =
      (Tree.node r hr (Function.update kids i (inner.plug b))).weight + a.weight
    rw [node_weight_sum,node_weight_sum]
    exact balance_add (update_weight_sum r kids i (inner.plug a) (inner.plug b)) (ih a b)

theorem reset_saves {X Y : N} (F : TreeFrame G X Y) (P : ShortPlan G)
    (r : Shape A N G.fan Y) (hr : r∈G.rules Y) :
    (F.plug (P.resetChildren r hr)).weight =
      (F.plug (P.tree Y)).weight + P.debit r := by
  have he := F.plug_balance (P.resetChildren r hr) (P.tree Y)
  have hd := P.local_reset_balance r hr
  omega

end TreeFrame
end P13.MCFG
