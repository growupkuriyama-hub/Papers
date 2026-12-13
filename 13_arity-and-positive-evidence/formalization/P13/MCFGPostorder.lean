import P13.MCFGResetCost
import P13.MCFGSavingLevels

/-! A postorder trace of real grammar trees. Marks are a disjoint
frontier of subtrees: at a reset node, every older mark below it is
discarded. All siblings of the current child keep their tree labels. -/
namespace P13.MCFG

universe u v
variable {A : Type u} {N : Type v}

namespace Tree

variable {G : Grammar A N}

def height : {X : N} → Tree G X → ℕ
  | _, .node r _ kids => 1+(List.ofFn fun i : Fin r.rank => (kids i).height).foldr max 0

theorem height_positive {X : N} (t : Tree G X) : 0<t.height := by
  cases t
  unfold height
  omega

private theorem le_fold_max {n : ℕ} {ns : List ℕ} (h : n∈ns) : n≤ns.foldr max 0 := by
  induction ns with
  | nil => simp at h
  | cons a ns ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem child_height_lt {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (i : Fin r.rank) :
    (kids i).height < (Tree.node r hr kids).height := by
  have h := le_fold_max (List.mem_ofFn.mpr ⟨i,rfl⟩ :
    (kids i).height ∈ List.ofFn fun j => (kids j).height)
  change _ < 1 + (List.ofFn fun j => (kids j).height).foldr max 0
  omega

end Tree

namespace TreeFrame

variable {G : Grammar A N}

def comp : {X Y Z : N} → TreeFrame G X Y → TreeFrame G Y Z → TreeFrame G X Z
  | _, _, _, .hole _, F => F
  | _, _, _, .node r h ks i inner, F => .node r h ks i (inner.comp F)

theorem plug_comp {X Y Z : N} (E : TreeFrame G X Y) (F : TreeFrame G Y Z) (t : Tree G Z) :
    (E.comp F).plug t = E.plug (F.plug t) := by
  induction E with
  | hole => rfl
  | node r hr ks i inner ih =>
    change Tree.node r hr (Function.update ks i ((inner.comp F).plug t)) =
      Tree.node r hr (Function.update ks i (inner.plug (F.plug t)))
    rw [ih]

end TreeFrame

/-- A reset mark replaces the entire subtree and does not store any
nested marks. Thus the inserted mass counts only disjoint maximal
reset subtrees. -/
inductive Overlay (G : Grammar A N) : N → Type (max u v)
  | original {X : N} (t : Tree G X) : Overlay G X
  | fixed (X : N) : Overlay G X
  | node {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
      (kids : (i : Fin r.rank) → Overlay G (r.child i)) : Overlay G X

/-- Paired original and reset frontier. A fixed overlay only stores
the nonterminal; this witness retains the exact original subtree
which it replaced, including all old component words. -/
inductive Overlay.Aligned (G : Grammar A N) :
    {X : N} → Tree G X → Overlay G X → Type (max u v)
  | untouched {X : N} (t : Tree G X) : Aligned G t (.original t)
  | replaced {X : N} (t : Tree G X) : Aligned G t (.fixed X)
  | branch {X : N} {r : Shape A N G.fan X} {hr : r∈G.rules X}
      {ks : (j : Fin r.rank) → Tree G (r.child j)}
      {os : (j : Fin r.rank) → Overlay G (r.child j)}
      (children : ∀ j, Aligned G (ks j) (os j)) :
    Aligned G (Tree.node r hr ks) (Overlay.node r hr os)

namespace Overlay

variable {G : Grammar A N}

def material (P : ShortPlan G) : {X : N} → Overlay G X → Tree G X
  | _, .original t => t
  | _, .fixed X => P.tree X
  | _, .node r hr kids => .node r hr fun i => (kids i).material P

def mass (P : ShortPlan G) : {X : N} → Overlay G X → ℕ
  | _, .original _ => 0
  | _, .fixed X => P.τ X
  | _, .node r _ kids => (List.ofFn fun i : Fin r.rank => (kids i).mass P).sum

theorem material_updated (P : ShortPlan G) {X : N}
    (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (os : (i : Fin r.rank) → Overlay G (r.child i)) (i : Fin r.rank) (o : Overlay G (r.child i)) :
    (Overlay.node r hr (Function.update os i o)).material P =
      Tree.node r hr (Function.update (fun j => (os j).material P) i (o.material P)) := by
  exact congrArg (Tree.node r hr) (by
    funext j
    by_cases h : j=i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h])

end Overlay

variable {G : Grammar A N}

inductive ResetVisit (P : ShortPlan G) (X : N) : Tree G X → ℕ → Tree G X → Prop
  | atNode {Y : N} (F : TreeFrame G X Y) (r : Shape A N G.fan Y) (hr : r∈G.rules Y) :
      ResetVisit P X (F.plug (P.resetChildren r hr)) (P.debit r) (F.plug (P.tree Y))

namespace ResetVisit

variable {P : ShortPlan G} {X Y : N} {a b : Tree G Y} {d : ℕ}

theorem balance (h : ResetVisit P Y a d b) : a.weight=b.weight+d := by
  cases h with
  | atNode F r hr => exact F.reset_saves P r hr

theorem debit_bound {root : N} {T : ℕ} (h : ResetVisit P Y a d b)
    (hT : ThicknessLE G root T) : d≤T := by
  cases h with
  | atNode F r hr => exact P.debit_le_thickness hT r hr

theorem lift (F : TreeFrame G X Y) (h : ResetVisit P Y a d b) :
    ResetVisit P X (F.plug a) d (F.plug b) := by
  cases h with
  | atNode E r hr =>
    rw [←F.plug_comp,←F.plug_comp]
    exact .atNode (F.comp E) r hr

end ResetVisit

/-- States are the actual post-visit overlays (the initial tree is
stored separately). A zero debit still denotes a real reset. -/
inductive ResetWalk (P : ShortPlan G) (X : N) :
    Tree G X → List (Overlay G X × ℕ) → Tree G X → Prop
  | nil (t : Tree G X) : ResetWalk P X t [] t
  | cons {a b : Tree G X} {o : Overlay G X} {d : ℕ} {os : List (Overlay G X×ℕ)} :
      ResetVisit P X a d (o.material P) →
      ResetWalk P X (o.material P) os b → ResetWalk P X a ((o,d)::os) b

namespace ResetWalk

variable {P : ShortPlan G} {X Y : N}
variable {a b c : Tree G X} {ps qs : List (Overlay G X × ℕ)}

theorem append (h : ResetWalk P X a ps b) (h' : ResetWalk P X b qs c) :
    ResetWalk P X a (ps++qs) c := by
  induction h with
  | nil => exact h'
  | cons hVisit hTail ih => exact .cons hVisit (ih h')

theorem map_frame {a b : Tree G Y} {os : List (Overlay G Y × ℕ)}
    (h : ResetWalk P Y a os b) (F : TreeFrame G X Y)
    (place : Overlay G Y → Overlay G X)
    (same : ∀ o, (place o).material P = F.plug (o.material P)) :
    ResetWalk P X (F.plug a) (os.map fun s => (place s.1,s.2)) (F.plug b) := by
  induction h with
  | nil t => exact .nil (F.plug t)
  | @cons a b o d os hVisit hTail ih =>
    change ResetWalk P X (F.plug a) ((place o,d):: os.map (fun s => (place s.1,s.2))) (F.plug b)
    have hv := hVisit.lift F
    rw [←same] at hv ih
    exact .cons hv ih

theorem sum_balance (h : ResetWalk P X a ps b) :
    a.weight = b.weight + (ps.map Prod.snd).sum := by
  induction h with
  | nil t => simp
  | cons hVisit hTail ih =>
    have h := hVisit.balance
    simp only [List.map_cons,List.sum_cons]
    omega

theorem debits_le (h : ResetWalk P X a ps b) {start : N} {T : ℕ}
    (hT : ThicknessLE G start T) : ∀ d∈ps.map Prod.snd, d≤T := by
  induction h with
  | nil t => simp
  | cons hVisit hTail ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hVisit.debit_bound hT
    · exact ih d hd

end ResetWalk

private def early {X : N} (_P : ShortPlan G) (r : Shape A N G.fan X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (done : Finset (Fin r.rank)) :
    (i : Fin r.rank) → Overlay G (r.child i) :=
  fun i => if i∈done then .fixed (r.child i) else .original (kids i)

private def partly {X : N} (P : ShortPlan G) (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (done : Finset (Fin r.rank)) : Tree G X :=
  (Overlay.node r hr (early P r kids done)).material P

private theorem early_insert {X : N} (P : ShortPlan G) (r : Shape A N G.fan X)
    (ks : (i : Fin r.rank) → Tree G (r.child i)) (done : Finset (Fin r.rank)) (i : Fin r.rank) :
    Function.update (early P r ks done) i (.fixed (r.child i))=early P r ks (insert i done) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [early]
  · simp [early,Function.update_of_ne h,h]

private theorem parent_mass_bound {X : N} (P : ShortPlan G) (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (ks : (i : Fin r.rank) → Tree G (r.child i)) (done : Finset (Fin r.rank))
    (i : Fin r.rank) (o : Overlay G (r.child i)) :
    (Overlay.node r hr (Function.update (early P r ks done) i o)).mass P ≤ P.ruleWeight r + o.mass P := by
  change (List.ofFn fun j =>
    ((Function.update (early P r ks done) i o) j).mass P).sum ≤ _
  rw [List.sum_ofFn]
  have hstep (j : Fin r.rank) :
      ((Function.update (early P r ks done) i o) j).mass P ≤
      P.τ (r.child j) + if j=i then o.mass P else 0 := by
    by_cases h : j=i
    · subst j
      simp only [Function.update_self,if_true]
      omega
    · rw [Function.update_of_ne h,if_neg h,Nat.add_zero]
      unfold early
      split <;> simp [Overlay.mass]
  calc
    _ ≤ ∑ j, (P.τ (r.child j) + if j=i then o.mass P else 0) :=
      Finset.sum_le_sum (fun j _ => hstep j)
    _ = (∑ j, P.τ (r.child j)) + o.mass P := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ _ := by unfold ShortPlan.ruleWeight; rw [List.sum_ofFn]; omega

private def aligned_parent {X : N} (P : ShortPlan G) (r : Shape A N G.fan X)
    (hr : r∈G.rules X) (ks : (i : Fin r.rank) → Tree G (r.child i))
    (done : Finset (Fin r.rank)) (i : Fin r.rank) {o : Overlay G (r.child i)}
    (h : Overlay.Aligned G (ks i) o) :
    Overlay.Aligned G (Tree.node r hr ks)
      (Overlay.node r hr (Function.update (early P r ks done) i o)) := by
  refine .branch fun j => ?_
  by_cases hj : j=i
  · subst j
    rw [Function.update_self]
    exact h
  · rw [Function.update_of_ne hj]
    unfold early
    split
    · exact .replaced _
    · exact .untouched _

/-- Exact debit schedule of the original tree: concatenate the
children's schedules in index order, then debit the parent. -/
def ShortPlan.debits (P : ShortPlan G) : {X : N} → Tree G X → List ℕ
  | _, .node r _ kids =>
      (List.ofFn fun i : Fin r.rank => P.debits (kids i)).flatten ++ [P.debit r]

private theorem process_children {X start : N} {T : ℕ} (P : ShortPlan G)
    (hT : ThicknessLE G start T) (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (ks : (i : Fin r.rank) → Tree G (r.child i))
    (sub : ∀ i, ∃ os : List (Overlay G (r.child i)×ℕ),
      ResetWalk P (r.child i) (ks i) os (P.tree (r.child i)) ∧
      (∀ z∈os, z.1.mass P ≤ (ks i).height*T) ∧ os.length=(ks i).nodes ∧
      os.map Prod.snd=P.debits (ks i) ∧
      (∀ z∈os, Nonempty (Overlay.Aligned G (ks i) z.1)))
    (todo : List (Fin r.rank)) (done : Finset (Fin r.rank))
    (unique : todo.Nodup) (ready : ∀ i∈todo, i∉done) :
    ∃ trace : List (Overlay G X×ℕ),
      ResetWalk P X (partly P r hr ks done) trace (partly P r hr ks (done ∪ todo.toFinset)) ∧
      (∀ z∈trace, z.1.mass P ≤ (Tree.node r hr ks).height*T) ∧
      trace.length=(todo.map fun i => (ks i).nodes).sum ∧
      trace.map Prod.snd=(todo.map fun i => P.debits (ks i)).flatten ∧
      (∀ z∈trace, Nonempty (Overlay.Aligned G (Tree.node r hr ks) z.1)) := by
  classical
  induction todo generalizing done with
  | nil => simp only [List.toFinset_nil,Finset.union_empty,List.map_nil,List.sum_nil]
           exact ⟨[],.nil _,by simp,rfl,rfl,by simp⟩
  | cons i todo ih =>
    have hReady : i∉done := ready i List.mem_cons_self
    have hu := List.nodup_cons.mp unique
    have htReady (j : Fin r.rank) (hj : j∈todo) : j∉insert i done := by
      have hne : j≠i := fun h => hu.1 (h ▸ hj)
      exact fun h => (ready j (List.mem_cons_of_mem _ hj))
        ((Finset.mem_insert.mp h).resolve_left hne)
    obtain ⟨rest,hRest,hBoundRest,hLenRest,hDebitsRest,hAlignRest⟩ := ih (insert i done) hu.2 htReady
    obtain ⟨first,hFirst,hBoundFirst,hLenFirst,hDebitsFirst,hAlignFirst⟩ := sub i
    let os := early P r ks done
    let E : TreeFrame G X (r.child i) :=
      .node r hr (fun j => (os j).material P) i (.hole _)
    let liftChild (o : Overlay G (r.child i)) := Overlay.node r hr (Function.update os i o)
    have hm (o) : (liftChild o).material P=E.plug (o.material P) :=
      Overlay.material_updated P r hr os i o
    have hs : E.plug (ks i)=partly P r hr ks done := by
      have he : (os i).material P=ks i := by simp [os,early,hReady,Overlay.material]
      change Tree.node r hr (Function.update (fun j => (os j).material P) i (ks i)) =
        Tree.node r hr (fun j => (os j).material P)
      apply congrArg (Tree.node r hr)
      funext j
      by_cases hji : j=i
      · subst j
        rw [Function.update_self,he]
      · rw [Function.update_of_ne hji]
    have he : E.plug (P.tree (r.child i))=partly P r hr ks (insert i done) := by
      have hh := hm (Overlay.fixed (r.child i))
      change (Overlay.node r hr (Function.update (early P r ks done) i (Overlay.fixed (r.child i)))).material P =
        E.plug (P.tree (r.child i)) at hh
      rw [early_insert] at hh
      exact hh.symm
    have hf := hFirst.map_frame E liftChild hm
    rw [hs,he] at hf
    have hSet : (insert i done) ∪ todo.toFinset = done ∪ (i::todo).toFinset := by
      ext j
      simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
      tauto
    rw [hSet] at hRest
    refine ⟨first.map (fun z => (liftChild z.1,z.2)) ++ rest,hf.append hRest,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        calc
          _ ≤ P.ruleWeight r + w.1.mass P := parent_mass_bound P r hr ks done i _
          _ ≤ T + (ks i).height*T :=
            Nat.add_le_add (P.ruleWeight_le_thickness hT r hr) (hBoundFirst w hw)
          _ = ((ks i).height+1)*T := by rw [Nat.succ_mul,Nat.add_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ (Tree.child_height_lt r hr ks i)
      · exact hBoundRest z hz
    · simp only [List.length_append,List.length_map,hLenFirst,hLenRest,List.map_cons,List.sum_cons]
    · rw [List.map_append,List.map_map,List.map_cons,List.flatten_cons]
      change first.map Prod.snd ++ rest.map Prod.snd = _
      rw [hDebitsFirst,hDebitsRest]
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        obtain ⟨h⟩ := hAlignFirst w hw
        exact ⟨aligned_parent P r hr ks done i h⟩
      · exact hAlignRest z hz

/-- Visit all children in index order, then visit their parent.
Each internal visit is instantiated as a reset inside a real
ordinary tree context. The trace contains no fictitious step at
a child boundary. -/
theorem actual_postorder_aligned {X start : N} {T : ℕ} (P : ShortPlan G)
    (hT : ThicknessLE G start T) (t : Tree G X) :
    ∃ os : List (Overlay G X × ℕ), ResetWalk P X t os (P.tree X) ∧
      (∀ z∈os, z.1.mass P ≤ t.height*T) ∧ os.length=t.nodes ∧
      os.map Prod.snd=P.debits t ∧
      (∀ z∈os, Nonempty (Overlay.Aligned G t z.1)) := by
  classical
  induction t with
  | node r hr ks ih =>
    obtain ⟨os,hWalk,hFront,hCnt,hDebits,hAlign⟩ :=
      process_children P hT r hr ks ih (List.finRange r.rank) ∅
        (List.nodup_finRange _) (by simp)
    have hs : partly P r hr ks ∅=Tree.node r hr ks := by
      simp [partly,early,Overlay.material]
    have he : partly P r hr ks ((∅ : Finset (Fin r.rank)) ∪ (List.finRange r.rank).toFinset) =
        P.resetChildren r hr := by
      have hAll : (List.finRange r.rank).toFinset = Finset.univ := by ext i; simp
      simp [hAll,partly,early,Overlay.material,ShortPlan.resetChildren]
    rw [hs,he] at hWalk
    have rootStep : ResetVisit P _ (P.resetChildren r hr) (P.debit r) (P.tree _) :=
      .atNode (.hole _) r hr
    have hEnd : ResetWalk P _ (P.resetChildren r hr)
        [(Overlay.fixed _,P.debit r)] (P.tree _) := .cons rootStep (.nil _)
    refine ⟨os++_,hWalk.append hEnd,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hFront z hz
      · rw [List.mem_singleton.mp hz]
        exact (P.τ_le_thickness hT _).trans
          (by simpa using Nat.mul_le_mul_right T (Tree.height_positive (Tree.node r hr ks)))
    · simp only [List.length_append,List.length_singleton,hCnt,Tree.nodes]
      rw [List.ofFn_eq_map,Nat.add_comm]
    · simp only [List.map_append,List.map_cons,List.map_nil,hDebits,ShortPlan.debits]
      rw [List.ofFn_eq_map]

    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hAlign z hz
      · rw [List.mem_singleton.mp hz]
        exact ⟨.replaced _⟩

theorem actual_postorder {X start : N} {T : ℕ} (P : ShortPlan G)
    (hT : ThicknessLE G start T) (t : Tree G X) :
    ∃ os : List (Overlay G X × ℕ), ResetWalk P X t os (P.tree X) ∧
      (∀ z∈os, z.1.mass P ≤ t.height*T) ∧ os.length=t.nodes ∧
      os.map Prod.snd=P.debits t := by
  obtain ⟨os,hw,hb,hl,hd,_⟩ := actual_postorder_aligned P hT t
  exact ⟨os,hw,hb,hl,hd⟩

theorem ResetWalk.level_attained {P : ShortPlan G} {X : N} {a b : Tree G X}
    {ps : List (Overlay G X×ℕ)} (h : ResetWalk P X a ps b) (base x : ℕ) :
    x∈Savings.levels base (ps.map Prod.snd) ↔
      x=base ∨ ∃ z∈ps, x+(z.1.material P).weight=base+a.weight := by
  induction h generalizing base with
  | nil t => simp [Savings.levels]
  | @cons a b o d os hVisit hRest ih =>
    have hbal := hVisit.balance
    rw [List.map_cons,Savings.levels,List.mem_cons,ih]
    constructor
    · rintro (rfl | eq | ⟨z,hz,he⟩)
      · exact .inl rfl
      · exact .inr ⟨(o,d),List.mem_cons_self,by change x+(o.material P).weight=base+a.weight; omega⟩
      · exact .inr ⟨z,List.mem_cons_of_mem _ hz,by omega⟩
    · rintro (rfl | ⟨z,hz,he⟩)
      · exact .inl rfl
      · rcases List.mem_cons.mp hz with rfl | hz
        · change x+(o.material P).weight=base+a.weight at he
          exact .inr (.inl (by omega))
        · exact .inr (.inr ⟨z,hz,by omega⟩)

/-- Lemma 4.4: the emitted states are real trees, one reset per
postorder visit. Its distinct savings and sharp greatest-level
property apply to the actual emitted weights, and the frontier
mass is bounded by height times ordinary rule thickness. -/
theorem postorder_savings {X start : N} {T : ℕ} (P : ShortPlan G)
    (hT : ThicknessLE G start T) (t : Tree G X) :
    ∃ os : List (Overlay G X×ℕ),
      ResetWalk P X t os (P.tree X) ∧ os.length=t.nodes ∧
      os.map Prod.snd=P.debits t ∧ (∀ z∈os, z.1.mass P≤t.height*T) ∧
      (∀ d∈os.map Prod.snd, d≤T) ∧
      (let ls := Savings.levels 0 (os.map Prod.snd)
       (∀ x, x∈ls ↔ x=0 ∨ ∃ z∈os, x+(z.1.material P).weight=t.weight) ∧
       t.weight≤ls.toFinset.card*T ∧
       ∀ k<t.weight, ∃ x, x∈ls ∧ x≤k ∧ k<x+T ∧ ∀ y∈ls, y≤k → y≤x) := by
  obtain ⟨os,hWalk,hFront,hLen,hDebits⟩ := actual_postorder P hT t
  have hD := hWalk.debits_le hT
  have hR := P.τ_le_thickness hT X
  have hSum : (os.map Prod.snd).sum + P.τ X = t.weight := by
    simpa only [ShortPlan.τ,Nat.add_comm] using hWalk.sum_balance.symm
  refine ⟨os,hWalk,hLen,hDebits,hFront,hD,?_,?_,?_⟩
  · intro x
    simpa only [Nat.zero_add] using hWalk.level_attained 0 x
  · rw [←hSum]
    exact Savings.length_le_count_mul _ hD hR
  · intro k hk
    rw [←hSum] at hk
    exact Savings.greatest_level _ hD hR hk

private theorem fold_max_mem {xs : List ℕ} (hn : xs≠[]) : xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => exact (hn rfl).elim
  | cons x xs ih =>
    by_cases h : xs.foldr max 0 ≤ x
    · simp only [List.foldr_cons,max_eq_left h,List.mem_cons, true_or]
    · have hne : xs≠[] := by
        intro he
        exact h (by simp [he])
      rw [List.foldr_cons,max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
      exact List.mem_cons_of_mem _ (ih hne)

/-- The recursive height used in the frontier calculation really is
attained by a path in the concrete annotation from Lemma 4.2. -/
theorem ATree.exists_route_height {Q : Type*} {edge : Q → A → Q → Prop}
    {ℓ : Label G Q} (a : ATree G edge ℓ) :
    ∃ ls, ATree.Route a ls ∧ ls.length=a.forget.height := by
  induction a with
  | @node X outer r hr jump rows kids ih =>
    let hs := List.ofFn fun i => (kids i).forget.height
    by_cases h : hs=[]
    · refine ⟨[⟨X,outer⟩],.single _,?_⟩
      change 1=1+hs.foldr max 0
      simp [h]
    · have hg : hs.foldr max 0 ∈ hs := fold_max_mem h
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hg
      obtain ⟨ls,hl,hSize⟩ := ih i
      refine ⟨⟨X,outer⟩::ls,.down i hl,?_⟩
      change ls.length+1=1+hs.foldr max 0
      rw [hSize,hi,Nat.add_comm]

theorem ATree.height_le_annotation_bound {Q : Type*} [Fintype N] [Fintype Q]
    {edge : Q → A → Q → Prop} {ℓ : Label G Q} (a : ATree G edge ℓ)
    (good : G.Good) (h : a.Minimal) (f : ℕ) (hf : ∀ X, G.fan X≤f) :
    a.forget.height≤Fintype.card N*(Fintype.card Q)^(2*f) := by
  obtain ⟨ls,hRoute,hEq⟩ := a.exists_route_height
  rw [←hEq]
  exact hRoute.length_le_annotation_bound good h f hf

/-- The positive word language of the start symbol at fan-out one. -/
def Grammar.positiveLanguage (G : Grammar A N) (start : N) (h : G.fan start=1) : Set (P13.Word A) :=
  { w | ∃ t : Tree G start, (t.eval (Fin.cast h.symm 0)).val=w }

theorem Overlay.in_positive_language {P : ShortPlan G} {X start : N}
    (F : TreeFrame G start X) (h : G.fan start=1) (z : Overlay G X) :
    ((F.plug (z.material P)).eval (Fin.cast h.symm 0)).val ∈ G.positiveLanguage start h :=
  ⟨F.plug (z.material P),rfl⟩

end P13.MCFG
