import P10.TemplateDepth

namespace P10

open scoped BigOperators

def Template.mass {S : Signature.{0}} {X : Type} (k : Nat) (w : X → Nat) :
    Template S X → Nat
  | .var x => w x
  | .node _ ps => k + ∑ i, (ps i).mass k w

theorem Template.mass_ground {S : Signature.{0}} {X : Type} (k : Nat) (w : X → Nat)
    (t : Term S) : (Template.ground t).mass k w = k*t.nodes := by
  induction t with
  | node f cs ih =>
    simp only [Template.ground,Template.mass,Term.nodes_node,ih,Nat.mul_add,Nat.mul_one]
    rw [← Finset.mul_sum]

theorem Template.mass_context {S : Signature.{0}} {X : Type} (k : Nat) (w : X → Nat)
    (c : Context S) (p : Template S X) :
    (Template.applyContext c p).mass k w = k*c.nodes + p.mass k w := by
  induction c with
  | hole => simp [Template.applyContext,Context.nodes]
  | step f j side c ih =>
    simp only [Template.applyContext,Template.mass]
    have he :
        (fun i => (if h : i=j then Template.applyContext c p else Template.ground (side i h)).mass k w) =
        (fun i => k*(if h : i=j then 0 else (side i h).nodes) +
          (if i=j then (Template.applyContext c p).mass k w else 0)) := by
      funext i
      by_cases h : i=j <;> simp [h,Template.mass_ground]
    rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ j), ih, Context.nodes]
    simp only [Nat.mul_add,Nat.mul_one]
    omega

theorem Template.mass_pair {S : Signature.{0}} {X : Type} (k : Nat) (w : X → Nat)
    (r : Rooted2 S) (p q : Template S X) :
    (Template.applyPair r p q).mass k w = k*r.shellNodes + p.mass k w + q.mass k w := by
  simp only [Template.applyPair,Template.mass]
  have he :
      (fun i => (if h : i=r.left then Template.applyContext r.leftContext p
        else if j : i=r.right then Template.applyContext r.rightContext q
        else Template.ground (r.side i h j)).mass k w) =
      (fun i => (k*(if h : i=r.left then 0 else if j : i=r.right then 0
          else (r.side i h j).nodes) +
        (if i=r.left then (Template.applyContext r.leftContext p).mass k w else 0)) +
        (if i=r.right then (Template.applyContext r.rightContext q).mass k w else 0)) := by
    funext i
    by_cases h : i=r.left <;> by_cases j : i=r.right <;>
      simp [h,j,r.distinct,Ne.symm r.distinct,Template.mass_ground] at *
  rw [he, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ r.left),
    if_pos (Finset.mem_univ r.right), Template.mass_context,Template.mass_context,
    Rooted2.shellNodes]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem Template.mass_spoil {S : Signature.{0}} {X : Type} (k : Nat) (w : X → Nat)
    (r : Rooted2 S) (good bad : Term S) (p : Template S X) :
    (Template.spoil r good bad p).mass k w =
      k*r.shellNodes + k*r.shellNodes + k*good.nodes + k*bad.nodes + p.mass k w := by
  rw [Template.spoil,Template.mass_pair,Template.mass_pair,Template.mass_ground,Template.mass_ground]
  omega

theorem Template.mass_le_of_subterm {S : Signature.{0}} {X : Type}
    (k : Nat) (w : X → Nat) {u p : Template S X} (h : u ∈ p.nodeSubterms) :
    u.mass k w ≤ p.mass k w := by
  induction p with
  | var x => simp [Template.nodeSubterms] at h
  | node f ps ih =>
    simp only [Template.nodeSubterms,List.mem_cons,List.mem_flatten,List.mem_ofFn] at h
    rcases h with rfl | ⟨_,⟨i,rfl⟩,hi⟩
    · exact Nat.le_refl _
    · have hb : (ps i).mass k w ≤ ∑ j, (ps j).mass k w :=
        Finset.single_le_sum (f := fun j => (ps j).mass k w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact (ih i hi).trans (hb.trans (Nat.le_add_left _ _))

def Template.properNodeSubterms {S : Signature.{0}} {X : Type} :
    Template S X → List (Template S X)
  | .var _ => []
  | .node _ ps => (List.ofFn fun i => (ps i).nodeSubterms).flatten

theorem Template.mem_nodeSubterms_iff {S : Signature.{0}} {X : Type}
    {u : Template S X} {f : S.Symbol} {ps : Fin (S.arity f) → Template S X} :
    u ∈ (Template.node f ps).nodeSubterms ↔
      u = .node f ps ∨ u ∈ (Template.node f ps).properNodeSubterms := by
  simp [Template.nodeSubterms,Template.properNodeSubterms]

theorem Template.mass_proper_lt {S : Signature.{0}} {X : Type}
    (k : Nat) (hk : 0 < k) (w : X → Nat) {u p : Template S X}
    (h : u ∈ p.properNodeSubterms) : u.mass k w < p.mass k w := by
  cases p with
  | var x => simp [Template.properNodeSubterms] at h
  | node f ps =>
    simp only [Template.properNodeSubterms,List.mem_flatten,List.mem_ofFn] at h
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := h
    have hb : (ps i).mass k w ≤ ∑ j, (ps j).mass k w :=
      Finset.single_le_sum (f := fun j => (ps j).mass k w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hs := Template.mass_le_of_subterm k w hi
    simp only [Template.mass]
    omega

theorem Template.proper_subset_nodeSubterms {S : Signature.{0}} {X : Type}
    {u p : Template S X} (h : u ∈ p.properNodeSubterms) : u ∈ p.nodeSubterms := by
  cases p with
  | var => simp [Template.properNodeSubterms] at h
  | node => exact Template.mem_nodeSubterms_iff.mpr (.inr h)

end P10
