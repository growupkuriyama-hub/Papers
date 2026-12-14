import P13.AppendixLGWidths
import P13.GeneralRuleReach

/-! Reaching paths in the original dependency graph can be chosen
without repeated source labels. This is what charges the sum of
maximal RHS lengths rather than a product with the number of labels. -/
namespace P13.AppendixLG
open P11.FixedTyping P13.OriginalThickness
open scoped BigOperators
variable {A N : Type*} {G : GeneralCFG N A}

inductive Route (G : GeneralCFG N A) : N → N → Type _
  | nil (X : N) : Route G X X
  | cons {X Y Z : N} {rhs : List (A⊕N)} :
      (X,rhs)∈G.rules → Sum.inr Y∈rhs → Route G Y Z → Route G X Z

namespace Route

def vertices : {X Y : N} → Route G X Y → List N
  | _,_,.nil X => [X]
  | X,_,.cons _ _ r => X::r.vertices

def sources : {X Y : N} → Route G X Y → List N
  | _,_,.nil _ => []
  | X,_,.cons _ _ r => X::r.sources

def length : {X Y : N} → Route G X Y → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ _ r => r.length+1

theorem from_access {X Y : N} (h : Access G X Y) : Nonempty (Route G X Y) := by
  induction h with
  | refl X => exact ⟨.nil X⟩
  | step h _ ih =>
    obtain ⟨rhs,hr,hm⟩ := h
    obtain ⟨r⟩ := ih
    exact ⟨.cons hr hm r⟩

theorem at_vertex {X Y Z : N} (r : Route G X Y) (hz : Z∈r.vertices) :
    ∃ q : Route G Z Y,q.length≤r.length := by
  induction r with
  | nil X =>
    have he : Z=X := List.mem_singleton.mp hz
    subst Z
    exact ⟨.nil X,le_rfl⟩
  | @cons X Y W rhs h hm r ih =>
    rcases List.mem_cons.mp hz with rfl|hy
    · exact ⟨.cons h hm r,le_rfl⟩
    · obtain ⟨q,hq⟩ := ih hy
      exact ⟨q,hq.trans (Nat.le_succ _)⟩

theorem node_nodup {X Y : N} (r : Route G X Y)
    (hM : ∀ q : Route G X Y,r.length≤q.length) : r.vertices.Nodup := by
  induction r with
  | nil X => exact List.nodup_singleton X
  | @cons X Y Z rhs h hm r ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (fun q => Nat.le_of_succ_le_succ (hM (.cons h hm q)))⟩
    intro he
    obtain ⟨q,hq⟩ := r.at_vertex he
    exact (Nat.not_succ_le_self _) ((hM q).trans hq)

theorem simple_exists {X Y : N} (h : Access G X Y) :
    ∃ r : Route G X Y,r.vertices.Nodup := by
  classical
  obtain ⟨r⟩ := from_access h
  let P (n : ℕ) := ∃ r : Route G X Y,r.length=n
  have hP : ∃ n,P n := ⟨r.length,r,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hP
  exact ⟨q,q.node_nodup (fun x => hq.trans_le (Nat.find_min' hP (show P x.length from ⟨x,rfl⟩)))⟩

theorem sources_nodup {X Y : N} (r : Route G X Y) (h : r.vertices.Nodup) : r.sources.Nodup := by
  have he : r.sources++[Y]=r.vertices := by
    clear h
    induction r with
    | nil X => rfl
    | @cons X Y Z rhs hr hm r ih => exact congrArg (X::·) ih
  rw [←he] at h
  exact (List.nodup_append.mp h).1

theorem expense_le [Fintype N] {X Y : N} (r : Route G X Y) (h : r.vertices.Nodup)
    (D : N→ℕ) : (r.sources.map D).sum≤∑ X : N,D X := by
  classical
  have hEq (l : List N) (hn : l.Nodup) : (l.map D).sum=∑ X∈l.toFinset,D X := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hx),ih hl]
  rw [hEq _ (sources_nodup r h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Route
end P13.AppendixLG
