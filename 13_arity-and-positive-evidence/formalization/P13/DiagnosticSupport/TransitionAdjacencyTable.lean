import P13.DiagnosticSupport.TransitionReverseReach

/-! Pair adjacency rows with one entry per original letter. Scatter
uses one indexed list-cons update for each edge. We use functions to
specify indexed stores extensionally, not to represent lookup time. -/
namespace P11.FixedTyping.LabelledGraph

open GraphDFS
variable {V A Q : Type*}

def rows (d : V → A → V) (L : List A) (p : V) : List V := L.map (d p)

theorem rows_arc (d : V → A → V) (L : List A) (hL : ∀ a, a ∈ L) (p q : V) :
    Arc (rows d L) p q ↔ HasArc d p q := by
  change q ∈ L.map (d p) ↔ _
  rw [List.mem_map]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,hL a,h⟩⟩

def directedEntries (d : V → A → V) (roots : List V) (L : List A) :
    List (V × V) := roots.flatMap (fun p => L.map (fun a => (p,d p a)))

theorem directedEntries_mem (d : V → A → V) (roots : List V) (L : List A)
    (hroots : ∀ p, p ∈ roots) (hL : ∀ a, a ∈ L) (x y : V) :
    (x,y) ∈ directedEntries d roots L ↔ HasArc d x y := by
  simp only [directedEntries,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨p,_,a,_,rfl,h⟩
    exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨x,hroots x,a,hL a,rfl,h⟩

theorem directedEntries_length (d : V → A → V) (roots : List V) (L : List A) :
    (directedEntries d roots L).length = roots.length*L.length := by
  induction roots with
  | nil => simp [directedEntries]
  | cons p roots ih =>
    simp only [directedEntries,List.flatMap_cons,List.length_append,List.length_map,
      show ((List.flatMap (fun p => List.map (fun a => (p,d p a)) L) roots)).length =
        roots.length*L.length from ih, List.length_cons,Nat.succ_mul]
    omega

def pairRoots (S : List Q) : List (Q × Q) :=
  S.flatMap (fun p => S.map (fun q => (p,q)))

theorem pairRoots_complete (S : List Q) (h : ∀ q, q ∈ S) (p : Q × Q) :
    p ∈ pairRoots S :=
  List.mem_flatMap.mpr ⟨p.1,h p.1,List.mem_map.mpr ⟨p.2,h p.2,rfl⟩⟩

theorem pairRoots_length (S : List Q) : (pairRoots S).length = S.length^2 :=
  (directedEntries_length (fun _ q => q) S S).trans (pow_two _).symm

def diagonalRoots (S : List Q) : List (Q × Q) := S.map (fun q => (q,q))

theorem diagonalRoots_mem (S : List Q) (h : ∀ q, q ∈ S) (p : Q × Q) :
    p ∈ diagonalRoots S ↔ ∃ z : Q, p = (z,z) := by
  rw [diagonalRoots,List.mem_map]
  exact ⟨fun ⟨z,_,he⟩ => ⟨z,he.symm⟩,fun ⟨z,he⟩ => ⟨z,h z,he.symm⟩⟩

variable [DecidableEq V]

def scatter (src dest : V) (T : V → List V) : V → List V :=
  fun q => if q=dest then src::T q else T q

def reverseRows : List (V × V) → V → List V
  | [] => fun _ => []
  | (src,dest) :: edges => scatter src dest (reverseRows edges)

theorem reverseRows_arc (edges : List (V × V)) (x y : V) :
    Arc (reverseRows edges) x y ↔ (y,x) ∈ edges := by
  induction edges with
  | nil => simp [Arc,reverseRows]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases hx : x=b
    · subst x
      simpa only [Arc,reverseRows,scatter,if_pos rfl,if_true,List.mem_cons,Prod.mk.injEq,and_true]
        using (or_congr Iff.rfl ih)
    · simpa [Arc,reverseRows,scatter,hx] using ih

theorem scatter_lengths [Fintype V] (x y : V) (T : V → List V) :
    (∑ p : V, (scatter x y T p).length) = (∑ p : V, (T p).length)+1 := by
  have h (p : V) : (scatter x y T p).length = (T p).length + if p=y then 1 else 0 := by
    by_cases he : p=y <;> simp [scatter,he]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem reverseRows_lengths [Fintype V] (edges : List (V × V)) :
    (∑ q : V, (reverseRows edges q).length) = edges.length := by
  induction edges with
  | nil => simp [reverseRows]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change (∑ q : V, (scatter a b (reverseRows es) q).length) = es.length+1
    rw [scatter_lengths,ih]

end P11.FixedTyping.LabelledGraph
