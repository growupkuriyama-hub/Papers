import P10.FlatTrieDependencies
import Mathlib.Data.List.OfFn

namespace P10.Reconstruction

def regRead {V : Type} {n : Nat} (s : Vector V n) (i : Fin n) : V := s[i.val]

theorem regRead_set_other {V : Type} {n : Nat} (s : Vector V n) (i j : Fin n) (v : V)
    (h : j ≠ i) : regRead (s.set i v) j = regRead s j := by
  have hh : i.val ≠ j.val := fun he => h (Fin.ext he.symm)
  simp [regRead,Vector.getElem_set,hh,hh.symm]

theorem regRead_set_self {V : Type} {n : Nat} (s : Vector V n) (i : Fin n) (v : V) :
    regRead (s.set i v) i = v := by simp [regRead]

def postKey {n : Nat} (F : FlatForest n) (s : Vector Nat n) (i : Fin n) : List Nat :=
  (F.node i).symbol :: (F.node i).children.map (regRead s)

def preKey {n : Nat} (F : FlatForest n) (ids s : Vector Nat n) (i : Fin n) : List Nat :=
  match (F.node i).parent with
  | none => []
  | some (p,slot) =>
      regRead s p :: (F.node p).symbol :: slot ::
        ((F.node p).children.zipIdx.map (fun (j,q) => if q=slot then 0 else regRead ids j))

def runFixedPost {n : Nat} (F : FlatForest n) (w : Nat) : PassResult (Vector Nat n) :=
  runInternPass w (postKey F) (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i))

def runFixedPre {n : Nat} (F : FlatForest n) (ids : Vector Nat n) (w : Nat) :
    PassResult (Vector Nat n) :=
  runInternPass w (preKey F ids) (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)).reverse

theorem runFixedPost_equation {n : Nat} (F : FlatForest n) (w : Nat)
    (order : ∀ i j, j ∈ (F.node i).children → j < i) (i : Fin n) :
    (runFixedPost F w).registry.dictionary.find
      (packWords w (postKey F (runFixedPost F w).tables i)) =
        some (regRead (runFixedPost F w).tables i) := by
  unfold runFixedPost
  refine replayInternPass_final_lookup w (postKey F) (fun s i id => s.set i id) regRead regRead
    (fun i j => j ∈ (F.node i).children) ?_ ?_ regRead_set_other regRead_set_self regRead_set_other
    _ _ ?_ ?_ i ?_
  · exact fun i hi => (lt_irrefl i) (order i i hi)
  · intro s t j h
    unfold postKey
    congr 1
    exact List.map_congr_left h
  · exact List.nodup_ofFn.mpr Function.injective_id
  · apply List.pairwise_ofFn.mpr
    intro i j hij hmem
    exact (not_lt_of_ge hij.le) (order i j hmem)
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem runFixedPre_equation {n : Nat} (F : FlatForest n) (ids : Vector Nat n) (w : Nat)
    (order : ∀ i j slot, (F.node i).parent = some (j,slot) → i<j) (i : Fin n) :
    (runFixedPre F ids w).registry.dictionary.find
      (packWords w (preKey F ids (runFixedPre F ids w).tables i)) =
        some (regRead (runFixedPre F ids w).tables i) := by
  unfold runFixedPre
  refine replayInternPass_final_lookup w (preKey F ids) (fun s i id => s.set i id) regRead regRead
    (fun i j => ∃ slot, (F.node i).parent = some (j,slot)) ?_ ?_ regRead_set_other regRead_set_self regRead_set_other
    _ _ ?_ ?_ i ?_
  · rintro i ⟨slot,h⟩
    exact (lt_irrefl i) (order i i slot h)
  · intro s t j h
    unfold preKey
    split
    · rfl
    · rename_i p slot he
      rw [h p ⟨slot,he⟩]
  · exact List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)
  · rw [List.pairwise_reverse,List.pairwise_ofFn]
    rintro i j hij ⟨slot,hs⟩
    exact (not_lt_of_ge hij.le) (order j i slot hs)
  · exact List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)


theorem runInternPass_next_bound {S I : Type}
    (w : Nat) (key : S → I → List Nat) (update : S → I → Nat → S)
    (s : PassResult S) (xs : List I) :
    (runInternPass w key update s xs).registry.next ≤ s.registry.next+xs.length := by
  induction xs generalizing s with
  | nil => simp [runInternPass]
  | cons x xs ih =>
    have h := ih ⟨update s.tables x (s.registry.intern (packWords w (key s.tables x))).2,
      (s.registry.intern (packWords w (key s.tables x))).1,s.steps+1,
      s.work+1+(packWords w (key s.tables x)).length+s.registry.internCost (packWords w (key s.tables x))⟩
    have hn := s.registry.intern_next_le (packWords w (key s.tables x))
    simp only [runInternPass,List.length_cons]
    dsimp only at h
    omega

theorem runFixedPost_id_lt {n : Nat} (F : FlatForest n) (w : Nat)
    (order : ∀ i j, j ∈ (F.node i).children → j < i) (i : Fin n) :
    regRead (runFixedPost F w).tables i < n := by
  have hV := runInternPass_valid w (postKey F) (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i))
    KeyInterner.initial_valid
  have he := runFixedPost_equation F w order i
  have hn : (runFixedPost F w).registry.next ≤ n := by
    simpa [KeyInterner.initial] using
      runInternPass_next_bound w (postKey F) (fun s i id => s.set i id)
        ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i))
  exact (hV.1 _ _ he).trans_le hn

theorem runFixedPre_id_lt {n : Nat} (F : FlatForest n) (ids : Vector Nat n) (w : Nat)
    (order : ∀ i p slot, (F.node i).parent = some (p,slot) → i < p) (i : Fin n) :
    regRead (runFixedPre F ids w).tables i < n := by
  have hV := runInternPass_valid w (preKey F ids) (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)).reverse
    KeyInterner.initial_valid
  have he := runFixedPre_equation F ids w order i
  have hn : (runFixedPre F ids w).registry.next ≤ n := by
    simpa [KeyInterner.initial] using
      runInternPass_next_bound w (preKey F ids) (fun s i id => s.set i id)
        ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)).reverse
  exact (hV.1 _ _ he).trans_le hn

theorem runFixedPost_key_fit {n : Nat} (F : FlatForest n) (c : Nat)
    (order : ∀ i j, j ∈ (F.node i).children → j < i)
    (labels : ∀ i, (F.node i).symbol ≤ c) (i : Fin n) :
    ∀ v ∈ postKey F (runFixedPost F (keyWordWidth (n+c))).tables i, v < 2^keyWordWidth (n+c) := by
  intro v hv
  apply fits_keyWordWidth
  simp only [postKey,List.mem_cons,List.mem_map] at hv
  rcases hv with rfl | ⟨j,hj,rfl⟩
  · exact (labels i).trans (Nat.le_add_left _ _)
  · exact (runFixedPost_id_lt F _ order j).le.trans (Nat.le_add_right _ _)

end P10.Reconstruction
