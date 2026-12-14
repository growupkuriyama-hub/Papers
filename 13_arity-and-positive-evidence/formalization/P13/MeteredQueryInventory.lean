import P13.MeteredQueryInstances

/-! Enumerate the actual endpoint pairs once. Their spelling and
positive-piece lists may contain duplicates; no expensive hashing or
unit-cost comparison of substrings is assumed. -/
namespace P13.MCFG.QueryChart

open P11.FixedTyping P13.MCFG.Substring P11.WordWork
variable {A : Type*} [DecidableEq A]
local instance : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

abbrev Endpoint (w : Word A) := Fin (w.length+1) × Fin (w.length+1)

def endpoints (w : Word A) : List (Endpoint w) :=
  (List.finRange (w.length+1)).flatMap (fun p => (List.finRange (w.length+1)).map (fun q => (p,q)))

omit [DecidableEq A] in
theorem endpoint_mem (w : Word A) (p : Endpoint w) : p∈endpoints w :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

omit [DecidableEq A] in
theorem endpoints_length (w : Word A) : (endpoints w).length=(w.length+1)^2 := by
  unfold endpoints
  rw [P13.MeteredDependent.flatMap_const_len _ _ (w.length+1) (by intros; simp),
    List.length_finRange,pow_two]

def spelledInventory (w : Word A) : List (Word A) := (endpoints w).map (slice w)

theorem spelledInventory_mem (w : Word A) (u : Word A) :
    u∈spelledInventory w ↔ u∈Substring.words w := by
  constructor
  · rintro h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  · rintro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_map.mpr ⟨p,endpoint_mem w p,rfl⟩

omit [DecidableEq A] in
theorem spelledInventory_len (w : Word A) : (spelledInventory w).length=(w.length+1)^2 := by
  rw [spelledInventory,List.length_map,endpoints_length]

def positivePiece (w : Word A) (p : Endpoint w) : Option (Piece w) :=
  if h : slice w p≠1 then some ⟨⟨slice w p,Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩,h⟩ else none

def allPieces (w : Word A) : List (Piece w) := (endpoints w).filterMap (positivePiece w)

theorem allPieces_complete (w : Word A) (q : Piece w) : q∈allPieces w := by
  obtain ⟨p,_,h⟩ := Finset.mem_image.mp q.val.property
  have hp : slice w p≠1 := h.symm ▸ q.property
  refine List.mem_filterMap.mpr ⟨p,endpoint_mem w p,?_⟩
  unfold positivePiece
  rw [dif_pos hp]
  exact congrArg some (Subtype.ext (Subtype.ext h))

theorem allPieces_len (w : Word A) : (allPieces w).length≤(w.length+1)^2 :=
  (List.length_filterMap_le ..).trans_eq (endpoints_length w)

def sliceDebit (w : Word A) (p : Endpoint w) : Work (Word A) :=
  ⟨slice w p,p.1.val+p.2.val+3⟩

omit [DecidableEq A] in
theorem sliceDebit_bound (w : Word A) (p : Endpoint w) : (sliceDebit w p).steps≤2*w.length+3 := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  change p.1.val+p.2.val+3≤2*w.length+3
  omega

def inventoryWords (w : Word A) : Work (List (Word A)) :=
  let W := P11.WordWork.map (sliceDebit w) (endpoints w)
  ⟨W.value,1+2*(w.length+1)^2+W.steps⟩

omit [DecidableEq A] in
theorem inventoryWords_exact (w : Word A) : (inventoryWords w).value=spelledInventory w := by
  simp [inventoryWords,spelledInventory,map_value,sliceDebit]

omit [DecidableEq A] in
theorem inventoryWords_steps (w : Word A) :
    (inventoryWords w).steps≤2+(w.length+1)^2*(2*w.length+6) := by
  have h := map_steps (sliceDebit w) (endpoints w) (2*w.length+3) (fun p _ => sliceDebit_bound w p)
  rw [endpoints_length] at h
  unfold inventoryWords
  have he : 2+(w.length+1)^2*(2*w.length+6) =
      1+2*(w.length+1)^2+(1+(w.length+1)^2*(2*w.length+3+1)) := by ring
  rw [he]
  exact Nat.add_le_add_left h _

def pieceBuild (w : Word A) (p : Endpoint w) : Work (List (Piece w)) :=
  let t := sliceDebit w p
  let h := positivePiece w p
  ⟨h.toList,t.steps+1⟩

def inventoryPieces (w : Word A) : Work (List (Piece w)) :=
  let W := P11.WordWork.flatMap (pieceBuild w) (endpoints w)
  ⟨W.value,1+2*(w.length+1)^2+W.steps⟩

theorem inventoryPieces_exact (w : Word A) : (inventoryPieces w).value=allPieces w := by
  unfold inventoryPieces allPieces
  rw [flatMap_value]
  induction endpoints w with
  | nil => rfl
  | cons x xs ih =>
    change List.flatMap (fun p => (positivePiece w p).toList) xs = _ at ih
    cases h : positivePiece w x <;> simp [pieceBuild,h,ih]

def pieceInventoryBudget (n : ℕ) := 2+(n+1)^2*(2*n+8)

theorem inventoryPieces_steps (w : Word A) :
    (inventoryPieces w).steps≤pieceInventoryBudget w.length := by
  have h := (flatMap_bounds (pieceBuild w) (endpoints w) (2*w.length+4) 1 (by
    intro p _
    refine ⟨Nat.add_le_add_right (sliceDebit_bound w p) 1,?_⟩
    unfold pieceBuild
    dsimp only
    cases positivePiece w p <;> simp)).1
  rw [endpoints_length] at h
  unfold inventoryPieces pieceInventoryBudget
  calc
    _ ≤ 1+2*(w.length+1)^2+(1+(w.length+1)^2*(2*w.length+4+1+1)) :=
      Nat.add_le_add_left h _
    _ = _ := by ring


end P13.MCFG.QueryChart
