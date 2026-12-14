import P13.ParikhBoundedTrees

/-! Enumerate bounded-height, single-hole binary frames on the
same concrete finite roster. The ordinary side trees are taken
from the exact bounded tree catalogue. -/
namespace P13.Parikh
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

variable {N A : Type*} [DecidableEq N] (G : NullableBinaryCFG N A) (ls : Roster N A)
variable [∀ X, Decidable (G.empty X)] [∀ X a, Decidable (G.terminal X a)]
variable [∀ X Y, Decidable (G.single X Y)] [∀ X Y Z, Decidable (G.pair X Y Z)]

def holeAt (H X : N) : List (Frame G H X) :=
  if he : H=X then [he ▸ Frame.hole] else []

def frameRound (old : ∀ X,List (Frame G H X)) (trees : ∀ X,List (G.Parse X)) (X : N) :
    List (Frame G H X) :=
  holeAt G H X ++
    ls.nts.flatMap (fun Y => if h : G.single X Y then (old Y).map (.unit h) else []) ++
    ls.nts.flatMap (fun Y => ls.nts.flatMap (fun Z =>
      if h : G.pair X Y Z then
        (old Y).flatMap (fun c => (trees Z).map (.left h c)) ++
          (trees Y).flatMap (fun t => (old Z).map (.right h t))
      else []))

def shortFrames (H : N) : ℕ → ∀ X,List (Frame G H X)
  | 0, _ => []
  | h+1, X => frameRound G ls (shortFrames H h) (shortTrees G ls h) X

theorem shortFrames_sound (h : ℕ) {H X} {c : Frame G H X}
    (hm : c∈shortFrames G ls H h X) : c.frameHeight≤h := by
  induction h generalizing X with
  | zero => simp [shortFrames] at hm
  | succ h ih =>
    change c∈frameRound G ls (shortFrames G ls H h) (shortTrees G ls h) X at hm
    unfold frameRound at hm
    rcases List.mem_append.mp hm with m|m
    · rcases List.mem_append.mp m with h0|h1
      · unfold holeAt at h0
        split at h0
        · rename_i he
          subst X
          exact (List.mem_singleton.mp h0) ▸ Nat.succ_pos _
        · simp at h0
      · obtain ⟨Y,_,hY⟩ := List.mem_flatMap.mp h1
        split at hY
        · obtain ⟨c,hC,rfl⟩ := List.mem_map.mp hY
          exact Nat.add_le_add_right (ih hC) 1
        · simp at hY
    · obtain ⟨Y,_,hY⟩ := List.mem_flatMap.mp m
      obtain ⟨Z,_,hZ⟩ := List.mem_flatMap.mp hY
      split at hZ
      · rcases List.mem_append.mp hZ with hl|hr
        · obtain ⟨c,hC,hm⟩ := List.mem_flatMap.mp hl
          obtain ⟨t,hT,rfl⟩ := List.mem_map.mp hm
          exact Nat.add_le_add_right (max_le (ih hC) (shortTrees_sound G ls h hT)) 1
        · obtain ⟨t,hT,hm⟩ := List.mem_flatMap.mp hr
          obtain ⟨c,hC,rfl⟩ := List.mem_map.mp hm
          exact Nat.add_le_add_right (max_le (shortTrees_sound G ls h hT) (ih hC)) 1
      · simp at hZ

omit [DecidableEq N] [(X : N) → Decidable (G.empty X)]
  [(X : N) → (a : A) → Decidable (G.terminal X a)]
  [(X Y : N) → Decidable (G.single X Y)] [(X Y Z : N) → Decidable (G.pair X Y Z)] in
theorem frame_height_pos {H X} (c : Frame G H X) : 0<c.frameHeight := by cases c <;> simp [Frame.frameHeight]

theorem shortFrames_complete (h : ℕ) {H X} (c : Frame G H X) (hc : c.frameHeight≤h) :
    c∈shortFrames G ls H h X := by
  induction h generalizing X with
  | zero => exact (not_le_of_gt (frame_height_pos G c) hc).elim
  | succ h ih =>
    change c∈frameRound G ls (shortFrames G ls H h) (shortTrees G ls h) X
    cases c with
    | hole =>
      apply List.mem_append_left
      apply List.mem_append_left
      simp [holeAt]
    | @unit X Y r c =>
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      exact ⟨Y,ls.nts_all Y,by
        rw [dif_pos r]
        exact List.mem_map.mpr ⟨c,ih c (Nat.le_of_succ_le_succ hc),rfl⟩⟩
    | @left X Y Z r c t =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨Y,ls.nts_all Y,List.mem_flatMap.mpr ⟨Z,ls.nts_all Z,?_⟩⟩
      rw [dif_pos r]
      apply List.mem_append_left
      have hm : max c.frameHeight (height t)≤h := Nat.le_of_succ_le_succ hc
      exact List.mem_flatMap.mpr ⟨c,ih c ((le_max_left ..).trans hm),
        List.mem_map.mpr ⟨t,shortTrees_complete G ls h t ((le_max_right ..).trans hm),rfl⟩⟩
    | @right X Y Z r t c =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨Y,ls.nts_all Y,List.mem_flatMap.mpr ⟨Z,ls.nts_all Z,?_⟩⟩
      rw [dif_pos r]
      apply List.mem_append_right
      have hm : max (height t) c.frameHeight≤h := Nat.le_of_succ_le_succ hc
      exact List.mem_flatMap.mpr ⟨t,shortTrees_complete G ls h t ((le_max_left ..).trans hm),
        List.mem_map.mpr ⟨c,ih c ((le_max_right ..).trans hm),rfl⟩⟩

end P13.Parikh
