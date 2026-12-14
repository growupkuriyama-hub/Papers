import P13.ParikhBinaryFrames

/-! Effective enumeration of bounded-height binary CFG derivations.
No comparison of parse proofs is needed; duplicate list entries
are harmless. This catalogue includes empty productions. -/
namespace P13.Parikh
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

structure Roster (N A : Type*) where
  nts : List N
  alphabet : List A
  nts_all : ∀ X, X∈nts
  alphabet_all : ∀ a, a∈alphabet

variable {N A : Type*} (G : NullableBinaryCFG N A) (ls : Roster N A)
variable [∀ X, Decidable (G.empty X)]
variable [∀ X a, Decidable (G.terminal X a)]
variable [∀ X Y, Decidable (G.single X Y)]
variable [∀ X Y Z, Decidable (G.pair X Y Z)]

def entries (X : N) : List (G.Parse X) :=
  (if h : G.empty X then [.empty h] else []) ++
  ls.alphabet.filterMap (fun a =>
    if h : G.terminal X a then some (.leaf h) else none)

def round (old : ∀ X,List (G.Parse X)) (X : N) : List (G.Parse X) :=
  entries G ls X ++
    ls.nts.flatMap (fun Y =>
      if h : G.single X Y then (old Y).map (.unit h) else []) ++
    ls.nts.flatMap (fun Y =>
      ls.nts.flatMap (fun Z =>
        if h : G.pair X Y Z then (old Y).flatMap (fun p => (old Z).map (.fork h p)) else []))

def shortTrees : ℕ → ∀ X,List (G.Parse X)
  | 0, _ => []
  | h+1, X => round G ls (shortTrees h) X

omit [(X Y : N) → Decidable (G.single X Y)]
  [(X Y Z : N) → Decidable (G.pair X Y Z)] in
theorem height_entry {X} {t : G.Parse X} (h : t∈entries G ls X) : height t=1 := by
  rcases List.mem_append.mp h with h|h
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      rfl
    · simp at h
  · obtain ⟨a,_,he⟩ := List.mem_filterMap.mp h
    split at he
    · obtain rfl := Option.some.inj he
      rfl
    · cases he

theorem shortTrees_sound (h : ℕ) {X} {t : G.Parse X} (hm : t∈shortTrees G ls h X) : height t≤h := by
  induction h generalizing X with
  | zero => simp [shortTrees] at hm
  | succ h ih =>
    change t ∈ round G ls (shortTrees G ls h) X at hm
    unfold round at hm
    rcases List.mem_append.mp hm with m|m
    · rcases List.mem_append.mp m with entry|units
      · rw [height_entry G ls entry]; exact Nat.succ_pos _
      · obtain ⟨Y,_,hY⟩ := List.mem_flatMap.mp units
        split at hY
        · obtain ⟨p,hP,rfl⟩ := List.mem_map.mp hY
          exact Nat.add_le_add_right (ih hP) 1
        · simp at hY
    · obtain ⟨Y,_,hY⟩ := List.mem_flatMap.mp m
      obtain ⟨Z,_,hZ⟩ := List.mem_flatMap.mp hY
      split at hZ
      · obtain ⟨p,hP,hQ⟩ := List.mem_flatMap.mp hZ
        obtain ⟨q,hMem,rfl⟩ := List.mem_map.mp hQ
        exact Nat.add_le_add_right (max_le (ih hP) (ih hMem)) 1
      · simp at hZ

theorem shortTrees_complete (h : ℕ) {X} (t : G.Parse X) (hT : height t≤h) :
    t∈shortTrees G ls h X := by
  induction h generalizing X with
  | zero => exact (not_le_of_gt (Frame.height_pos t) hT).elim
  | succ h ih =>
    change t∈round G ls (shortTrees G ls h) X
    cases t with
    | empty r =>
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      rw [dif_pos r]
      exact List.mem_cons_self
    | @leaf X a r =>
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_filterMap.mpr
      exact ⟨a,ls.alphabet_all a,dif_pos r⟩
    | @unit X Y r p =>
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨Y,ls.nts_all Y,?_⟩
      rw [dif_pos r]
      exact List.mem_map.mpr ⟨p,ih p (Nat.le_of_succ_le_succ hT),rfl⟩
    | @fork X Y Z r p q =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨Y,ls.nts_all Y,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨Z,ls.nts_all Z,?_⟩
      rw [dif_pos r]
      have hm : max (height p) (height q)≤h := Nat.le_of_succ_le_succ hT
      exact List.mem_flatMap.mpr ⟨p,ih p ((le_max_left ..).trans hm),
        List.mem_map.mpr ⟨q,ih q ((le_max_right ..).trans hm),rfl⟩⟩

theorem shortTrees_exact (h : ℕ) {X} (t : G.Parse X) :
    t∈shortTrees G ls h X ↔ height t≤h :=
  ⟨shortTrees_sound G ls h,shortTrees_complete G ls h t⟩

end P13.Parikh
