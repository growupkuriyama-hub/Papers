import KuriyamaMathlib.Paper09.MarkedNodeBound

/-! Binary paths in a clean doubling tree and the mixing lemma.
A path is a list of turns (false = left, true = right). Instead of
matching unmatched brackets, replace the marked subtree by its clean
counterpart. If a mixed word is valid, this restores the unique clean
word. Prefix lengths distinguish paths of the same depth. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def pathFrame (i : Nat) : List Bool → Context Letter
  | [] => ([],[])
  | b::p =>
    let c := pathFrame i p
    let w := cleanWord (i+p.length)
    if b then (binaryOpen :: (w ++ c.1),c.2 ++ [binaryClose])
    else (binaryOpen :: c.1,c.2 ++ w ++ [binaryClose])

theorem pathFrame_slot (i : Nat) (p : List Bool) :
    TreeSlot (i+p.length) i (pathFrame i p).1 (pathFrame i p).2 := by
  induction p with
  | nil => exact TreeSlot.root i
  | cons b p ih =>
    cases b with
    | false => exact TreeSlot.left (cleanTree (i+p.length)) ih
    | true => exact TreeSlot.right (cleanTree (i+p.length)) ih

theorem pathFrame_restore (i : Nat) (p : List Bool) :
    (pathFrame i p).1 ++ cleanWord i ++ (pathFrame i p).2 =
      cleanWord (i+p.length) := by
  induction p with
  | nil => simp [pathFrame]
  | cons b p ih =>
    rw [List.length_cons,show i+(p.length+1) = (i+p.length)+1 by omega,cleanWord_succ]
    cases b with
    | false =>
      have h := congrArg (fun w : Word Letter =>
        [binaryOpen] ++ w ++ cleanWord (i+p.length) ++ [binaryClose]) ih
      simpa [pathFrame,List.append_assoc] using h
    | true =>
      have h := congrArg (fun w : Word Letter =>
        [binaryOpen] ++ cleanWord (i+p.length) ++ w ++ [binaryClose]) ih
      simpa [pathFrame,List.append_assoc] using h

theorem pathFrame_length (i : Nat) (p : List Bool) :
    (pathFrame i p).1.length + (cleanWord i).length + (pathFrame i p).2.length =
      (cleanWord (i+p.length)).length := by
  have h := congrArg List.length (pathFrame_restore i p)
  simpa only [List.length_append] using h

theorem pathFrame_prefix_lt (i : Nat) (p : List Bool) :
    (pathFrame i p).1.length < (cleanWord (i+p.length)).length := by
  have h := pathFrame_length i p
  have hpos : 0 < (cleanWord i).length := by
    have hh := (cleanTree i).length_lower
    change 2*i+1 ≤ (cleanWord i).length at hh
    omega
  omega

theorem pathFrame_prefix_no_mark (i : Nat) (p : List Bool) :
    unaryOpen ∉ (pathFrame i p).1 := by
  intro h
  apply cleanWord_no_mark (i+p.length)
  rw [← pathFrame_restore i p]
  simp [List.mem_append,h]

theorem pathFrame_suffix_no_mark (i : Nat) (p : List Bool) :
    unaryOpen ∉ (pathFrame i p).2 := by
  intro h
  apply cleanWord_no_mark (i+p.length)
  rw [← pathFrame_restore i p]
  simp [List.mem_append,h]

theorem pathFrame_prefix_length_injective (i : Nat) (p : List Bool) :
    ∀ q : List Bool, p.length = q.length →
      (pathFrame i p).1.length = (pathFrame i q).1.length → p = q := by
  induction p with
  | nil =>
    intro q hlen _
    cases q with
    | nil => rfl
    | cons b q => simp at hlen
  | cons a p ih =>
    intro q hlen h
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have hl : p.length = q.length := by simpa using hlen
      have hp := pathFrame_prefix_lt i p
      have hq := pathFrame_prefix_lt i q
      have he : (cleanWord (i+p.length)).length = (cleanWord (i+q.length)).length := by rw [hl]
      cases a <;> cases b <;>
        simp [pathFrame,List.length_cons,List.length_append] at h
      · have hh : p=q := ih q hl (by omega)
        rw [hh]
      · omega
      · omega
      · have hh : p=q := ih q hl (by omega)
        rw [hh]

def markedPathWord (j : Nat) (p : List Bool) : Word Letter :=
  (pathFrame (j+1) p).1 ++ singleMarkWord j ++ (pathFrame (j+1) p).2

theorem markedPathWord_mem (j : Nat) (p : List Bool) :
    markedPathWord j p ∈ deletedLanguage (j+1+p.length) := by
  obtain ⟨t,ht⟩ := (pathFrame_slot (j+1) p).plug (Tree.unary (cleanTree j))
  have hfull : markedPathWord j p ∈ fullLanguage (j+1+p.length) := ⟨t,ht⟩
  apply (deleted_iff_marked hfull).mpr
  simp [markedPathWord,singleMarkWord,List.mem_append]

theorem path_mixing (j : Nat) (p q : List Bool) (hlen : p.length = q.length) :
    (pathFrame (j+1) p).1 ++ singleMarkWord j ++ (pathFrame (j+1) q).2 ∈
      fullLanguage (j+1+p.length) ↔ p=q := by
  constructor
  · intro hw
    have hfull := fullLanguage_replace (j+1+p.length) (j+1)
      (pathFrame (j+1) p).1 (pathFrame (j+1) q).2
      (singleMarkWord j) (cleanWord (j+1)) (singleMarkWord_mem j) (cleanWord_mem _) hw
    obtain ⟨t,ht⟩ := hfull
    have hn : unaryOpen ∉ t.serialize := by
      rw [ht]
      simp [List.mem_append,pathFrame_prefix_no_mark,pathFrame_suffix_no_mark,cleanWord_no_mark]
    have hclean := t.eq_clean_of_no_mark hn
    rw [ht] at hclean
    have he := congrArg List.length hclean
    simp only [List.length_append] at he
    have hq := pathFrame_length (j+1) q
    rw [← hlen] at hq
    -- The two restored words have equal lengths, so the prefixes agree in length.
    apply pathFrame_prefix_length_injective (j+1) p q hlen
    omega
  · intro h
    subst q
    exact (markedPathWord_mem j p).1

end KuriyamaMathlib.BracketedDoubling
