import Mathlib.Data.List.Basic

/-! The ordered list of sliding factors at the concatenation boundary.
The factor length is `k+1`; the boundary retains only `k` letters
of each operand. The decomposition works for short operands too. -/
namespace P13.AppendixSliding

variable {A : Type*}

def firstWindow (k : ℕ) (w : List A) : List (List A) :=
  let p := w.take (k+1)
  if p.length = k+1 then [p] else []

def starts (k : ℕ) : List A → List A → List (List A)
  | [], _ => []
  | a::u, v => firstWindow k ((a::u)++v) ++ starts k u v

def windows (k : ℕ) (w : List A) := starts k w []

def suffix (k : ℕ) (w : List A) := w.drop (w.length-k)

def boundary (k : ℕ) (u v : List A) :=
  windows k (suffix k u ++ v.take k)

theorem length_suffix (k : ℕ) (w : List A) : (suffix k w).length = min k w.length := by
  simp [suffix]
  omega

theorem suffix_short {k : ℕ} {w : List A} (h : w.length ≤ k) : suffix k w = w := by
  simp [suffix,Nat.sub_eq_zero_of_le h]

theorem windows_cut (k : ℕ) (u v : List A) :
    windows k (u++v) = starts k u v ++ windows k v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change firstWindow k ((a::(u++v))++[]) ++ starts k (u++v) [] =
      (firstWindow k ((a::u)++v) ++ starts k u v) ++ windows k v
    rw [List.append_nil,show (a::u)++v = a::(u++v) from rfl,
      List.append_assoc,← ih]
    rfl

theorem windows_short {k : ℕ} {w : List A} (h : w.length ≤ k) : windows k w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hl : w.length+1 ≤ k := h
    have hN : ¬ w.length=k := by omega
    change firstWindow k ((a::w)++[]) ++ windows k w = []
    rw [List.append_nil,ih (by omega)]
    simp [firstWindow,List.take_of_length_le (show (a::w).length ≤ k+1 from h.trans (Nat.le_succ _)),hN]

theorem starts_take_right (k : ℕ) (u v : List A) :
    starts k u (v.take k) = starts k u v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have hl : k+1-((a::u) : List A).length ≤ k := by
      change k+1-(u.length+1) ≤ k
      omega
    have hh : (((a::u)++v.take k).take (k+1)) = (((a::u)++v).take (k+1)) := by
      simp only [List.take_append_eq_append_take,List.take_take,Nat.min_eq_left hl]
    simp only [starts,ih,firstWindow,hh]

theorem starts_decompose (k : ℕ) (u v : List A) :
    starts k u v = windows k u ++ boundary k u v := by
  induction u with
  | nil =>
    simpa [starts,windows,boundary,suffix] using
      (windows_short (List.length_take_le k v)).symm
  | cons a u ih =>
    by_cases h : (a::u).length ≤ k
    · rw [windows_short h,List.nil_append,boundary,suffix_short h,
        windows_cut,windows_short (List.length_take_le k v),List.append_nil,
        starts_take_right]
    · have hk : k ≤ u.length := by
        change ¬ u.length+1 ≤ k at h
        omega
      have hh : firstWindow k ((a::u)++v) = firstWindow k ((a::u)++[]) := by
        have hP : (((a::u)++v).take (k+1)) = (a::u).take (k+1) :=
          List.take_append_of_le_length (show (k+1) ≤ (a::u).length from Nat.succ_le_succ hk)
        rw [List.append_nil]
        unfold firstWindow
        rw [hP]
      have hb : boundary k (a::u) v = boundary k u v := by
        have hsub : (a::u).length-k = (u.length-k)+1 := by
          change (u.length+1)-k=(u.length-k)+1
          omega
        unfold boundary suffix
        rw [hsub]
        rfl
      change firstWindow k ((a::u)++v) ++ starts k u v =
        (firstWindow k ((a::u)++[]) ++ windows k u) ++ boundary k (a::u) v
      rw [hh,ih,hb,List.append_assoc]

theorem windows_append (k : ℕ) (u v : List A) :
    windows k (u++v) = windows k u ++ boundary k u v ++ windows k v := by
  rw [windows_cut,starts_decompose]

theorem windows_indexed (k : ℕ) (w : List A) :
    windows k w = (List.range (w.length-k)).map (fun i => (w.drop i).take (k+1)) := by
  induction w with
  | nil => simp [windows,starts]
  | cons a w ih =>
    by_cases h : k ≤ w.length
    · have hsub : (w.length+1)-k=(w.length-k)+1 := by omega
      have hp : ((a::w).take (k+1)).length = k+1 :=
        List.length_take_of_le (Nat.succ_le_succ h)
      change firstWindow k ((a::w)++[]) ++ windows k w =
        (List.range ((w.length+1)-k)).map (fun i => ((a::w).drop i).take (k+1))
      rw [List.append_nil,ih,hsub,List.range_succ_eq_map]
      simp only [firstWindow,hp,if_true,List.singleton_append,List.map_cons,List.drop_zero,
        List.map_map,Function.comp_def,List.drop_succ_cons]
    · have hS : (a::w).length ≤ k := by change w.length+1 ≤ k; omega
      rw [windows_short hS,Nat.sub_eq_zero_of_le hS]
      rfl

theorem windows_only_full (k : ℕ) {w f : List A} (h : f ∈ windows k w) :
    f.length = k+1 := by
  rw [windows_indexed] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  rw [List.length_take_of_le]
  rw [List.length_drop]
  omega

theorem windows_single {k : ℕ} {w : List A} (hw : w.length = k+1) :
    windows k w = [w] := by
  rw [windows_indexed,hw,show k+1-k=1 by omega]
  change [w.take (k+1)] = [w]
  rw [List.take_of_length_le hw.le]

theorem windows_append_letter {k : ℕ} (hk : 0 < k) {w : List A}
    (hw : k ≤ w.length) (a : A) :
    windows k (w++[a]) = windows k w ++ [suffix k w++[a]] := by
  have hP : [a].take k = [a] := List.take_of_length_le hk
  rw [windows_append,boundary,hP,windows_short (show [a].length ≤ k from hk),
    List.append_nil]
  have hL : (suffix k w++[a]).length = k+1 := by
    simp [length_suffix,Nat.min_eq_left hw]
  rw [windows_single hL]

end P13.AppendixSliding
