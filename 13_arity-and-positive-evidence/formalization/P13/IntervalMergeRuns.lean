import P13.IntervalMergePartitions
import Mathlib.Data.List.Chain

/-! Literal row compression. Every maximal consecutive run belonging
to one child is a single item. Expansion, successive-owner separation
and length charges use the same executable scanner. -/
namespace P13.IntervalMerge

variable {A J X : Type*} [DecidableEq J]
abbrev Atom (A J X : Type*) := A ⊕ (J×X)
abbrev Run (A J X : Type*) := A ⊕ (J×List X)

def attachRun (j : J) (x : X) : List (Run A J X) → List (Run A J X)
  | .inr (j',xs)::tail =>
    if j=j' then .inr (j,x::xs)::tail else .inr (j,[x])::.inr (j',xs)::tail
  | a::tail => .inr (j,[x])::a::tail
  | [] => [.inr (j,[x])]

def pack : List (Atom A J X) → List (Run A J X)
  | [] => []
  | .inl a::xs => .inl a::pack xs
  | .inr (j,x)::xs => attachRun j x (pack xs)

def expandRun : Run A J X → List (Atom A J X)
  | .inl a => [.inl a]
  | .inr (j,xs) => xs.map (fun x => .inr (j,x))

def expand (xs : List (Run A J X)) : List (Atom A J X) :=
  (xs.map expandRun).flatten

omit [DecidableEq J] in
@[simp] theorem expand_cons (x : Run A J X) (xs : List (Run A J X)) :
    expand (x::xs)=expandRun x++expand xs := rfl

omit [DecidableEq J] in
@[simp] theorem expand_append (xs ys : List (Run A J X)) :
    expand (xs++ys)=expand xs++expand ys := by simp [expand,List.flatten_append]

theorem expand_attach (j : J) (x : X) (ys : List (Run A J X)) :
    expand (attachRun j x ys)=.inr (j,x)::expand ys := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    rcases y with a|⟨j',xs⟩
    · rfl
    · by_cases h : j=j'
      · subst j'
        simp [attachRun,expandRun]
      · simp [attachRun,h,expandRun]

theorem expand_pack (xs : List (Atom A J X)) : expand (pack xs)=xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rcases y with a|⟨j,x⟩
    · simp only [pack,expand_cons,expandRun,List.singleton_append,ih]
    · simp only [pack,expand_attach,ih]

def separates : Run A J X → Run A J X → Prop
  | .inr (j,_),.inr (k,_) => j≠k
  | _,_ => True

def separated : List (Run A J X) → Prop
  | [] | [_] => True
  | a::b::t => separates a b ∧ separated (b::t)

theorem separated_attach (j : J) (x : X) (ys : List (Run A J X)) (hy : separated ys) :
    separated (attachRun j x ys) := by
  cases ys with
  | nil => trivial
  | cons y ys =>
    rcases y with a|⟨j',xs⟩
    · exact ⟨trivial,hy⟩
    · by_cases h : j=j'
      · subst j'
        simp only [attachRun,if_true]
        cases ys with
        | nil => trivial
        | cons a ys =>
          cases a <;> exact hy
      · rw [attachRun,if_neg h]
        exact ⟨h,hy⟩

theorem separated_pack (xs : List (Atom A J X)) : separated (pack xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rcases a with a|⟨j,x⟩
    · rw [pack]
      cases hx : pack xs with
      | nil => trivial
      | cons b bs => exact ⟨trivial,by simpa only [hx] using ih⟩
    · exact separated_attach j x _ ih

def runPositive : Run A J X → Prop
  | .inl _ => True
  | .inr (_,xs) => xs≠[]

theorem positive_attach (j : J) (x : X) (rs : List (Run A J X))
    (h : ∀ r∈rs,runPositive r) : ∀ r∈attachRun j x rs,runPositive r := by
  cases rs with
  | nil =>
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact List.cons_ne_nil _ _
  | cons r rs =>
    rcases r with a|⟨j',xs⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact List.cons_ne_nil _ _
      · exact h y hy
    · by_cases he : j=j'
      · subst j'
        intro y hy
        simp only [attachRun,if_true,List.mem_cons] at hy
        rcases hy with rfl|hy
        · exact List.cons_ne_nil _ _
        · exact h y (List.mem_cons_of_mem _ hy)
      · intro y hy
        rw [attachRun,if_neg he] at hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact List.cons_ne_nil _ _
        · exact h y hy

theorem positive_pack (xs : List (Atom A J X)) : ∀ r∈pack xs,runPositive r := by
  induction xs with
  | nil => simp [pack]
  | cons a xs ih =>
    rcases a with a|⟨j,x⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hh
      · trivial
      · exact ih r hh
    · exact positive_attach j x _ ih

theorem length_attach (j : J) (x : X) (rs : List (Run A J X)) :
    (attachRun j x rs).length≤rs.length+1 := by
  cases rs with
  | nil => exact le_rfl
  | cons r rs =>
    rcases r with a|⟨j',xs⟩
    · exact le_rfl
    · by_cases h : j=j' <;> simp [attachRun,h,Nat.le_succ]

theorem length_pack (xs : List (Atom A J X)) : (pack xs).length≤xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with a|⟨j,x⟩
    · exact Nat.succ_le_succ ih
    · exact (length_attach j x _).trans (Nat.succ_le_succ ih)

def selectAtom (j : J) : Atom A J X → Option X
  | .inl _ => none
  | .inr (j',x) => if j=j' then some x else none

def selectGroup (j : J) : Run A J X → Option (List X)
  | .inl _ => none
  | .inr (j',xs) => if j=j' then some xs else none

def atomIndices (j : J) (xs : List (Atom A J X)) : List X :=
  xs.filterMap (selectAtom j)

def runGroups (j : J) (ys : List (Run A J X)) : List (List X) :=
  ys.filterMap (selectGroup j)

theorem select_atom_map (j j' : J) (xs : List X) :
    atomIndices j (xs.map (fun x => (.inr (j',x) : Atom A J X)))=(if j=j' then xs else []) := by
  induction xs with
  | nil => simp [atomIndices]
  | cons x xs ih =>
    by_cases h : j=j'
    · simpa only [atomIndices,List.map_cons,List.filterMap_cons,selectAtom,if_pos h] using
        congrArg (x::·) ih
    · simpa only [atomIndices,List.map_cons,List.filterMap_cons,selectAtom,if_neg h] using ih

theorem atomIndices_expand (j : J) (ys : List (Run A J X)) :
    atomIndices j (expand ys)=(runGroups j ys).flatten := by
  induction ys with
  | nil => rfl
  | cons r rs ih =>
    rw [expand_cons]
    have he : atomIndices j (expandRun r++expand rs)=
        atomIndices j (expandRun r)++atomIndices j (expand rs) :=
      List.filterMap_append ..
    rw [he,ih]
    rcases r with a|⟨j',xs⟩
    · rfl
    · rw [expandRun,select_atom_map]
      by_cases h : j=j' <;> simp [runGroups,selectGroup,h]

theorem child_groups_flatten (j : J) (xs : List (Atom A J X)) :
    (runGroups j (pack xs)).flatten=atomIndices j xs :=
  (atomIndices_expand j _).symm.trans (congrArg (atomIndices j) (expand_pack xs))

theorem child_groups_positive (j : J) (rs : List (Run A J X))
    (h : ∀ r∈rs,runPositive r) : ∀ xs∈runGroups j rs,xs≠[] := by
  intro ws hw
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hw
  have hR := h r hr
  rcases r with a|⟨j',xs⟩
  · cases he
  · by_cases h : j=j'
    · have hX : xs=ws := by simpa [selectGroup,h] using he
      exact hX ▸ hR
    · simp [selectGroup,h] at he

end P13.IntervalMerge
