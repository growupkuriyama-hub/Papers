import P10.Cancellation
import P10.Conjugation
import Mathlib.Data.List.Count

namespace P10
open scoped BigOperators

structure GroupTransform (G : Type*) [Group G] where
  run : G → G
  reverse : Bool
  map_mul : ∀ x y, run (x*y) = if reverse then run y * run x else run x * run y

namespace GroupTransform
variable {G : Type*} [Group G]

def identity : GroupTransform G :=
  ⟨id, false, by intro x y; rfl⟩

def comp (f g : GroupTransform G) : GroupTransform G where
  run := f.run ∘ g.run
  reverse := xor f.reverse g.reverse
  map_mul x y := by
    simp only [Function.comp_apply]
    rw [g.map_mul]
    cases hf : f.reverse <;> cases hg : g.reverse <;> simp [hf,hg,f.map_mul]

theorem map_one (f : GroupTransform G) : f.run 1 = 1 := by
  have h : f.run 1 = f.run 1 * f.run 1 := by
    simpa using f.map_mul 1 1
  apply mul_left_cancel (a := f.run 1)
  simpa only [mul_one] using h.symm

end GroupTransform

inductive WordAtom (H G : Type*) [Group G] where
  | constant (v : G)
  | letter (h : H) (f : GroupTransform G)

abbrev GroupWord (H G : Type*) [Group G] := List (WordAtom H G)

namespace WordAtom
variable {H K G : Type*} [Group G]
def eval (v : H → G) : WordAtom H G → G
  | .constant x => x
  | .letter i f => f.run (v i)

def transform (f : GroupTransform G) : WordAtom H G → WordAtom H G
  | .constant x => .constant (f.run x)
  | .letter i g => .letter i (f.comp g)

def rename (k : H → K) : WordAtom H G → WordAtom K G
  | .constant x => .constant x
  | .letter i f => .letter (k i) f

def label? : WordAtom H G → Option H
  | .constant _ => none
  | .letter i _ => some i

theorem eval_transform (f : GroupTransform G) (v : H → G) (a : WordAtom H G) :
    (a.transform f).eval v = f.run (a.eval v) := by cases a <;> rfl

theorem eval_rename (k : H → K) (v : K → G) (a : WordAtom H G) :
    (a.rename k).eval v = a.eval (v ∘ k) := by cases a <;> rfl

end WordAtom

namespace GroupWord
variable {H K G : Type*} [Group G]

def value (w : GroupWord H G) (v : H → G) : G := (w.map (WordAtom.eval v)).prod

@[simp] theorem value_nil (v : H → G) : value ([] : GroupWord H G) v = 1 := rfl

theorem value_cons (a : WordAtom H G) (w : GroupWord H G) (v : H → G) :
    value (a::w) v = a.eval v * value w v := rfl

theorem value_append (w z : GroupWord H G) (v : H → G) :
    value (w++z) v = value w v * value z v := by
  simp [value, List.prod_append]

def rename (k : H → K) (w : GroupWord H G) : GroupWord K G :=
  w.map (WordAtom.rename k)

theorem value_rename (k : H → K) (w : GroupWord H G) (v : K → G) :
    value (rename k w) v = value w (v ∘ k) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [rename, List.map_cons] at ih ⊢
    rw [value_cons, value_cons, WordAtom.eval_rename, ih]

def act (f : GroupTransform G) (w : GroupWord H G) : GroupWord H G :=
  (if f.reverse then w.reverse else w).map (WordAtom.transform f)

theorem value_act (f : GroupTransform G) (w : GroupWord H G) (v : H → G) :
    value (act f w) v = f.run (value w v) := by
  cases hr : f.reverse
  · induction w with
    | nil => simpa [act,hr] using f.map_one.symm
    | cons a w ih =>
      simp only [act, hr, Bool.false_eq_true, if_false] at ih ⊢
      simp only [List.map_cons, value_cons, WordAtom.eval_transform, ih, f.map_mul, hr]
      rfl
  · induction w with
    | nil => simpa [act,hr] using f.map_one.symm
    | cons a w ih =>
      simp only [act, hr, if_true] at ih ⊢
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        value_append, value_cons, WordAtom.eval_transform, value_nil, mul_one, ih, f.map_mul, hr]
      rfl

def substitute (child : H → GroupWord K G) (w : GroupWord H G) :
    GroupWord K G :=
  w.flatMap fun atom => match atom with
    | .constant x => [.constant x]
    | .letter i f => act f (child i)

theorem value_substitute (child : H → GroupWord K G) (w : GroupWord H G)
    (v : K → G) :
    value (substitute child w) v = value w (fun i => value (child i) v) := by
  induction w with
  | nil => rfl
  | cons atom w ih =>
    cases atom with
    | constant x =>
      simp only [substitute, List.flatMap_cons, List.singleton_append, value_cons,
        WordAtom.eval] at ih ⊢
      rw [ih]
    | letter i f =>
      simp only [substitute, List.flatMap_cons, value_append, value_act, value_cons,
        WordAtom.eval] at ih ⊢
      rw [ih]

def letters (w : GroupWord H G) : List H :=
  w.filterMap WordAtom.label?

theorem letters_transform_map (f : GroupTransform G) (w : GroupWord H G) :
    letters (w.map (WordAtom.transform f)) = letters w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [letters, WordAtom.transform, WordAtom.label?] at ih ⊢ <;> rw [ih]

theorem letters_act [DecidableEq H] (f : GroupTransform G) (w : GroupWord H G) (j : H) :
    (letters (act f w)).count j = (letters w).count j := by
  unfold act
  rw [letters_transform_map]
  cases h : f.reverse <;> simp [h, letters]

theorem letters_rename (k : H → K) (w : GroupWord H G) :
    (rename k w).letters = w.letters.map k := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [rename, letters, WordAtom.label?, WordAtom.rename] at ih ⊢ <;> rw [ih]

theorem count_substitute [Fintype H] [DecidableEq H] [DecidableEq K]
    (c : H → GroupWord K G) (w : GroupWord H G) (j : K) :
    (substitute c w).letters.count j =
      ∑ i, (letters w).count i * (c i).letters.count j := by
  induction w with
  | nil => simp [substitute, letters]
  | cons a w ih =>
    cases a with
    | constant x =>
      simpa [substitute, letters, WordAtom.label?] using ih
    | letter k f =>
      have hleft : (substitute c (.letter k f :: w)).letters.count j =
          (c k).letters.count j + (substitute c w).letters.count j := by
        simp only [substitute, List.flatMap_cons, letters, List.filterMap_append,
          List.count_append]
        congr 1
        exact letters_act f (c k) j
      rw [hleft, ih]
      rw [show ∑ i, (letters (WordAtom.letter k f :: w)).count i *
          (c i).letters.count j =
          ∑ i, ((letters w).count i * (c i).letters.count j +
            (if i = k then (c k).letters.count j else 0)) from ?_]
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
        omega
      · apply Finset.sum_congr rfl
        intro i _
        change (k :: letters w).count i * (c i).letters.count j = _
        by_cases he : i = k
        · subst i
          simp [Nat.add_mul]
        · simp [he, Ne.symm he]

theorem count_sigma_rename {I : Type*} {B : I → Type*}
    [DecidableEq I] [∀ i, DecidableEq (B i)] [DecidableEq (Sigma B)]
    (i : I) (w : GroupWord (B i) G) (j : I) (h : B j) :
    (rename (fun x => Sigma.mk i x) w).letters.count ⟨j,h⟩ =
      if he : i = j then w.letters.count (he.symm ▸ h) else 0 := by
  classical
  rw [letters_rename]
  by_cases he : i = j
  · subst j
    simp only [dif_pos rfl]
    exact List.count_map_of_injective _ _ (fun _ _ hs => by cases hs; rfl) h
  · rw [dif_neg he]
    apply List.count_eq_zero.mpr
    intro hm
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
    exact he (congrArg Sigma.fst hx)

end GroupWord

structure WordObserver {S : Signature.{0}} {G : Type*} [Group G] (a : Algebra S G) where
  word : (f : S.Symbol) → GroupWord (Fin (S.arity f)) G
  value_word : ∀ f v, GroupWord.value (word f) v = a.op f v

def LinearContext.flatten {S : Signature.{0}} {G : Type*} [Group G] {a : Algebra S G}
    (w : WordObserver a) {H : Type} : LinearContext S H → GroupWord H G
  | .ground t => [.constant (t.eval a)]
  | .hole => [.letter PUnit.unit GroupTransform.identity]
  | .fork f cs =>
    (w.word f).substitute fun i => (cs i).flatten w |>.rename (fun x => ⟨i,x⟩)

theorem LinearContext.value_flatten {S : Signature.{0}} {G : Type*} [Group G]
    {a : Algebra S G} (w : WordObserver a) {H : Type}
    (c : LinearContext S H) (v : H → G) :
    GroupWord.value (c.flatten w) v = c.value a v := by
  induction c with
  | ground t => simp [flatten, LinearContext.value, GroupWord.value_cons, WordAtom.eval]
  | hole =>
    simp [flatten, LinearContext.value, GroupWord.value_cons, WordAtom.eval, GroupTransform.identity]
  | fork f cs ih =>
    rw [flatten, GroupWord.value_substitute, w.value_word, LinearContext.value]
    congr 1
    funext i
    rw [GroupWord.value_rename, ih]
    rfl

def WordObserver.Linear {S : Signature.{0}} {G : Type*} [Group G]
    {a : Algebra S G} (w : WordObserver a) : Prop :=
  ∀ f i, (w.word f).letters.count i = 1

theorem LinearContext.flatten_linear {S : Signature.{0}} {G : Type*} [Group G]
    {a : Algebra S G} (w : WordObserver a) (hw : w.Linear)
    {H : Type} (c : LinearContext S H) (h : H) :
    open Classical in
    (c.flatten w).letters.count h = 1 := by
  classical
  induction c with
  | ground t => exact PEmpty.elim h
  | hole => cases h; simp [flatten, GroupWord.letters, WordAtom.label?]
  | @fork f K cs ih =>
    obtain ⟨j,h⟩ := h
    letI : DecidableEq (Sigma K) := Classical.decEq _
    rw [flatten]
    rw [@GroupWord.count_substitute _ _ _ _ _ _ (Classical.decEq _)]
    have hword := hw f
    simp only [hword, Nat.one_mul]
    have hval (i) : ((cs i).flatten w |>.rename (fun x => Sigma.mk i x)).letters.count
        ⟨j,h⟩ = if i = j then 1 else 0 := by
      rw [GroupWord.count_sigma_rename]
      split
      · next he => subst i; simpa using ih j h
      · next he => simp [he]
    rw [show (∑ i, ((cs i).flatten w |>.rename (fun x => Sigma.mk i x)).letters.count ⟨j,h⟩) =
      ∑ i : Fin (S.arity f), if i = j then 1 else 0 from Finset.sum_congr rfl (fun i _ => hval i)]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

end P10
