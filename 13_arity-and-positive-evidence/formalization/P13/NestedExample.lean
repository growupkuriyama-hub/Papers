import P13.CrossingExample
import P13.DiagnosticSupport.CayleyShortPaths

/-! Example 5.5, nested variant. The alphabet is a,b,#,c,d in order.
The two inductive predicates are precisely the derivations of
B → b#c | bBc and S → aBd | aSd. -/
namespace P13.Examples.Nested
open P11.FixedTyping P13.TupleContext
open P13.Examples.Crossing (Letter Sorted contentTyping)

def word (n m : ℕ) : List Letter :=
  List.replicate n 0++List.replicate m 1++[2]++List.replicate m 3++List.replicate n 4

def language : Set (Word Letter) :=
  {w | ∃ n m, 0<n ∧ 0<m ∧ w.toList=word n m}

def wellFormed (l : List Letter) : Prop :=
  Sorted l ∧ 0<l.count 0 ∧ 0<l.count 1 ∧ l.count 2=1 ∧ l.count 0=l.count 4 ∧ l.count 1=l.count 3

theorem word_sorted (n m : ℕ) : Sorted (word n m) := by
  simp [Sorted,word,List.pairwise_append,List.pairwise_replicate,List.mem_replicate]
  constructor
  · intro a h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  · intro _ a h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem word_counts (n m : ℕ) :
    (word n m).count 0=n ∧ (word n m).count 1=m ∧ (word n m).count 2=1 ∧
    (word n m).count 3=m ∧ (word n m).count 4=n := by
  simp [word,List.count_append,List.count_replicate,List.count_cons]

theorem membership_counts (w : Word Letter) : w∈language ↔ wellFormed w.toList := by
  constructor
  · rintro ⟨n,m,hn,hm,he⟩
    obtain ⟨h0,h1,h2,h3,h4⟩ := word_counts n m
    exact he ▸ ⟨word_sorted n m,by rwa [h0],by rwa [h1],h2,h0.trans h4.symm,h1.trans h3.symm⟩
  · rintro ⟨hs,hn,hm,hSep,hac,hbd⟩
    let n := w.toList.count 0
    let m := w.toList.count 1
    obtain ⟨h0,h1,h2,h3,h4⟩ := word_counts n m
    have hp : w.toList.Perm (word n m) := by
      apply List.perm_iff_count.mpr
      intro a
      fin_cases a
      · exact h0.symm
      · exact h1.symm
      · exact hSep.trans h2.symm
      · exact hbd.symm.trans h3.symm
      · exact hac.symm.trans h4.symm
    exact ⟨n,m,hn,hm,List.eq_of_perm_of_sorted hp hs (word_sorted n m)⟩

theorem nested_substitution (k : ℕ) : SubAt contentTyping language k :=
  Crossing.nested_balances language membership_counts k

theorem nested_untyped_failure {S : Type*} [Semigroup S] (s : PosWord Letter →ₙ* S)
    (constant : ∀ x y, s x = s y) : ¬ SubAt s language 1 := by
  intro h
  let x : PosWord Letter := ⟨FreeMonoid.ofList [1,2,3], by intro he; cases he⟩
  let y : PosWord Letter := ⟨FreeMonoid.ofList [0,1,2,3,4], by intro he; cases he⟩
  have dist := (subAt_one_iff s language).mp h (constant x y)
    ⟨FreeMonoid.of 0,FreeMonoid.of 4,⟨1,1,by decide,by decide,rfl⟩,⟨2,1,by decide,by decide,rfl⟩⟩
  have bad := (dist 1 1).mpr ⟨1,1,by decide,by decide,rfl⟩
  have hn := ((membership_counts _).mp bad).2.1
  exact (by decide : ¬ 0 < ([1,2,3] : List Letter).count 0) hn

inductive Inner : List Letter → Prop where
  | base : Inner [1,2,3]
  | more {w} : Inner w → Inner ([1] ++ w ++ [3])

inductive Outer : List Letter → Prop where
  | base {w} : Inner w → Outer ([0] ++ w ++ [4])
  | more {w} : Outer w → Outer ([0] ++ w ++ [4])

private def center (m : ℕ) : List Letter :=
  List.replicate m 1 ++ [2] ++ List.replicate m 3

private theorem center_step (m : ℕ) :
    center (m+1) = [1] ++ center m ++ [3] := by
  unfold center
  rw [List.replicate_succ, List.replicate_add]
  simp [List.append_assoc, List.replicate_succ]

private theorem outer_step (n m : ℕ) :
    word (n+1) m = [0] ++ word n m ++ [4] := by
  unfold word
  rw [List.replicate_succ, List.replicate_add]
  simp [List.append_assoc, List.replicate_succ]

private theorem inner_exact (w : List Letter) :
    Inner w ↔ ∃ m, 0<m ∧ w=center m := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨1,by decide,rfl⟩
    | more _ ih =>
      obtain ⟨m,_,rfl⟩ := ih
      exact ⟨m+1,Nat.succ_pos _, (center_step m).symm⟩
  · rintro ⟨m,hm,rfl⟩
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact .base
      | succ m => rw [center_step]; exact .more (ih (Nat.succ_pos _))

theorem nested_grammar_exact (w : Word Letter) : Outer w.toList ↔ w∈language := by
  change Outer w.toList ↔ ∃ n m, 0<n ∧ 0<m ∧ w.toList=word n m
  generalize w.toList = l
  constructor
  · intro h
    induction h with
    | base hi =>
      obtain ⟨m,hm,rfl⟩ := (inner_exact _).mp hi
      exact ⟨1,m,by decide,hm,rfl⟩
    | more _ ih =>
      obtain ⟨n,m,_,hm,rfl⟩ := ih
      exact ⟨n+1,m,Nat.succ_pos _,hm,(outer_step n m).symm⟩
  · rintro ⟨n,m,hn,hm,rfl⟩
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => exact .base ((inner_exact (center m)).mpr ⟨m,hm,rfl⟩)
      | succ n => rw [outer_step]; exact .more (ih (Nat.succ_pos _))

/-- Every finite-state recognizer would distinguish all positive a-prefixes. -/
theorem nested_not_regular {Q : Type*} [Fintype Q] (step : Q → Letter → Q) (q : Q)
    (final : Set Q) :
    ¬ ∀ l, Cayley.run step q l ∈ final ↔ FreeMonoid.ofList l ∈ language := by
  intro accepts
  let state (n : ℕ) := Cayley.run step q (List.replicate (n+1) 0)
  have inj : Function.Injective state := by
    intro i j eq
    let tail := [1,2,3] ++ List.replicate (i+1) (4 : Letter)
    have ha : Cayley.run step q (List.replicate (i+1) 0 ++ tail) ∈ final := by
      apply (accepts _).mpr
      refine ⟨i+1,1,Nat.succ_pos _,by decide,?_⟩
      simp [tail,word,List.append_assoc]
    rw [Cayley.run_append] at ha
    change Cayley.run step (state i) tail ∈ final at ha
    rw [eq] at ha
    have h := ((membership_counts _).mp ((accepts (List.replicate (j+1) 0 ++ tail)).mp
      (by rw [Cayley.run_append]; exact ha))).2.2.2.2.1
    simp [tail,List.count_append,List.count_replicate,List.count_cons] at h
    omega
  let f : Fin (Fintype.card Q + 1) → Q := fun i => state i.val
  have hf : Function.Injective f := fun _ _ e => Fin.ext (inj e)
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hh
  omega

end P13.Examples.Nested
