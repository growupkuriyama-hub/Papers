import P13.TextObstruction
import P13.CrossingExample

namespace P13.Examples.ThreeBlocks
open P11 P11.FixedTyping
set_option maxHeartbeats 900000

abbrev A := Fin 5

def w (n : ℕ) : List A :=
  List.replicate n 0++[1]++List.replicate n 2++[3]++List.replicate n 4

def L : Set (Word A) := Set.range fun n => FreeMonoid.ofList (w n)

/-- A rank-one two-component grammar: start by concatenation, and
B → (b,d) | (a x c,y e) on a single child B(x,y). -/
inductive Pair : List A → List A → Prop where
  | base : Pair [1] [3]
  | step {x y} : Pair x y → Pair (0::(x++[2])) (y++[4])

def leftBlock (n : ℕ) : List A := List.replicate n 0++[1]++List.replicate n 2
def rightBlock (n : ℕ) : List A := [3]++List.replicate n 4

private theorem nextL (n : ℕ) : leftBlock (n+1)=0::(leftBlock n++[2]) := by
  unfold leftBlock
  rw [List.replicate_succ,List.replicate_add]
  simp [List.append_assoc,List.replicate_succ]

private theorem nextR (n : ℕ) : rightBlock (n+1)=rightBlock n++[4] := by
  unfold rightBlock
  rw [List.replicate_add]
  simp [List.append_assoc]

theorem pair_exact (x y : List A) : Pair x y ↔ ∃ n, x=leftBlock n ∧ y=rightBlock n := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨0,rfl,rfl⟩
    | step _ ih =>
      obtain ⟨n,rfl,rfl⟩ := ih
      exact ⟨n+1,(nextL n).symm,(nextR n).symm⟩
  · rintro ⟨n,rfl,rfl⟩
    induction n with
    | zero => exact .base
    | succ n ih => rw [nextL,nextR]; exact .step ih

theorem grammar_exact (v : Word A) : v∈L ↔ ∃ x y, Pair x y ∧ v.toList=x++y := by
  have h (n : ℕ) : w n=leftBlock n++rightBlock n := by
    simp only [w,leftBlock,rightBlock,List.append_assoc]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨_,_,(pair_exact _ _).mpr ⟨n,rfl,rfl⟩,h n⟩
  · rintro ⟨x,y,hxy,he⟩
    obtain ⟨n,rfl,rfl⟩ := (pair_exact _ _).mp hxy
    exact ⟨n,FreeMonoid.toList.injective ((h n).trans he.symm)⟩

theorem sorted_w (n : ℕ) : (w n).Pairwise (·≤·) := by
  simp [w,List.pairwise_append,List.pairwise_replicate,List.mem_replicate]
  intro a h
  rcases h with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> decide

private theorem counts (n : ℕ) :
    (w n).count 0=n ∧ (w n).count 1=1 ∧ (w n).count 2=n ∧
    (w n).count 3=1 ∧ (w n).count 4=n := by
  simp [w,List.count_append,List.count_replicate,List.count_cons]

theorem infinite_L : L.Infinite := by
  unfold L
  apply Set.infinite_range_of_injective
  intro i j he
  have hw : w i=w j := congrArg FreeMonoid.toList he
  exact (counts i).1.symm.trans ((congrArg (fun x : List A => x.count 0) hw).trans (counts j).1)

private theorem zero {a : A} {l : List A} (h : a∉l) : l.count a=0 :=
  Nat.eq_zero_of_not_pos (fun he => h (List.count_pos_iff.mp he))

private def Pure (l : List A) (a : A) : Prop := ∀ b∈l, b=a

private theorem Pure.zero_of_ne {l : List A} {a b : A} (h : Pure l a) (hn : b≠a) :
    l.count b=0 := zero fun hb => hn (h _ hb)

private theorem Pure.form {l : List A} {a : A} (h : Pure l a) :
    l = List.replicate (l.count a) a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e := h b (by simp)
    subst b
    have t := ih (fun x hx => h x (by simp [hx]))
    simp only [List.count_cons_self,List.replicate_succ]
    exact congrArg (List.cons a) t

private theorem outer {l x r y : List A} {m n : ℕ}
    (hx : l++x++r=w m) (hy : l++y++r=w n) (hne : m≠n) : Pure l 0 ∧ Pure r 4 := by
  have sx := sorted_w m
  have sy := sorted_w n
  rw [←hx,List.pairwise_append,List.pairwise_append] at sx
  rw [←hy,List.pairwise_append,List.pairwise_append] at sy
  have cx := counts m
  have cy := counts n
  rw [←hx] at cx
  rw [←hy] at cy
  simp only [List.count_append] at cx cy
  constructor
  · intro a ha
    by_contra he
    have hn := (by decide : ∀ b : Fin 5, b≠0 → ¬ b≤0) a he
    have h1 := zero (show (0:A)∉x from fun h => hn (sx.1.2.2 _ ha _ h))
    have h2 := zero (show (0:A)∉y from fun h => hn (sy.1.2.2 _ ha _ h))
    omega
  · intro a ha
    by_contra he
    have hn := (by decide : ∀ b : Fin 5, b≠4 → ¬ 4≤b) a he
    have h1 := zero (show (4:A)∉x from fun h => hn (sx.2.2 _ (List.mem_append_right _ h) _ ha))
    have h2 := zero (show (4:A)∉y from fun h => hn (sy.2.2 _ (List.mem_append_right _ h) _ ha))
    omega

private theorem rigidity {l x r p q : List A} {m k : ℕ}
    (hx : l++x++r=w m) (hl : Pure l 0) (hr : Pure r 4) (hp : p++x++q=w k) :
    p=l ∧ q=r := by
  have sp := sorted_w k
  rw [←hp,List.pairwise_append,List.pairwise_append] at sp
  have cx := counts m
  have cp := counts k
  rw [←hx] at cx
  rw [←hp] at cp
  simp only [List.count_append] at cx cp
  have x1 : x.count 1=1 := by
    have := hl.zero_of_ne (by decide : (1:A)≠0)
    have := hr.zero_of_ne (by decide : (1:A)≠4)
    omega
  have x3 : x.count 3=1 := by
    have := hl.zero_of_ne (by decide : (3:A)≠0)
    have := hr.zero_of_ne (by decide : (3:A)≠4)
    omega
  have left : Pure p 0 := by
    intro a ha
    have h := sp.1.2.2 a ha 1 (List.count_pos_iff.mp (by omega))
    have hn : a≠1 := by
      intro e
      have : 0<p.count 1 := List.count_pos_iff.mpr (e ▸ ha)
      omega
    exact (by decide : ∀ b : Fin 5, b≤1 → b≠1 → b=0) a h hn
  have right : Pure q 4 := by
    intro a ha
    have h := sp.2.2 3 (List.mem_append_right _ (List.count_pos_iff.mp (by omega))) a ha
    have hn : a≠3 := by
      intro e
      have : 0<q.count 3 := List.count_pos_iff.mpr (e ▸ ha)
      omega
    exact (by decide : ∀ b : Fin 5, 3≤b → b≠3 → b=4) a h hn
  have he : k=m := by
    have := left.zero_of_ne (by decide : (2:A)≠0)
    have := right.zero_of_ne (by decide : (2:A)≠4)
    have := hl.zero_of_ne (by decide : (2:A)≠0)
    have := hr.zero_of_ne (by decide : (2:A)≠4)
    omega
  constructor
  · have := right.zero_of_ne (by decide : (0:A)≠4)
    have := hr.zero_of_ne (by decide : (0:A)≠4)
    exact left.form.trans ((congrArg (fun n => List.replicate n (0:A))
      (show p.count 0=l.count 0 by omega)).trans hl.form.symm)
  · have := left.zero_of_ne (by decide : (4:A)≠0)
    have := hl.zero_of_ne (by decide : (4:A)≠0)
    exact right.form.trans ((congrArg (fun n => List.replicate n (4:A))
      (show q.count 4=r.count 4 by omega)).trans hr.form.symm)

theorem all_subsets {S : Type*} [Semigroup S] (s : PosWord A →ₙ* S)
    {K : Set (Word A)} (hK : K⊆L) : SubOne K s := by
  rintro x y _ ⟨l,r,hx,hy⟩ p q
  obtain ⟨m,hm⟩ := hK hx
  obtain ⟨n,hn⟩ := hK hy
  by_cases he : m=n
  · subst n
    have h : x.val=y.val := mul_left_cancel (mul_right_cancel (hm.symm.trans hn))
    rw [h]
  have read {u v z : Word A} {i : ℕ} (e : FreeMonoid.ofList (w i)=u*v*z) :
      u.toList++v.toList++z.toList=w i := by
    rw [←FreeMonoid.toList_mul,←FreeMonoid.toList_mul,←e]
    rfl
  obtain ⟨hl,hr⟩ := outer (read hm) (read hn) he
  constructor
  · intro h
    obtain ⟨_,hb⟩ := hK h
    obtain ⟨h1,h2⟩ := rigidity (read hm) hl hr (read hb)
    rw [FreeMonoid.toList.injective h1,FreeMonoid.toList.injective h2]
    assumption
  · intro h
    obtain ⟨_,hb⟩ := hK h
    obtain ⟨h1,h2⟩ := rigidity (read hn) hl hr (read hb)
    rw [FreeMonoid.toList.injective h1,FreeMonoid.toList.injective h2]
    assumption

theorem not_learnable [Encodable (Word A)] {H : Type} (f : List (Word A) → H)
    (lang : H → Set (Word A)) (finite : ∀ F : Set (Word A), F⊆L → F.Finite →
      F.Nonempty → TxtExOn f lang F) : ¬ TxtExOn f lang L :=
  finite_obstruction infinite_L f lang finite

end P13.Examples.ThreeBlocks
