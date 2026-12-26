import P13.GeometryIntervals
import Mathlib.Data.List.Sort

/-! The crossing example in §3: the support typing preserves the
order constraints across component boundaries. An accepting
shared context forces the same two additive balances and the
same contribution to the separator count. -/
namespace P13.Examples.Crossing
open P11.FixedTyping P13.TupleContext

abbrev Letter := Fin 5

def word (n m : ℕ) : List Letter :=
  List.replicate n 0++List.replicate m 1++[2]++List.replicate n 3++List.replicate m 4

def language : Set (Word Letter) :=
  {w | ∃ n m, 0<n ∧ 0<m ∧ w.toList=word n m}

def Sorted (l : List Letter) : Prop := l.Pairwise (·≤·)

def wellFormed (l : List Letter) : Prop :=
  Sorted l ∧ 0<l.count 0 ∧ 0<l.count 1 ∧ l.count 2=1 ∧ l.count 0=l.count 3 ∧ l.count 1=l.count 4

theorem word_sorted (n m : ℕ) : Sorted (word n m) := by
  simp [Sorted,word,List.pairwise_append,List.pairwise_replicate,List.mem_replicate]
  constructor
  · intro a h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  · intro _ a h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem word_counts (n m : ℕ) :
    (word n m).count 0=n ∧ (word n m).count 1=m ∧ (word n m).count 2=1 ∧
    (word n m).count 3=n ∧ (word n m).count 4=m := by
  simp [word,List.count_append,List.count_replicate,List.count_cons]

theorem membership_counts (w : Word Letter) : w∈language ↔ wellFormed w.toList := by
  constructor
  · rintro ⟨n,m,hn,hm,he⟩
    obtain ⟨h0,h1,h2,h3,h4⟩ := word_counts n m
    exact he ▸ ⟨word_sorted n m,by rwa [h0],by rwa [h1],h2,h0.trans h3.symm,h1.trans h4.symm⟩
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
      · exact hac.symm.trans h3.symm
      · exact hbd.symm.trans h4.symm
    exact ⟨n,m,hn,hm,List.eq_of_perm_of_sorted hp hs (word_sorted n m)⟩

def Contents := {s : Finset Letter // s.Nonempty}

instance : Semigroup Contents where
  mul s t := ⟨s.val∪t.val,s.property.mono Finset.subset_union_left⟩
  mul_assoc s t u := Subtype.ext (Finset.union_assoc s.val t.val u.val)

private theorem contents_nonempty (w : PosWord Letter) : (w.val.toList.toFinset).Nonempty := by
  have h : w.val.toList≠[] := by
    intro e
    exact w.property ((FreeMonoid.ofList_toList _).symm.trans (congrArg FreeMonoid.ofList e))
  obtain ⟨a,as,ha⟩ := List.exists_cons_of_ne_nil h
  exact ⟨a,by simp [ha]⟩

def contentTyping : PosWord Letter →ₙ* Contents where
  toFun w := ⟨w.val.toList.toFinset,contents_nonempty w⟩
  map_mul' x y := by
    apply Subtype.ext
    change (x.val*y.val).toList.toFinset=x.val.toList.toFinset∪y.val.toList.toFinset
    simp [FreeMonoid.toList_mul,List.toFinset_append]

theorem content_typing_onto : Function.Surjective contentTyping := by
  intro C
  have hp : FreeMonoid.ofList C.val.toList≠(1 : Word Letter) := by
    intro e
    have he := congrArg (fun w : Word Letter => w.toList.toFinset) e
    have hz : C.val=∅ := by simpa using he
    exact C.property.ne_empty hz
  refine ⟨⟨FreeMonoid.ofList C.val.toList,hp⟩,Subtype.ext ?_⟩
  exact C.val.toList_toFinset

def fullContents : Contents := ⟨Finset.univ,⟨0,Finset.mem_univ _⟩⟩

@[simp] theorem contents_mul_full (s : Contents) : s*fullContents=fullContents :=
  Subtype.ext (by change s.val∪Finset.univ=Finset.univ; ext a; simp)

@[simp] theorem full_mul_contents (s : Contents) : fullContents*s=fullContents :=
  Subtype.ext (by change Finset.univ∪s.val=Finset.univ; ext a; simp)

theorem minimal_contents (K : MinimalIdeal Contents) : K.carrier={fullContents} := by
  apply Set.Subset.antisymm
  · apply K.least
    · exact ⟨fullContents,rfl⟩
    · intro x y hy
      change y=fullContents at hy
      subst y
      exact contents_mul_full x
    · intro x y hx
      change x=fullContents at hx
      subst x
      exact full_mul_contents y
  · obtain ⟨x,hx⟩ := K.nonempty
    intro s hs
    change s=fullContents at hs
    subst s
    simpa using K.mul_mem_left (x:=fullContents) hx

private def positiveWord (l : List Letter) (h : l≠[]) : PosWord Letter :=
  ⟨FreeMonoid.ofList l,fun e => h (congrArg FreeMonoid.toList e)⟩

def ab := positiveWord [0,1] (by decide)
def ba := positiveWord [1,0] (by decide)
def pairContents := contentTyping ab

theorem crossing_bad_fibre (K : MinimalIdeal Contents) :
    pairContents*pairContents=pairContents ∧ pairContents∉K.carrier ∧ ¬CommFibre contentTyping pairContents := by
  refine ⟨Subtype.ext (Finset.union_idempotent _),?_,?_⟩
  · rw [minimal_contents]
    intro h
    have hSet : pairContents.val=Finset.univ := congrArg Subtype.val h
    have hMem : (2 : Letter)∈pairContents.val := hSet.symm ▸ Finset.mem_univ _
    exact (by decide : ¬(2 : Letter)∈([0,1] : List Letter).toFinset) hMem
  · intro hc
    have hba : contentTyping ba=pairContents := by
      apply Subtype.ext
      change ([1,0] : List Letter).toFinset=([0,1] : List Letter).toFinset
      decide
    have he := congrArg FreeMonoid.toList (hc ab ba rfl hba)
    exact (by decide : ([0,1,1,0] : List Letter)≠[1,0,0,1]) he

private def Profile (l r : List Letter) : Prop :=
  l.toFinset=r.toFinset ∧ (Sorted l↔Sorted r)

private theorem Profile.reflexive (l : List Letter) : Profile l l := ⟨rfl,Iff.rfl⟩

private theorem Profile.append {l r s t : List Letter} (h : Profile l r) (g : Profile s t) :
    Profile (l++s) (r++t) := by
  have hm (j : Letter) : j∈l ↔ j∈r := by
    rw [←List.mem_toFinset,h.1,List.mem_toFinset]
  have hn (j : Letter) : j∈s ↔ j∈t := by
    rw [←List.mem_toFinset,g.1,List.mem_toFinset]
  refine ⟨by simp [List.toFinset_append,h.1,g.1],?_⟩
  unfold Sorted
  rw [List.pairwise_append,List.pairwise_append]
  constructor
  · rintro ⟨hl,hs,he⟩
    exact ⟨h.2.mp hl,g.2.mp hs,fun a ha b hb => he a ((hm a).mpr ha) b ((hn b).mpr hb)⟩
  · rintro ⟨hr,ht,he⟩
    exact ⟨h.2.mpr hr,g.2.mpr ht,fun a ha b hb => he a ((hm a).mp ha) b ((hn b).mp hb)⟩

private theorem product_profile {k : ℕ} (l r : Fin k→Word Letter)
    (h : ∀ i, Profile (l i).toList (r i).toList) :
    Profile (List.ofFn l).prod.toList (List.ofFn r).prod.toList := by
  induction k with
  | zero => exact Profile.reflexive _
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,FreeMonoid.toList_mul,FreeMonoid.toList_mul]
    exact (h 0).append (ih _ _ fun i => h i.succ)

private theorem contextual_profile {k : ℕ} (E : TupleContext Letter k) (x y : Tuple Letter k)
    (h : ∀ i, Profile (x i).val.toList (y i).val.toList) :
    Profile (E.fill x).toList (E.fill y).toList := by
  change Profile (E.left*(E.slotBlocks x).prod*E.right).toList (E.left*(E.slotBlocks y).prod*E.right).toList
  simp only [FreeMonoid.toList_mul]
  exact ((Profile.reflexive _).append
    (product_profile _ _ (fun i => by
      simp only [FreeMonoid.toList_mul]
      exact (h i).append (Profile.reflexive _)))).append (Profile.reflexive _)

private theorem component_sorted {k : ℕ} (E : TupleContext Letter k) (x : Tuple Letter k)
    (h : Sorted (E.fill x).toList) (i : Fin k) : Sorted (x i).val.toList := by
  obtain ⟨p,s,hFill,_⟩ := E.slot_exact_factor x i
  rw [hFill,FreeMonoid.toList_mul,FreeMonoid.toList_mul,List.append_assoc] at h
  exact (List.pairwise_append.mp (List.pairwise_append.mp h).2.1).1

private theorem product_count (a : Letter) (xs : List (Word Letter)) :
    xs.prod.toList.count a=(xs.map (fun z => z.toList.count a)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.prod_cons,FreeMonoid.toList_mul,List.count_append,List.map_cons,List.sum_cons,ih]

private def insideCount {k : ℕ} (x : Tuple Letter k) (a : Letter) : ℕ :=
  ∑ i, (x i).val.toList.count a

private def exteriorCount {k : ℕ} (E : TupleContext Letter k) (a : Letter) : ℕ :=
  E.left.toList.count a+(∑ i, (E.afterHole i).toList.count a)+E.right.toList.count a

private theorem fill_count {k : ℕ} (E : TupleContext Letter k) (x : Tuple Letter k) (a : Letter) :
    (E.fill x).toList.count a=exteriorCount E a+insideCount x a := by
  change (E.left*(E.slotBlocks x).prod*E.right).toList.count a=_
  simp only [FreeMonoid.toList_mul,List.count_append,product_count,slotBlocks,List.map_ofFn,Function.comp_def,
    List.sum_ofFn,Finset.sum_add_distrib,exteriorCount,insideCount]
  omega

private theorem balance_substitution (L : Set (Word Letter)) (c d : Letter)
    (spec : ∀ w, w∈L ↔ Sorted w.toList ∧ 0<w.toList.count 0 ∧ 0<w.toList.count 1 ∧
      w.toList.count 2=1 ∧ w.toList.count 0=w.toList.count c ∧ w.toList.count 1=w.toList.count d)
    (k : ℕ) : SubAt contentTyping L k := by
  intro x y hType hShare
  obtain ⟨E,heX,heY⟩ := hShare
  obtain ⟨sX,p0X,p1X,c2X,c03X,c14X⟩ := (spec _).mp heX
  obtain ⟨sY,p0Y,p1Y,c2Y,c03Y,c14Y⟩ := (spec _).mp heY
  have profiles (i : Fin k) : Profile (x i).val.toList (y i).val.toList :=
    ⟨congrArg Subtype.val (congrFun hType i),iff_of_true (component_sorted E x sX i) (component_sorted E y sY i)⟩
  have hSep : insideCount x 2=insideCount y 2 := by
    rw [fill_count] at c2X c2Y
    omega
  have hPair0 : insideCount x 0+insideCount y c=insideCount y 0+insideCount x c := by
    rw [fill_count,fill_count] at c03X c03Y
    omega
  have hPair1 : insideCount x 1+insideCount y d=insideCount y 1+insideCount x d := by
    rw [fill_count,fill_count] at c14X c14Y
    omega
  refine ⟨hType,?_⟩
  ext F
  change F.fill x∈L↔F.fill y∈L
  rw [spec,spec]
  have hProfile := contextual_profile F x y profiles
  have hPos (a : Letter) : 0<(F.fill x).toList.count a ↔ 0<(F.fill y).toList.count a := by
    rw [List.count_pos_iff,List.count_pos_iff,←List.mem_toFinset,hProfile.1,List.mem_toFinset]
  have h2 : (F.fill x).toList.count 2=1 ↔ (F.fill y).toList.count 2=1 := by
    simp only [fill_count,hSep]
  have h03 : (F.fill x).toList.count 0=(F.fill x).toList.count c ↔
      (F.fill y).toList.count 0=(F.fill y).toList.count c := by
    simp only [fill_count]
    omega
  have h14 : (F.fill x).toList.count 1=(F.fill x).toList.count d ↔
      (F.fill y).toList.count 1=(F.fill y).toList.count d := by
    simp only [fill_count]
    omega
  rw [hProfile.2,hPos 0,hPos 1,h2,h03,h14]

theorem crossing_substitution (k : ℕ) : SubAt contentTyping language k :=
  balance_substitution language 3 4 membership_counts k

/-- The same proof with the two counters closed in the opposite order. -/
theorem nested_balances (L : Set (Word Letter))
    (spec : ∀ w, w∈L ↔ Sorted w.toList ∧ 0<w.toList.count 0 ∧ 0<w.toList.count 1 ∧
      w.toList.count 2=1 ∧ w.toList.count 0=w.toList.count 4 ∧ w.toList.count 1=w.toList.count 3)
    (k : ℕ) : SubAt contentTyping L k :=
  balance_substitution L 4 3 spec k

end P13.Examples.Crossing
