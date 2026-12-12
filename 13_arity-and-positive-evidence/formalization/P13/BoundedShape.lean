import P13.AlignedScan

/-! The existential bounded-shape part of the uniform reduction.
No polynomial implementation or automaton is asserted here. -/
namespace P13

open P11.FixedTyping
open Scan

variable {A S T : Type*} [Semigroup S] [Semigroup T]

def fullBlock {c : ℕ} (b : Fin c → A) : Word A := FreeMonoid.ofList (List.ofFn b)

private theorem read_of_take {c : ℕ} (w : List A) (h : c≤w.length) :
    ∃ b : Fin c → A, (fullBlock b).toList=w.take c := by
  let b (i : Fin c) := w[i.val]'(i.isLt.trans_le h)
  refine ⟨b,?_⟩
  change List.ofFn b=w.take c
  apply List.ext_getElem (by rw [List.length_ofFn,List.length_take_of_le h])
  intro i hi _
  simp only [List.getElem_ofFn,List.getElem_take,b]

private theorem aligned_partition (c : ℕ) (hc : 0<c) (w : List A) :
    ∃ (bs : List (Fin c → A)) (tail : List A), tail.length<c ∧
      FreeMonoid.ofList w=readBlocks fullBlock bs * FreeMonoid.ofList tail := by
  generalize hl : w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h : w.length<c
    · exact ⟨[],w,h,by rw [read_nil,one_mul]⟩
    · have hB : c≤w.length := Nat.le_of_not_gt h
      obtain ⟨b,hb⟩ := read_of_take w hB
      let suffix := w.drop c
      have hlen : suffix.length=w.length-c := List.length_drop
      obtain ⟨bs,tail,hT,hsp⟩ := ih suffix.length (by rw [hlen,hl]; omega) suffix rfl
      refine ⟨b::bs,tail,hT,?_⟩
      rw [read_cons,mul_assoc,←hsp]
      apply FreeMonoid.toList.injective
      simpa only [FreeMonoid.toList_ofList,FreeMonoid.toList_mul,hb,suffix] using
        (List.take_append_drop c w).symm

/-- Membership in a fixed product of at most b stars of words of
length at most c, with the bases chosen from a fixed finite set. -/
def BoundedShape (c b : ℕ) (w : Word A) : Prop :=
  ∃ ps : List (Piece A), ps.length≤b ∧ (∀ p ∈ ps, p.1.length≤c) ∧ product ps=w

def blockLength (A S : Type*) [Fintype A] [Fintype S] : ℕ :=
  3+Fintype.card A*Fintype.card S^2

/-- Any set of elementary cuts covering all full blocks forces
the same bound for each of its irreducible words. -/
theorem irreducible_bounded_shape [Fintype A] [LinearOrder A] (c : ℕ) (hC : 0<c)
    (cut : (Fin c → A) → LoopCut A) (cuts : Set (LoopCut A))
    (hCut : ∀ b, cut b ∈ cuts) (hZ : ∀ b, fullBlock b=(cut b).z 1)
    (y : Word A) (hirr : ∀ z, ¬Decreasing cuts y z) :
    BoundedShape c (9*Fintype.card A^c+1) y := by
  classical
  let B := Fin c → A
  have hLen (b : B) : (fullBlock b).length=c := List.length_ofFn
  obtain ⟨bs,tail,ht,hsp⟩ := aligned_partition c hC y.toList
  rw [FreeMonoid.ofList_toList] at hsp
  have hI : ∀ z, ¬Decreasing cuts (readBlocks fullBlock bs) z :=
    irreducible_factor 1 (readBlocks fullBlock bs) (FreeMonoid.ofList tail)
      (by rwa [one_mul,←hsp])
  obtain ⟨ps,hl,hps,hP⟩ := aligned_bound fullBlock cut cuts c hCut hZ hLen bs hI
  have hcard : Fintype.card B=Fintype.card A^c := by simp [B,Fintype.card_fun]
  have hsmall : ps.length≤9*Fintype.card A^c := calc
    _ ≤ 9*Fintype.card B := hl
    _ = _ := congrArg (fun n => 9*n) hcard
  refine ⟨ps++[(FreeMonoid.ofList tail,1)],?_,?_,?_⟩
  · simpa only [List.length_append,List.length_singleton] using Nat.add_le_add_right hsmall 1
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hps _ hp
    · rcases List.mem_singleton.mp hp with rfl
      exact ht.le
  · rw [hsp]
    simp only [product,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,pow_one,mul_one] at hP ⊢
    rw [hP]

private theorem bound_for_cut [Fintype A] [LinearOrder A] (c : ℕ) (hC : 0<c)
    (cut : (Fin c → A) → LoopCut A) (hZ : ∀ b, fullBlock b=(cut b).z 1)
    (x : Word A) : ∃ y, Reduction (Set.range cut) x y ∧
      BoundedShape c (9*Fintype.card A^c+1) y := by
  obtain ⟨y,hxy,hirr⟩ := exists_irreducible (Set.range cut) x
  exact ⟨y,hxy,irreducible_bounded_shape c hC cut (Set.range cut)
    (fun b => ⟨b,rfl⟩) hZ y hirr⟩

/-- Fix a cut for each full block. Every irreducible for those cuts has
the exact manuscript bound 9*|A|^c+1 on the number of power pieces. -/
theorem bounded_normal_forms [Fintype A] [LinearOrder A] [Fintype S]
    (s : PosWord A →ₙ* S) :
    let c := blockLength A S
    ∃ cuts : Set (LoopCut A), (∀ D ∈ cuts, D.Agrees s) ∧
      ∀ x, ∃ y, Reduction cuts x y ∧ BoundedShape c (9*Fintype.card A^c+1) y := by
  classical
  let c := blockLength A S
  have hC : 0<c := by dsimp [c,blockLength]; omega
  have ex (b : Fin c → A) :
      ∃ D : LoopCut A, D.anchor.val.length=1 ∧ D.z 1=fullBlock b ∧ D.Agrees s :=
    exists_loop_cut s (List.ofFn b) (by simp only [List.length_ofFn]; rfl)
  let cut (b : Fin c → A) := Classical.choose (ex b)
  have hZ (b : Fin c → A) : fullBlock b=(cut b).z 1 := (Classical.choose_spec (ex b)).2.1.symm
  refine ⟨Set.range cut,?_,bound_for_cut c hC cut hZ⟩
  rintro D ⟨b,rfl⟩
  exact (Classical.choose_spec (ex b)).2.2

/-- Independent typings and all two-hole distributions survive
the move to the existential bounded shape of the joint alphabet. -/
theorem independent_bounded_shapes [Fintype A] [LinearOrder A] [Fintype S] [Fintype T]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (x : Word A) :
    let c := blockLength A (S×T)
    ∃ y, BoundedShape c (9*Fintype.card A^c+1) y ∧
      x.length=y.length ∧ (∀ a, x.toList.count a=y.toList.count a) ∧
      extendTyping s x=extendTyping s y ∧ extendTyping t x=extendTyping t y ∧
      ∀ L, SubTwo L s → WordDist L x y := by
  obtain ⟨cuts,ha,h⟩ := bounded_normal_forms (joint s t)
  obtain ⟨y,hy,hB⟩ := h x
  have hs (D : LoopCut A) (hD : D ∈ cuts) : D.Agrees s :=
    ((D.joint_agrees_iff s t).mp (ha D hD)).1
  have ht (D : LoopCut A) (hD : D ∈ cuts) : D.Agrees t :=
    ((D.joint_agrees_iff s t).mp (ha D hD)).2
  exact ⟨y,hB,hy.length,hy.counts,hy.typing s hs,hy.typing t ht,fun _ hL => hy.distribution s hs hL⟩

end P13
