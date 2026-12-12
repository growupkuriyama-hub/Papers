import P13.PeriodicPrefix
import P13.ScanBudget

/-! The global aligned scan. It charges each step to the decrease in
the sum of the capped remaining block counts. -/
namespace P13.Scan

variable {A B : Type*}

def readBlocks (block : B → Word A) (xs : List B) : Word A := (xs.map block).prod

@[simp] theorem read_nil (block : B → Word A) : readBlocks block []=1 := rfl

@[simp] theorem read_cons (block : B → Word A) (a : B) (xs : List B) :
    readBlocks block (a::xs)=block a * readBlocks block xs := rfl

theorem read_append (block : B → Word A) (xs ys : List B) :
    readBlocks block (xs++ys)=readBlocks block xs * readBlocks block ys := by
  simp [readBlocks,List.prod_append]

abbrev Piece (A : Type*) := Word A × ℕ

def product (ps : List (Piece A)) : Word A := (ps.map (fun p => p.1^p.2)).prod

variable [LinearOrder A] [DecidableEq B] [Fintype B]

/-- A fully choice-independent bound on the number of pieces. A piece
of exponent zero or empty base represents the empty word and can
subsequently be dropped. -/
theorem aligned_budget (block : B → Word A) (cut : B → LoopCut A)
    (cuts : Set (LoopCut A)) (c : ℕ)
    (hCut : ∀ a, cut a ∈ cuts) (hZ : ∀ a, block a=(cut a).z 1)
    (hLen : ∀ a, (block a).length=c) (xs : List B)
    (hirr : ∀ y, ¬ Decreasing cuts (readBlocks block xs) y) :
    ∃ ps : List (Piece A), ps.length≤3*budget xs ∧
      (∀ p ∈ ps, p.1.length≤c) ∧ product ps=readBlocks block xs := by
  generalize hn : budget xs=n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => exact ⟨[],by simp,by simp,rfl⟩
    | cons a xs =>
      obtain ⟨_,hs⟩ | ⟨X,Y,Z,hX,_,hs⟩ := scan_step a xs
      · have hm : budget xs<n := hs.trans_eq hn
        have htail := irreducible_factor (block a) (readBlocks block xs) 1
          (by simpa only [mul_one,←read_cons] using hirr)
        obtain ⟨ps,hp,hV,hR⟩ := ih (budget xs) hm xs htail rfl
        refine ⟨(block a,1)::ps,?_,?_,?_⟩
        · simp only [List.length_cons]; omega
        · intro p h
          rcases List.mem_cons.mp h with rfl | he
          · exact (hLen a).le
          · exact hV _ he
        · simp [product,← hR]
      · let ys := a::(Y++a::Z)
        have hm : budget ys<n := hs.trans_eq hn
        have hJoin : readBlocks block (a::xs) = (block a*readBlocks block X) * readBlocks block ys := by
          rw [hX]; simp only [ys,read_cons,read_append,mul_assoc]
        have htail := irreducible_factor (block a*readBlocks block X) (readBlocks block ys) 1
          (by rw [mul_one,←hJoin]; exact hirr)
        obtain ⟨ps,hp,hV,hR⟩ := ih (budget ys) hm ys htail rfl
        let D := cut a
        have hEq : block a=D.z 1 := hZ a
        have hShape : readBlocks block (a::xs) =
            1*(D.z 1*readBlocks block X*D.z 1*readBlocks block Y*D.z 1)*readBlocks block Z := by
          rw [hX]
          simp only [read_cons,read_append,hEq,one_mul,mul_assoc]
        have hPer := irreducible_triple_periodic D (hCut a) (readBlocks block X)
          (readBlocks block Y) 1 (readBlocks block Z) (by rwa [←hShape])
        obtain ⟨k,r,hr,hperiod⟩ :=
          periodic_prefix_decompose D.u.toList _ D.loop_nonempty hPer
        let v : Word A := FreeMonoid.ofList (D.u.toList.take r)
        have hv : v.length=r := List.length_take_of_le hr.le
        have hPerEq : D.anchor.val*D.post.val*readBlocks block X = D.u^k*v := by
          simpa only [v,FreeMonoid.ofList_toList] using hperiod
        have hFactor : block a*readBlocks block X = D.pre.val*D.u^(k+1)*v := by
          calc
            _ = D.pre.val*D.u*(D.anchor.val*D.post.val*readBlocks block X) := by
              rw [hEq]; simp only [LoopCut.z,pow_one,mul_assoc]
            _ = _ := by rw [hPerEq,pow_succ']; simp only [mul_assoc]
        have hL := hLen a
        rw [hEq] at hL
        simp only [LoopCut.z,pow_one,FreeMonoid.length_mul] at hL
        refine ⟨(D.pre.val,1)::(D.u,k+1)::(v,1)::ps,?_,?_,?_⟩
        · simp only [List.length_cons]; omega
        · intro p h
          simp only [List.mem_cons] at h
          rcases h with rfl | rfl | rfl | hs
          · change D.pre.val.length≤c
            omega
          · change D.u.length≤c
            omega
          · change v.length≤c
            change r<D.u.length at hr
            omega
          · exact hV _ hs
        · rw [hJoin,hFactor]
          simp only [product,List.map_cons,List.prod_cons,pow_one,mul_assoc] at hR ⊢
          rw [hR]

theorem aligned_bound (block : B → Word A) (cut : B → LoopCut A)
    (cuts : Set (LoopCut A)) (c : ℕ)
    (hCut : ∀ a, cut a ∈ cuts) (hZ : ∀ a, block a=(cut a).z 1)
    (hLen : ∀ a, (block a).length=c) (xs : List B)
    (hirr : ∀ y, ¬ Decreasing cuts (readBlocks block xs) y) :
    ∃ ps : List (Piece A), ps.length≤9*Fintype.card B ∧
      (∀ p ∈ ps, p.1.length≤c) ∧ product ps=readBlocks block xs := by
  obtain ⟨ps,hp,hV,hR⟩ := aligned_budget block cut cuts c hCut hZ hLen xs hirr
  have hb := budget_le xs
  exact ⟨ps,by omega,hV,hR⟩

end P13.Scan
