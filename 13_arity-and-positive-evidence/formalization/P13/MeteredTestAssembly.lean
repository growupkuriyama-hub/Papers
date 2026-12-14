import P13.MeteredCommonContext
import P13.IntervalMergeShapeCosts

/-! Assemble one complete common-context predicate; its positive case
is exactly the finite specification used by the native compiler. -/
namespace P13.MCFG.TupleLearning.Candidates.Metered

open P11.FixedTyping P11.WordWork P13.TupleContext
open P13.MCFG.QueryChart
open scoped BigOperators

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]
variable {f r : ℕ} {src : Fin r→Fin f} {dst : Fin f}

local instance meteredTestWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def displayEval (p : Operation A r src dst) (ys : (j : Fin r)→Objects A f (src j)) :
    Work (Objects A f dst) :=
  let d := dst.val+1
  let spells i := spellWork ys (p.val.body i)
  let saved := List.ofFn spells
  ⟨fun i =>
      let h : i.val<saved.length := by simp [saved]
      let u := saved[i.val]'h
      ⟨FreeMonoid.ofList u.value,by
        have he : FreeMonoid.ofList u.value=(p.val.eval ys i).val := by
          simp [u,saved,spells,spellWork_exact,Rule.eval]
        exact he ▸ (p.val.eval ys i).property⟩,
    1+d+(saved.map Work.steps).sum⟩

omit [DecidableEq A] in
theorem displayEval_exact (p : Operation A r src dst) (ys : (j : Fin r)→Objects A f (src j)) :
    (displayEval p ys).value=p.val.eval ys := by
  funext i
  apply Subtype.ext
  simp only [displayEval,List.getElem_ofFn,spellWork_exact,FreeMonoid.ofList_toList,Rule.eval]

omit [DecidableEq A] in
theorem display_spelling_charge (p : Operation A r src dst)
    (ys : (j : Fin r)→Objects A f (src j)) (M L : ℕ)
    (hL : (List.ofFn p.val.body).flatten.length≤L) (hM : ∀ j i,(ys j i).val.length≤M) :
    (displayEval p ys).steps≤1+2*(dst.val+1)+L*(M+3) ∧
      ∀ i,((displayEval p ys).value i).val.length≤L*(M+1) := by
  have hS (x : Symbol A (fun j => (src j).val+1)) :
      (Symbol.render ys x).length≤M+1 := by
    cases x with
    | inl a => exact Nat.le_add_left ..
    | inr z => exact (hM z.1 z.2).trans (Nat.le_succ _)
  have h (row : List (Symbol A (fun j => (src j).val+1))) :
      (spellWork ys row).steps≤1+row.length*(M+3) ∧
        (spell ys row).length≤row.length*(M+1) := by
    induction row with
    | nil => simp [spellWork,spell]
    | cons x xs ih =>
      have hu := hS x
      simp only [spellWork,List.length_cons,Nat.add_mul,Nat.one_mul,spell_cons,FreeMonoid.length_mul]
      exact ⟨by
        change (Symbol.render ys x).length+(spellWork ys xs).steps+2≤_
        have := ih.1
        omega,by have := ih.2; omega⟩
  have hSum : (∑ i,(spellWork ys (p.val.body i)).steps)≤
      (dst.val+1)+(List.ofFn p.val.body).flatten.length*(M+3) := by
    calc
      _ ≤ ∑ i : Fin (dst.val+1),(1+(p.val.body i).length*(M+3)) :=
        Finset.sum_le_sum (fun i _ => (h (p.val.body i)).1)
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,
          List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  refine ⟨?_,?_⟩
  · unfold displayEval
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    have hC := Nat.mul_le_mul_right (M+3) hL
    omega
  · intro i
    rw [displayEval_exact]
    have hB : (p.val.body i).length≤(List.ofFn p.val.body).flatten.length := by
      obtain ⟨u,v,he⟩ := List.append_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ :
        p.val.body i∈List.ofFn p.val.body)
      rw [he,List.flatten_append,List.flatten_cons,List.length_append,List.length_append]
      omega
    exact (h _).2.trans (Nat.mul_le_mul_right _ (hB.trans hL))

variable (s : PosWord A →ₙ* S)

def commonTest (red : Word A→Work (Word A)) (K : List (Word A))
    (p : Operation A r src dst) (E : ContextCode (A:=A) (dst.val+1))
    (x : Objects A f dst) (ys : (j : Fin r)→Objects A f (src j)) : Work Bool :=
  (displayEval p ys).thenDo (fun y =>
    let xt := (filled (interpret E) x).thenDo (observed red K)
    let yt := (filled (interpret E) y).thenDo (observed red K)
    both (sameType s x y) (both xt yt))

theorem commonTest_exact (red : Word A→Work (Word A)) (K : List (Word A))
    (p : Operation A r src dst) (E : ContextCode (A:=A) (dst.val+1))
    (x : Objects A f dst) (ys : (j : Fin r)→Objects A f (src j)) :
    (commonTest s red K p E x ys).value=true ↔
      checks s (fun w => (red w).value) K.toFinset p E x ys=true := by
  simp [commonTest,checks,Work.thenDo,displayEval_exact,both,sameType_exact,observed_exact,filled]

def displayBudget (d L M : ℕ) := 2*M+d*(L*(M+1)+M)

def commonBudget (d L M K N : ℕ) :=
  13+10*d+L*(M+3)+d*(6+2*M+2*(L*(M+1)))+6*displayBudget d L M+
    2*(N+K*(K+2))

theorem commonTest_steps (red : Word A→Work (Word A)) (K : List (Word A))
    (p : Operation A r src dst) (E : ContextCode (A:=A) (dst.val+1))
    (x : Objects A f dst) (ys : (j : Fin r)→Objects A f (src j)) (L M N : ℕ)
    (hL : (List.ofFn p.val.body).flatten.length≤L)
    (hM : ∀ j i,(ys j i).val.length≤M) (hX : ∀ i,(x i).val.length≤M)
    (hE : E.1.length≤M ∧ (∀ i,(E.2.1 i).val.length≤M) ∧ E.2.2.length≤M)
    (hRed : ∀ w,w.length≤displayBudget (dst.val+1) L M → (red w).steps≤N)
    (hML : M≤L*(M+1)) :
    (commonTest s red K p E x ys).steps≤commonBudget (dst.val+1) L M (mass K) N := by
  let y := (displayEval p ys).value
  let d := dst.val+1
  let B := L*(M+1)
  let T := displayBudget d L M
  obtain ⟨hSp,hY⟩ := display_spelling_charge p ys M L hL hM
  have hp (z : Objects A f dst) (hz : ∀ i,(z i).val.length≤B) :
      ((filled (interpret E) z).thenDo (observed red K)).steps≤
        4+3*T+4*d+N+mass K*(mass K+2) := by
    have hLen := filled_length_bound (interpret E) z M B hE.1 hE.2.2 hE.2.1 hz
    have hFill := filled_steps (interpret E) z M B hE.1 hE.2.2 hE.2.1 hz
    have hObs := observed_steps red K (filled (interpret E) z).value
    have hN := hRed _ hLen
    change _≤1+3*T+4*d at hFill
    change (filled (interpret E) z).steps+(observed red K (filled (interpret E) z).value).steps+1≤_
    omega
  have hA := hp x (fun i => (hX i).trans hML)
  have hB := hp y hY
  have hType := sameType_steps s x y M B hX hY
  unfold commonTest Work.thenDo both commonBudget
  dsimp only
  change (displayEval p ys).steps+((sameType s x y).steps+
    (((filled (interpret E) x).thenDo (observed red K)).steps+
     ((filled (interpret E) y).thenDo (observed red K)).steps+1)+1)+1≤_
  change _≤1+2*d+L*(M+3) at hSp
  change _≤1+d*(6+2*M+2*B) at hType
  change _≤13+10*d+L*(M+3)+d*(6+2*M+2*B)+6*T+2*(N+mass K*(mass K+2))
  omega

end P13.MCFG.TupleLearning.Candidates.Metered
