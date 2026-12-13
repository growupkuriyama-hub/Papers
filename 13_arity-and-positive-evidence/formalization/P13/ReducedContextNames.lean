import P13.CollectRuntime
import P13.CompletionWeight

/-! Reduce each fixed word of a context and each component of a name
separately. The proof is contextual and does not claim that the
normalization commutes with concatenation. -/
namespace P13.MCFG.ReducedNames
open P11.FixedTyping P13.Completion P13.TupleContext P13.Collect

variable {A S : Type*} [Semigroup S] [Fintype A] [DecidableEq A]
variable [Fintype S] [DecidableEq S] (s : PosWord A →ₙ* S)

def positive (w : PosWord A) : PosWord A :=
  ⟨normalize s w.val,by
    intro h
    have hLen := (normalize_sound s w.val).length_eq
    rw [h,FreeMonoid.length_one] at hLen
    exact w.property (FreeMonoid.length_eq_zero.mp hLen)⟩

def tuple {d : ℕ} (x : Tuple A d) : Tuple A d := fun i => positive s (x i)
def context {d : ℕ} (E : TupleContext A d) : TupleContext A d :=
  ⟨normalize s E.left,fun i => positive s (E.gaps i),normalize s E.right⟩

theorem word_one : normalize s (1 : Word A)=1 := by
  apply FreeMonoid.length_eq_zero.mp
  exact (normalize_sound s (1 : Word A)).length_eq.symm

theorem tuple_type {d : ℕ} (x : Tuple A d) : type s (tuple s x)=type s x := by
  funext i
  apply WithOne.coe_inj.mp
  change (s (positive s (x i)) : WithOne S)=(s (x i) : WithOne S)
  rw [←extendTyping_pos,←extendTyping_pos]
  exact (normalize_sound s (x i).val).type_eq.symm

theorem tuple_length {d : ℕ} (x : Tuple A d) : totalLength (tuple s x)=totalLength x := by
  unfold totalLength
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  exact (normalize_sound s (x i).val).length_eq.symm

theorem afterHole_context {d : ℕ} (E : TupleContext A d) (i : Fin d) :
    (context s E).afterHole i=normalize s (E.afterHole i) := by
  by_cases h : i.val<d-1
  · simp only [afterHole,dif_pos h,context,positive]
  · simp only [afterHole,dif_neg h,word_one]

theorem context_length {d : ℕ} (E : TupleContext A d) :
    (context s E).exteriorLength=E.exteriorLength := by
  change (normalize s E.left).length + (List.ofFn fun i => ((context s E).afterHole i).length).sum +
      (normalize s E.right).length = E.exteriorLength
  unfold exteriorLength
  rw [(normalize_sound s E.left).length_eq.symm, (normalize_sound s E.right).length_eq.symm]
  congr 2
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  rw [afterHole_context]
  exact (normalize_sound s (E.afterHole i)).length_eq.symm

omit [Fintype A] [DecidableEq A] in
private theorem dist_mul {L : Set (Word A)} {p q p' q' : Word A}
    (hp : WordDist L p p') (hq : WordDist L q q') :
    WordDist L (p*q) (p'*q') := (hp.append_right q).trans (hq.append_left p')

omit [Fintype A] [DecidableEq A] in
private theorem dist_prod {L : Set (Word A)} {d : ℕ} (f g : Fin d→Word A)
    (hp : ∀ i, WordDist L (f i) (g i)) :
    WordDist L (List.ofFn f).prod (List.ofFn g).prod := by
  induction d with
  | zero => exact WordDist.refl _
  | succ d ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact dist_mul (hp 0) (ih _ _ (fun i => hp i.succ))

theorem change_context {L : Set (Word A)} (h : SubTwo L s) {d : ℕ}
    (E : TupleContext A d) (x : Tuple A d) :
    WordDist L (E.fill x) ((context s E).fill x) := by
  change WordDist L (E.left * (List.ofFn fun i => (x i).val * E.afterHole i).prod * E.right)
    (normalize s E.left * (List.ofFn fun i => (x i).val * (context s E).afterHole i).prod *
      normalize s E.right)
  apply dist_mul _ ((normalize_sound s E.right).dist L h)
  apply dist_mul ((normalize_sound s E.left).dist L h)
  apply dist_prod
  intro i
  rw [afterHole_context]
  exact ((normalize_sound s (E.afterHole i)).dist L h).append_left (x i).val

theorem change_tuple {L : Set (Word A)} (h : SubTwo L s) {d : ℕ}
    (E : TupleContext A d) (x : Tuple A d) :
    WordDist L (E.fill x) (E.fill (tuple s x)) := by
  change WordDist L (E.left * (List.ofFn fun i => (x i).val * E.afterHole i).prod * E.right)
    (E.left * (List.ofFn fun i => (normalize s (x i).val) * E.afterHole i).prod * E.right)
  apply dist_mul _ (WordDist.refl _)
  apply dist_mul (WordDist.refl _)
  apply dist_prod
  intro i
  exact ((normalize_sound s (x i).val).dist L h).append_right (E.afterHole i)

theorem display_iff {L : Set (Word A)} (h : SubTwo L s) {d : ℕ}
    (E : TupleContext A d) (x : Tuple A d) :
    E.accepts L x ↔ (context s E).accepts L (tuple s x) := by
  have hh := (change_context s h E x).trans (change_tuple s h (context s E) x)
  simpa only [TupleContext.accepts,one_mul,mul_one] using hh 1 1

end P13.MCFG.ReducedNames
