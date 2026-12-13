import P13.IndependentCompletionClassification

/-! The independent singleton-slot pattern associated with a context.
A completing word produces an actual tuple, with the requested types
in the correct slots, not just a word of the same complete type. -/
namespace P13.Completion
open P11.FixedTyping P13.TupleContext P13.Observation
open P13.Lower FreeMonoid

variable {A S : Type*} [Semigroup S] (s : PosWord A →ₙ* S)

private def literals (w : Word A) : List (Atom A S) := w.toList.map Atom.letter

private theorem literals_realizes (p : Word A) (pat : List (Atom A S)) (w : Word A) :
    Realizes s (literals p++pat) w ↔
      ∃ u, Realizes s pat u ∧ w=p*u := by
  rw [←ofList_toList p]
  generalize p.toList = v
  induction v generalizing w with
  | nil => simp [literals,eq_comm,exists_eq_left]
  | cons a v ih =>
    change Realizes s (.letter a::(literals (ofList v)++pat)) w ↔
      ∃ u, Realizes s pat u ∧ w=FreeMonoid.of a*ofList v*u
    constructor
    · intro hr
      cases hr with
      | letter _ rest =>
        obtain ⟨u,hu,rfl⟩ := ih _ |>.mp rest
        exact ⟨u,hu,by rw [mul_assoc]⟩
    · rintro ⟨u,hu,rfl⟩
      rw [mul_assoc]
      exact .letter a ((ih _).mpr ⟨u,hu,rfl⟩)

private def arms {d : ℕ} (types : Fin d→S) (tail : Fin d→Word A)
    (suffix : Word A) : List (Atom A S) :=
  (List.ofFn fun i => Atom.slot {types i}::literals (tail i)).flatten++literals suffix

private def armsWord {d : ℕ} (tail : Fin d→Word A) (suffix : Word A) (x : Tuple A d) :
    Word A := (List.ofFn fun i => (x i).val*tail i).prod*suffix

private theorem arms_realizes {d : ℕ} (types : Fin d→S) (tail : Fin d→Word A)
    (suffix : Word A) (w : Word A) :
    Realizes s (arms types tail suffix) w ↔
      ∃ x : Tuple A d, type s x=types ∧ w=armsWord tail suffix x := by
  induction d generalizing w with
  | zero =>
    change Realizes s (literals suffix) w ↔
      ∃ x : Tuple A 0, type s x=types ∧ w=1*suffix
    have h0 := literals_realizes s suffix [] w
    rw [List.append_nil] at h0
    rw [h0]
    constructor
    · rintro ⟨u,hU,rfl⟩
      cases hU
      exact ⟨Fin.elim0,funext fun i => i.elim0,by simp⟩
    · rintro ⟨x,_,rfl⟩
      exact ⟨1,.nil,by simp⟩
  | succ d ih =>
    have hA : arms types tail suffix =
        .slot {types 0}::(literals (tail 0)++arms (fun i => types i.succ) (fun i => tail i.succ) suffix) := by
      simp only [arms,List.ofFn_succ,List.flatten_cons,List.cons_append,List.append_assoc]
    rw [hA]
    constructor
    · intro h
      cases h with
      | slot _ v hv rest =>
        obtain ⟨u,hu,rfl⟩ := (literals_realizes s _ _ _).mp rest
        obtain ⟨x,hx,rfl⟩ := (ih _ _ _).mp hu
        refine ⟨Fin.cases v x,?_,?_⟩
        · funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact Set.mem_singleton_iff.mp hv
          · exact congrFun hx j
        · simp only [armsWord,List.ofFn_succ,List.prod_cons,Fin.cases_zero,Fin.cases_succ,mul_assoc]
    · rintro ⟨x,hx,rfl⟩
      have hv : s (x 0)∈({types 0} : Set S) := Set.mem_singleton_iff.mpr (congrFun hx 0)
      have hT : type s (fun i : Fin d => x i.succ)=fun i => types i.succ :=
        funext (fun i => congrFun hx i.succ)
      have hTail := (ih (fun i => types i.succ) (fun i => tail i.succ) _).mpr ⟨_,hT,rfl⟩
      have hR := (literals_realizes s (tail 0) _ (tail 0*armsWord (fun i => tail i.succ) suffix (fun i => x i.succ))).mpr ⟨_,hTail,rfl⟩
      simpa only [armsWord,List.ofFn_succ,List.prod_cons,mul_assoc] using
        Realizes.slot {types 0} (x 0) hv hR

def internalPattern {d : ℕ} (E : TupleContext A d) (types : Fin d→S) : List (Atom A S) :=
  literals E.left ++ arms types E.afterHole E.right

theorem internalPattern_realizes {d : ℕ} (E : TupleContext A d) (types : Fin d→S)
    (w : Word A) :
    Realizes s (internalPattern E types) w ↔
      ∃ x : Tuple A d, type s x=types ∧ w=E.fill x := by
  rw [internalPattern,literals_realizes s]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (arms_realizes s types E.afterHole E.right u).mp hu
    exact ⟨x,hx,by simp only [armsWord,fill,afterHole,mul_assoc]⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨armsWord E.afterHole E.right x,(arms_realizes s _ _ _ _).mpr ⟨x,hx,rfl⟩,?_⟩
    simp only [armsWord,fill,afterHole,mul_assoc]

omit [Semigroup S] in
private theorem arm_length {d : ℕ} (types : Fin d→S) (tail : Fin d→Word A) (suffix : Word A) :
    (arms types tail suffix).length = d+(List.ofFn fun i => (tail i).length).sum+suffix.length := by
  induction d with
  | zero => simp [arms,literals,FreeMonoid.length]
  | succ d ih =>
    unfold arms
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc]
    change (Atom.slot {types 0}::(literals (tail 0)++
      arms (fun i => types i.succ) (fun i => tail i.succ) suffix)).length=_
    simp only [List.length_cons,List.length_append,literals,List.length_map,List.ofFn_succ,
      List.sum_cons]
    rw [ih]
    simp only [FreeMonoid.length]
    omega

omit [Semigroup S] in
theorem internalPattern_length {d : ℕ} (E : TupleContext A d) (types : Fin d→S) :
    (internalPattern E types).length=E.exteriorLength+d := by
  simp only [internalPattern,List.length_append,literals,List.length_map,arm_length,exteriorLength]
  simp only [FreeMonoid.length]
  omega

/-- With an actual accepting exterior already in hand, extracting the
tuple from a shortest completion requires neither an in-grammar
representative nor an assumption that the nonterminal derives it. -/
theorem internal_representative_of_exterior [Fintype A] [DecidableEq A]
    [Fintype S] [DecidableEq S] {f h : ℕ} (hf : 0<f) (hfh : f≤h)
    (onto : Function.Surjective s) (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) :
    ∃ c D : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ)
      (_ : Admitted s G τ f h) {d : ℕ} (_ : 0<d) (_ : d≤f)
      (E : TupleContext A d) (_ : E.exteriorLength≤τ)
      (types : Fin d→S) (_ : ∃ x : Tuple A d, type s x=types ∧ E.accepts G.lang x),
      ∃ y : Tuple A d, type s y=types ∧ E.accepts G.lang y ∧
        totalLength y≤c*(G.g+τ+1)^D ∧
        ∀ x : Tuple A d, type s x=types → E.accepts G.lang x → typedEquiv s G.lang x y := by
  obtain ⟨c,D,hBound⟩ := completion_poly_of_boundary s s Set.univ onto hf hfh hOK
  refine ⟨c*(f+2)^D,D,?_⟩
  intro N _ G τ hAdm d hd hdf E hE types hFeas
  obtain ⟨x,hType,hX⟩ := hFeas
  let p := internalPattern E types
  obtain ⟨w,hw,hReal,hLen⟩ := hBound G τ p hAdm (fun B _ => Set.mem_univ B)
    ⟨E.fill x,hX,(internalPattern_realizes s E types _).mpr ⟨x,hType,rfl⟩⟩
  obtain ⟨y,hY,hW⟩ := (internalPattern_realizes s E types w).mp hReal
  have hAccept : E.accepts G.lang y := by
    change E.fill y∈G.lang
    exact hW ▸ hw
  have hBudget : G.g+τ+p.length+1≤(f+2)*(G.g+τ+1) := by
    dsimp only [p]
    rw [internalPattern_length,Nat.add_mul]
    have hF : f≤f*(G.g+τ+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left f (show 1≤G.g+τ+1 by omega)
    omega
  have hWeight : totalLength y≤w.length := by
    rw [hW,length_fill]
    exact Nat.le_add_left ..
  refine ⟨y,hY,hAccept,hWeight.trans (hLen.trans ?_),?_⟩
  · exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hBudget D)).trans_eq
      (by rw [mul_pow,Nat.mul_assoc])
  · intro v hv hvE
    exact hAdm.2.2.2.2.2 d hd (hdf.trans hfh) (hv.trans hY.symm) ⟨E,hvE,hAccept⟩

end P13.Completion
