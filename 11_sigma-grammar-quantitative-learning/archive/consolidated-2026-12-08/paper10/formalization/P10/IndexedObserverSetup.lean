import P10.IndexedBooleanMemory
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace P10

/-- Address encodings supplied with the indexed observer. Tuple layouts
can be supplied by the usual mixed radix counters. -/
structure ObserverLayout (S : Signature.{0}) (A : Type)
    [Fintype S.Symbol] [Fintype A] where
  symbols : S.Symbol ≃ Fin (Fintype.card S.Symbol)
  carrier : A ≃ Fin (Fintype.card A)
  tuples : ∀ k, (Fin k → A) ≃ Fin ((Fintype.card A)^k)

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def groundWrites (a : Algebra S A) (L : ObserverLayout S A)
    (m : BoolMemory (Fintype.card A)) : List (Option A) :=
  (List.ofFn L.symbols.symm).flatMap fun f =>
    (List.ofFn (L.tuples (S.arity f)).symm).map fun v =>
      if ∀ i, memRead L.carrier m (v i) = true then some (a.op f v) else none

omit [DecidableEq A] in
theorem mem_groundWrites (a : Algebra S A) (L : ObserverLayout S A)
    (m : BoolMemory (Fintype.card A)) (x : A) :
    some x ∈ groundWrites a L m ↔
      ∃ (f : S.Symbol) (v : Fin (S.arity f) → A),
        (∀ i, memRead L.carrier m (v i) = true) ∧ a.op f v = x := by
  unfold groundWrites
  constructor
  · intro h
    obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hf
    by_cases hreal : ∀ i, memRead L.carrier m (v i) = true
    · exact ⟨f,v,hreal,by simpa [hreal] using hv⟩
    · simp [hreal] at hv
  · rintro ⟨f,v,hv,rfl⟩
    exact List.mem_flatMap.mpr ⟨f,List.mem_ofFn.mpr ⟨L.symbols f,L.symbols.symm_apply_apply f⟩,
      List.mem_map.mpr ⟨v,List.mem_ofFn.mpr ⟨L.tuples _ v,(L.tuples _).symm_apply_apply v⟩,by simp [hv]⟩⟩

def groundRAM (a : Algebra S A) (L : ObserverLayout S A) : Nat → BoolMemory (Fintype.card A)
  | 0 => memFill L.carrier (fun _ => false)
  | n+1 =>
    let old := groundRAM a L n
    memScatter L.carrier old (groundWrites a L old)

theorem read_groundRAM (a : Algebra S A) (L : ObserverLayout S A) (n : Nat) (x : A) :
    memRead L.carrier (groundRAM a L n) x = true ↔
      x ∈ inflationStage (fun s => s ∪ operationValues a s) ∅ n := by
  induction n generalizing x with
  | zero => simp [groundRAM,inflationStage]
  | succ n ih =>
    simp only [groundRAM,memRead_scatter,mem_groundWrites,ih,inflationStage,Finset.mem_union,mem_operationValues]

theorem read_groundRAM_fin (a : Algebra S A) (L : ObserverLayout S A) (x : A) :
    memRead L.carrier (groundRAM a L (Fintype.card A)) x = true ↔
      ∃ t : Term S, t.eval a = x :=
  (read_groundRAM a L _ x).trans (mem_finiteGround a x)


omit [DecidableEq A] in
theorem groundWrites_length (a : Algebra S A) (L : ObserverLayout S A)
    (m : BoolMemory (Fintype.card A)) (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    (groundWrites a L m).length ≤ Fintype.card S.Symbol * (max 2 (Fintype.card A))^r := by
  unfold groundWrites
  simp only [List.length_flatMap,List.map_ofFn,Function.comp_def,List.length_map,List.length_ofFn,
    List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin (Fintype.card S.Symbol), (max 2 (Fintype.card A))^r := by
      apply Finset.sum_le_sum
      intro f _
      exact (Nat.pow_le_pow_left (le_max_right 2 (Fintype.card A)) _).trans
        (Nat.pow_le_pow_right ((by decide : 1 ≤ 2).trans (le_max_left _ _)) (hr _))
    _ = _ := by simp

def indexedMoves (a : Algebra S A) (L : ObserverLayout S A) : List (A → A) :=
  let ground := groundRAM a L (Fintype.card A)
  (List.ofFn L.symbols.symm).flatMap fun f =>
    (List.ofFn (fun j : Fin (S.arity f) => j)).flatMap fun j =>
      (List.ofFn (L.tuples (S.arity f)).symm).filterMap fun v =>
        if ∀ i, i ≠ j → memRead L.carrier ground (v i) = true then
          some (basicContextMap a f j fun i => v i.val)
        else none

theorem mem_indexedMoves [Nonempty A] (a : Algebra S A) (L : ObserverLayout S A)
    (m : A → A) : m ∈ indexedMoves a L ↔ m ∈ basicContextCatalogue a := by
  classical
  unfold indexedMoves
  rw [mem_basicContextCatalogue]
  constructor
  · intro h
    simp only [List.mem_flatMap,List.mem_filterMap] at h
    obtain ⟨f,_,j,_,v,_,he⟩ := h
    by_cases hv : ∀ i, i ≠ j → memRead L.carrier (groundRAM a L (Fintype.card A)) (v i) = true
    · simp only [if_pos hv,Option.some.injEq] at he
      refine ⟨f,j,fun i => v i.val,?_,he⟩
      intro i
      exact (mem_finiteGround _ _).mpr ((read_groundRAM_fin _ _ _).mp (hv i.val i.property))
    · simp [hv] at he
  · rintro ⟨f,j,v,hv,rfl⟩
    let v' : Fin (S.arity f) → A := fun i =>
      if h : i ≠ j then v ⟨i,h⟩ else Classical.choice ‹Nonempty A›
    have eqv : (fun i : {i : Fin (S.arity f) // i ≠ j} => v' i.val) = v := by
      funext i
      simp [v',i.property]
    refine List.mem_flatMap.mpr ⟨f,List.mem_ofFn.mpr ⟨L.symbols f,L.symbols.symm_apply_apply f⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    refine List.mem_filterMap.mpr ⟨v',List.mem_ofFn.mpr
      ⟨L.tuples _ v',(L.tuples _).symm_apply_apply v'⟩,?_⟩
    have hh (i) (hi : i ≠ j) :
        memRead L.carrier (groundRAM a L (Fintype.card A)) (v' i) = true := by
      rw [show v' i = v ⟨i,hi⟩ by simp [v',hi]]
      exact (read_groundRAM_fin _ _ _).mpr ((mem_finiteGround _ _).mp (hv ⟨i,hi⟩))
    simp only [if_pos hh,eqv]

theorem indexed_contextOrbit [Nonempty A] (a : Algebra S A) (L : ObserverLayout S A)
    (k : Nat) (z x : Fin k → A) :
    let addr := L.tuples k
    let moves := (indexedMoves a L).map (fun f (y : Fin k → A) => f ∘ y)
    memRead addr (scatterOrbitRounds addr moves
      (memFill addr (fun y => decide (y=z))) ((Fintype.card A)^k)) x = true ↔
      ∃ c : Context S, ∀ i, c.value a (z i) = x i := by
  dsimp only
  let moves := (indexedMoves a L).map (fun f (y : Fin k → A) => f ∘ y)
  rw [read_scatterOrbitRounds]
  have hstep (s : Finset (Fin k → A)) : reachStep moves s = contextOrbitStep a s := by
    ext y
    rw [mem_reachStep,mem_contextOrbitStep]
    simp [moves,mem_indexedMoves]
  have hstage (n : Nat) :
      reachStage moves z n = inflationStage (contextOrbitStep a) {z} n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [reachStage,inflationStage,hstep,ih]
  rw [hstage]
  have hc : Fintype.card (Fin k → A) = (Fintype.card A)^k := by rw [Fintype.card_fun,Fintype.card_fin]
  rw [←hc]
  exact mem_finiteContextOrbit a z x


def radixAddress (q : Nat) : ∀ k, (Fin k → Fin q) ≃ Fin (q^k)
  | 0 => ⟨fun _ => ⟨0,by simp⟩,fun _ i => Fin.elim0 i,
      (by intro f; funext i; exact Fin.elim0 i),
      (by
        intro i
        apply Fin.ext
        change 0 = i.val
        have hi := i.isLt
        change i.val < 1 at hi
        omega)⟩
  | k+1 => (Fin.consEquiv (fun _ : Fin (k+1) => Fin q)).symm.trans
      ((Equiv.prodCongr (.refl _) (radixAddress q k)).trans
      (finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))))

def ObserverLayout.ofAddress (sym : S.Symbol ≃ Fin (Fintype.card S.Symbol))
    (val : A ≃ Fin (Fintype.card A)) : ObserverLayout S A :=
  ⟨sym,val,fun k => (Equiv.arrowCongr (.refl _) val).trans (radixAddress _ k)⟩

def contextRAM (a : Algebra S A) (L : ObserverLayout S A) {k : Nat}
    (z x : Fin k → A) : Bool :=
  let addr := L.tuples k
  let moves := (indexedMoves a L).map (fun f (y : Fin k → A) => f ∘ y)
  memRead addr (scatterOrbitRounds addr moves
    (memFill addr (fun y => decide (y=z))) ((Fintype.card A)^k)) x

theorem contextRAM_exact [Nonempty A] (a : Algebra S A) (L : ObserverLayout S A)
    {k : Nat} (z x : Fin k → A) :
    contextRAM a L z x = true ↔ x ∈ finiteContextOrbit a z :=
  (indexed_contextOrbit a L k z x).trans (mem_finiteContextOrbit a z x).symm

def ramCandidate (a : Algebra S A) (M : ObserverLayout S A) (x : TwoValueCandidate S A) : Prop :=
  let G := groundRAM a M (Fintype.card A)
  match x with
  | ((p,q),⟨f,((j,k),(v,(l,r)))⟩) =>
      p ≠ q ∧ memRead M.carrier G p = true ∧ memRead M.carrier G q = true ∧ j ≠ k ∧
      (∀ t, t ≠ j → t ≠ k → memRead M.carrier G (v t) = true) ∧
      contextRAM a M (pairValues p q) l = true ∧
      contextRAM a M (pairValues p q) r = true ∧
      contextRAM a M (twoValueRootTable a f j k v l r) (fourAnswers p q) = true

def ramCandidateDecidable (a : Algebra S A) (M : ObserverLayout S A) (x : TwoValueCandidate S A) :
    Decidable (ramCandidate a M x) := by
  rcases x with ⟨⟨p,q⟩,⟨f,⟨⟨j,k⟩,⟨v,⟨L,R⟩⟩⟩⟩⟩
  unfold ramCandidate
  infer_instance

theorem ramCandidate_iff [Nonempty A] (a : Algebra S A) (M : ObserverLayout S A)
    (x : TwoValueCandidate S A) : ramCandidate a M x ↔ twoValueCandidateAccepts a x := by
  rcases x with ⟨⟨p,q⟩,⟨f,⟨⟨j,k⟩,⟨v,⟨L,R⟩⟩⟩⟩⟩
  have h (t : A) : memRead M.carrier (groundRAM a M (Fintype.card A)) t = true ↔ t ∈ finiteGround a :=
    (read_groundRAM_fin a M t).trans (mem_finiteGround a t).symm
  simp only [ramCandidate,twoValueCandidateAccepts,h,contextRAM_exact]

def indexedTwoValueAccepts (a : Algebra S A) (L : ObserverLayout S A) : Bool :=
  if Fintype.card A < 2 then false
  else @decide _ (@Fintype.decidableExistsFintype (TwoValueCandidate S A)
    (ramCandidate a L) (ramCandidateDecidable a L) inferInstance)

theorem indexedTwoValueAccepts_exact (a : Algebra S A) (L : ObserverLayout S A) :
    indexedTwoValueAccepts a L = true ↔ existsGroundTwoValueConjunction a := by
  by_cases h : Fintype.card A < 2
  · rw [indexedTwoValueAccepts,if_pos h]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨p,q,hne,_,_,_⟩
    exact (Nat.not_le_of_lt h) (by simpa [hne] using
      (Finset.card_le_card (Finset.subset_univ ({p,q} : Finset A))))
  · unfold indexedTwoValueAccepts
    rw [if_neg h]
    haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    letI : Decidable (∃ x : TwoValueCandidate S A, ramCandidate a L x) :=
      @Fintype.decidableExistsFintype _ _ (ramCandidateDecidable a L) inferInstance
    rw [decide_eq_true_eq]
    have he := twoValueBatchAccepts_iff a
    letI : Decidable (∃ x : TwoValueCandidate S A, twoValueCandidateAccepts a x) :=
      @Fintype.decidableExistsFintype _ _ (twoValueCandidateDecidable a) inferInstance
    unfold twoValueBatchAccepts at he
    rw [decide_eq_true_eq] at he
    simpa only [ramCandidate_iff] using he

end
end P10
