import P10.ThreeCentral
import P10.ThreeCapCorpus
import P10.CappedContextBound
import P10.BooleanContext

namespace P10.ThreeLower

def proj (p : Nat) (x : A) : Bool := p.testBit x.val

def aff (flags : Nat) (x y : Bool) : Bool :=
  (flags.testBit 0 ^^ (flags.testBit 1 && x)) ^^ (flags.testBit 2 && y)

def affineModel (p flags : Nat) :
    Algebra (semigroupSignature A) P10.B2 :=
  ⟨fun f => match f with
    | none => fun v => boolGroup (aff flags (groupBool (v 0)) (groupBool (v 1)))
    | some c => fun _ => boolGroup (proj p c)⟩

theorem affineModel_affine (p flags : Nat) : BooleanAffine (affineModel p flags) := by
  intro f
  cases f with
  | some c => exact ⟨boolGroup (proj p c),fun _ => false,fun _ => by simp [affineModel]⟩
  | none =>
    refine ⟨boolGroup (flags.testBit 0),![flags.testBit 1,flags.testBit 2],fun v => ?_⟩
    change _ = _ * ∏ i : Fin 2, if (![flags.testBit 1,flags.testBit 2] : Fin 2 → Bool) i then v i else 1
    rw [Fin.prod_univ_two]
    have bg (b : Bool) (x : B2) : boolGroup (b && groupBool x) = if b then x else 1 := by
      cases b <;> simp [boolGroup]
      exact boolGroup_groupBool x
    simp only [affineModel,aff,boolGroup_xor,bg,Matrix.cons_val_zero,Matrix.cons_val_one,mul_assoc]

def checkAffine (m : A → A → A) (p flags : Nat) : Bool :=
  elements.all fun x => elements.all fun y => proj p (m x y) == aff flags (proj p x) (proj p y)

theorem checkAffine_sound (m : A → A → A) (p flags : Nat) (h : checkAffine m p flags=true)
    (x y : A) : proj p (m x y) = aff flags (proj p x) (proj p y) := by
  simp only [checkAffine,List.all_eq_true,beq_iff_eq] at h
  exact h x (mem_elements x) y (mem_elements y)

def affineCongruence (m : A → A → A) (p flags : Nat) (h : checkAffine m p flags=true) :
    ObserverCongruence (namedBinaryObserver m) :=
  binaryObserverCongruence _ (blockSetoid p)
    (fun s x y hxy => by
      change (proj p x == proj p y) = true at hxy
      change (proj p (m s x) == proj p (m s y)) = true
      rw [checkAffine_sound m p flags h,checkAffine_sound m p flags h,beq_iff_eq.mp hxy]
      exact beq_self_eq_true _)
    (fun s x y hxy => by
      change (proj p x == proj p y) = true at hxy
      change (proj p (m x s) == proj p (m y s)) = true
      rw [checkAffine_sound m p flags h,checkAffine_sound m p flags h,beq_iff_eq.mp hxy]
      exact beq_self_eq_true _)

noncomputable def affineQuotientEmbedding (m : A → A → A) (p flags : Nat)
    (h : checkAffine m p flags=true) :
    ObserverEmbedding (affineCongruence m p flags h).quotAlg (affineModel p flags) := by
  let e := affineCongruence m p flags h
  let f : Quotient e.eqv → B2 := Quotient.lift (fun x => boolGroup (proj p x))
    (fun x y he => congrArg boolGroup (beq_iff_eq.mp he))
  have heq (x : A) : f (e.toQuot x) = boolGroup (proj p x) := rfl
  refine ⟨f,?_,?_⟩
  · intro x y he
    obtain ⟨x,rfl⟩ := e.toQuot_surjective x
    obtain ⟨y,rfl⟩ := e.toQuot_surjective y
    apply e.toQuot_eq.mpr
    have hh := congrArg groupBool he
    simp only [heq,groupBool_boolGroup] at hh
    exact beq_iff_eq.mpr hh
  · intro sym v
    classical
    choose x hx using fun i => e.toQuot_surjective (v i)
    rw [show v = fun i => e.toQuot (x i) from funext fun i => (hx i).symm,e.op_toQuot,heq]
    cases sym with
    | some q => rfl
    | none =>
      change boolGroup (proj p (m (x 0) (x 1))) =
        boolGroup (aff flags (groupBool (f (e.toQuot (x 0)))) (groupBool (f (e.toQuot (x 1)))))
      simp only [heq,groupBool_boolGroup,checkAffine_sound m p flags h]

def sameBlockCap (digits : Nat) (x : A) (L : Finset A) : Nat :=
  (digits / 2^(8*x.val+setCode L)) % 2

def sameBlockStates (digits : Nat) : List (A × Nat) :=
  (elements.product (List.range 8)).filter fun p => p.2 == 0 ||
    decide (0 < sameBlockCap digits p.1 (mask p.2))

theorem sameBlockState_of_allowed (digits : Nat) (x : A) (s : Finset A)
    (h : s=∅ ∨ 0 < sameBlockCap digits x s) : (x,setCode s) ∈ sameBlockStates digits := by
  have hc : ∀ s : Finset A, setCode s<8 := by decide
  apply List.mem_filter.mpr
  refine ⟨List.mem_product.mpr ⟨mem_elements x,List.mem_range.mpr (hc s)⟩,?_⟩
  rcases h with rfl | h
  · simp [setCode]
  · have hp : decide (0 < sameBlockCap digits x s)=true := decide_eq_true h
    simp [mask_setCode,hp]

def checkBlockCap (f : A → A → A) (p digits : Nat) : Bool :=
  elements.all (fun x => elements.all fun y =>
    if rangeTest f x && blockFlag p x y && decide (x≠y) then
      decide (1 ≤ sameBlockCap digits x {y})
    else true) &&
  (sameBlockStates digits).all (fun s => (sameBlockStates digits).all (fun t =>
    let r := BinarySwitch.combine f s.1 t.1 (mask s.2) (mask t.2)
    decide (f s.1 t.1 ∉ r →
      min 2 (sameBlockCap digits s.1 (mask s.2)+sameBlockCap digits t.1 (mask t.2)) ≤
        sameBlockCap digits (f s.1 t.1) r)))

def getBlockCertificate (f : A → A → A) (p digits : Nat) (h : checkBlockCap f p digits=true) :
    BinarySwitch.CappedCertificate f (fun x y => rangeTest f x=true ∧ blockFlag p x y=true) 2 where
  bound := sameBlockCap digits
  leaf := by
    intro x y hxy hn
    simp only [checkBlockCap,Bool.and_eq_true,List.all_eq_true] at h
    have hh := h.1 x (mem_elements x) y (mem_elements y)
    simpa [hxy.1,hxy.2,hn] using hh
  step := by
    intro x y L R hx hy hn
    simp only [checkBlockCap,Bool.and_eq_true,List.all_eq_true] at h
    have hh := h.2 (x,setCode L) (sameBlockState_of_allowed digits x L hx)
      (y,setCode R) (sameBlockState_of_allowed digits y R hy)
    simp only [decide_eq_true_eq,mask_setCode] at hh
    exact hh hn
  below := fun _ _ _ => Nat.mod_lt _ (by decide)

theorem affineCongruence_cap (m : A → A → A) (p flags digits : Nat)
    (h : checkAffine m p flags=true) (hc : checkBlockCap m p digits=true) :
    CongruenceCancellationBound (affineCongruence m p flags h) 2 := by
  intro H hH hD c v v' hv he hcard hfull
  let cert := getBlockCertificate m p digits hc
  have hsame : binaryEval (namedBinaryObserver m)=m := rfl
  rw [← hsame] at cert
  exact (Nat.not_lt_of_ge hcard) (cert.context_bound _ _ _ c v v'
    (fun i => ⟨(rangeTest_iff m _).mpr ((namedBinaryObserver_nonleaf m _).mp (hv i)),he i⟩) hfull)

def blockHasLeaf (m : A → A → A) (p : Nat) : Bool :=
  elements.any fun x => elements.any fun y =>
    rangeTest m x && blockFlag p x y && decide (x≠y)

theorem affineCongruence_not_cap_one (m : A → A → A) (p flags : Nat)
    (h : checkAffine m p flags=true) (hh : blockHasLeaf m p=true) :
    ¬ CongruenceCancellationBound (affineCongruence m p flags h) 1 := by
  simp only [blockHasLeaf,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨x,_,y,_,⟨hx,hxy⟩,hne⟩ := hh
  intro hc
  let c : LinearContext (semigroupSignature A) PUnit := .hole
  have hv : NonleafValues (namedBinaryObserver m) x :=
    (namedBinaryObserver_nonleaf m x).mpr ((rangeTest_iff m x).mp hx)
  apply (hc PUnit c (fun _ => x) (fun _ => y) (fun _ => hv) (fun _ => hxy) (by decide))
  intro U hU he
  have hu : PUnit.unit ∈ U := by
    obtain ⟨p,hp⟩ := hU
    cases p
    exact hp
  exact hne (by simpa [c,LinearContext.value,switchAt,hu] using he.symm)

theorem affineQuotient_surjective (m : A → A → A) (p flags : Nat)
    (h : checkAffine m p flags=true) (hlo : 0<p) (hhi : p<7) :
    Function.Surjective (affineQuotientEmbedding m p flags h).fn := by
  have hf : ∀ i : Fin 7, 0 < i.val → ∀ b : Bool, ∃ x : A, proj i.val x=b := by decide
  intro x
  obtain ⟨z,hz⟩ := hf ⟨p,hhi⟩ hlo (groupBool x)
  let e := affineCongruence m p flags h
  refine ⟨e.toQuot z,?_⟩
  change boolGroup (proj p z)=x
  rw [hz,boolGroup_groupBool]

def quotientAccepts (row : Nat) : Bool :=
  let n := tableCode row
  let part := (row/32768)%8
  let flags := (row/262144)%8
  let digits := row/2097152
  let m := table n
  decide (n<19683 ∧ 0<part ∧ part<7) &&
  checkAffine m part flags && checkBlockCap m part digits && blockHasLeaf m part

theorem quotientAccepts_sound (row : Nat) (h : quotientAccepts row=true) :
    let a := namedBinaryObserver (table (tableCode row))
    ∃ e : ObserverCongruence a, ∃ b : Algebra (semigroupSignature A) B2,
      BooleanAffine b ∧ (∃ E : ObserverEmbedding e.quotAlg b, Function.Surjective E.fn) ∧
        CongruenceCancellationBound e 2 ∧ ¬ CongruenceCancellationBound e 1 := by
  simp only [quotientAccepts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨affineCongruence _ _ _ h.1.1.2,affineModel _ _,affineModel_affine _ _,
    ⟨affineQuotientEmbedding _ _ _ h.1.1.2,affineQuotient_surjective _ _ _ h.1.1.2
      h.1.1.1.2.1 h.1.1.1.2.2⟩,
    affineCongruence_cap _ _ _ _ h.1.1.2 h.1.2,affineCongruence_not_cap_one _ _ _ h.1.1.2 h.2⟩

end P10.ThreeLower
