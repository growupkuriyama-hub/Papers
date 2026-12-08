import P10.FiniteContextOrbit
import P10.ConjunctionCertificate

namespace P10

def TwoContext.IsRooted {S : Signature} : TwoContext S → Prop
  | .fork _ => True
  | .above .. => False

def GroundValue {S : Signature} (a : Algebra S A) (p : A) : Prop :=
  ∃ t : Term S, t.eval a = p

def HasRestrictedConjunction {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (rooted absolute : Bool) : Prop :=
  ∃ (d : TwoContext S) (P R : A → Prop),
    (rooted = true → d.IsRooted) ∧ (absolute = true → ∀ p, GroundValue a p → P p) ∧
    RelativeConjunction (d.eval a) P R ∧ ∀ p, P p → GroundValue a p

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def finiteForkTable (a : Algebra S A) (f : S.Symbol) (j k : Fin (S.arity f))
    (v : {i : Fin (S.arity f) // i ≠ j ∧ i ≠ k} → A) (L R : A → A) : A × A → A :=
  fun xy => a.op f (fun i => if h1 : i = j then L xy.1 else if h2 : i = k then R xy.2 else v ⟨i,⟨h1,h2⟩⟩)

def finiteTwoTable (a : Algebra S A) (rooted : Bool) (T : A × A → A) : Prop :=
  ∃ f : S.Symbol, ∃ j k : Fin (S.arity f), ∃ v : {i : Fin (S.arity f) // i ≠ j ∧ i ≠ k} → A,
    ∃ L R : A → A, j ≠ k ∧ (∀ i, v i ∈ finiteGround a) ∧
    L ∈ finiteContextOrbit a id ∧ R ∈ finiteContextOrbit a id ∧
    ((rooted = true ∧ T = finiteForkTable a f j k v L R) ∨
      (rooted = false ∧ T ∈ finiteContextOrbit a (finiteForkTable a f j k v L R)))

theorem finiteTwoTable_iff (a : Algebra S A) (rooted : Bool) (T : A × A → A) :
    finiteTwoTable a rooted T ↔
      ∃ d : TwoContext S, (rooted = true → d.IsRooted) ∧ ∀ x y, d.eval a x y = T (x,y) := by
  constructor
  · rintro ⟨f,j,k,v,L,R,hjk,hv,hL,hR,ho⟩
    obtain ⟨l,hl⟩ := (mem_finiteContextOrbit _ _ _).mp hL
    obtain ⟨r,hr⟩ := (mem_finiteContextOrbit _ _ _).mp hR
    have hex (t : { t : Fin (S.arity f) // t ≠ j ∧ t ≠ k }) :
        ∃ u : Term S, u.eval a = v t :=
      (mem_finiteGround _ _).mp (hv t)
    choose side hs using hex
    let node : Rooted2 S :=
      ⟨f,j,k,hjk,(fun i h1 h2 => side ⟨i,⟨h1,h2⟩⟩),l,r⟩
    have he (x y : A) : node.eval a x y = finiteForkTable a f j k v L R (x,y) := by
      unfold Rooted2.eval finiteForkTable
      dsimp only [node]
      congr 1
      funext t
      split
      · exact hl _
      · split
        · exact hr _
        · exact hs _
    cases rooted with
    | true =>
      simp at ho
      exact ⟨.fork node,fun _ => trivial,fun x y => (he x y).trans (congrFun ho (x,y)).symm⟩
    | false =>
      simp at ho
      obtain ⟨o,hoo⟩ := (mem_finiteContextOrbit _ _ _).mp ho
      refine ⟨o.aroundTwo (.fork node),by simp,?_⟩
      intro x y
      rw [Context.aroundTwo_eval]
      change o.value a (node.eval a x y) = _
      rw [he]
      exact hoo (x,y)
  · rintro ⟨d,hd,hT⟩
    let o := d.split.1
    let r := d.split.2
    let v : {i : Fin (S.arity r.symbol) // i ≠ r.left ∧ i ≠ r.right} → A :=
      fun i => (r.side i.val i.property.1 i.property.2).eval a
    let L : A → A := r.leftContext.value a
    let R : A → A := r.rightContext.value a
    refine ⟨r.symbol,r.left,r.right,v,L,R,r.distinct,?_,?_,?_,?_⟩
    · intro i
      exact (mem_finiteGround _ _).mpr ⟨r.side i.val i.property.1 i.property.2,rfl⟩
    · exact (mem_finiteContextOrbit _ _ _).mpr ⟨r.leftContext,fun _ => rfl⟩
    · exact (mem_finiteContextOrbit _ _ _).mpr ⟨r.rightContext,fun _ => rfl⟩
    · have he (x y : A) : r.eval a x y = finiteForkTable a r.symbol r.left r.right v L R (x,y) := rfl
      cases rooted with
      | false =>
        simp only [Bool.false_eq_true, false_and, false_or, true_and]
        apply (mem_finiteContextOrbit _ _ _).mpr
        exact ⟨o,fun ⟨x,y⟩ =>
          (congrArg (o.value a) (he x y)).symm.trans ((d.eval_split a x y).symm.trans (hT x y))⟩
      | true =>
        simp only [Bool.true_eq_false, and_false, false_and, or_false, true_and]
        have hh : o = .hole := by
          cases d with
          | fork _ => rfl
          | above _ _ _ _ => exact False.elim (hd rfl)
        funext xy
        obtain ⟨x,y⟩ := xy
        rw [←he]
        have hsplit := d.eval_split a x y
        change d.eval a x y = o.value a (r.eval a x y) at hsplit
        rw [hh] at hsplit
        exact (hT x y).symm.trans hsplit

def finiteConjunction (a : Algebra S A) (rooted absolute : Bool) : Prop :=
  ∃ (P R : Finset A) (T : A × A → A), P ⊆ finiteGround a ∧
    (absolute = true → finiteGround a ⊆ P) ∧
    checkConjunction (fun x y => T (x,y)) P R = true ∧ finiteTwoTable a rooted T

theorem checkConjunction_complete (g : A → A → A) (P R : Finset A)
    (h : RelativeConjunction g (fun x => x ∈ P) (fun x => x ∈ R)) :
    checkConjunction g P R = true := by
  apply decide_eq_true
  exact ⟨h.nonempty,fun _ hp => h.subset _ hp,h.proper,
    fun x y hx hy => ⟨h.closed x y hx hy,h.iff_both x y hx hy⟩⟩

theorem finiteConjunction_iff (a : Algebra S A) (rooted absolute : Bool) :
    finiteConjunction a rooted absolute ↔ HasRestrictedConjunction a rooted absolute := by
  constructor
  · rintro ⟨P,R,T,hP,hA,hc,hT⟩
    obtain ⟨d,hd,he⟩ := (finiteTwoTable_iff a rooted T).mp hT
    have hr := checkConjunction_sound _ _ _ hc
    rw [show (fun x y => T (x,y)) = d.eval a from funext fun x => funext fun y => (he x y).symm] at hr
    exact ⟨d,fun p => p ∈ P,fun p => p ∈ R,hd,
      fun h p hp => hA h ((mem_finiteGround _ _).mpr hp),hr,
      fun p hp => (mem_finiteGround _ _).mp (hP hp)⟩
  · classical
    rintro ⟨d,P,R,hd,hA,hc,hP⟩
    let U := Finset.univ.filter P
    let V := Finset.univ.filter R
    let T : A × A → A := fun xy => d.eval a xy.1 xy.2
    have eU (p : A) : p ∈ U ↔ P p := by simp [U]
    have eV (p : A) : p ∈ V ↔ R p := by simp [V]
    refine ⟨U,V,T,?_,?_,?_,(finiteTwoTable_iff a rooted T).mpr ⟨d,hd,fun _ _ => rfl⟩⟩
    · intro p hp
      exact (mem_finiteGround _ _).mpr (hP p ((eU p).mp hp))
    · intro ha p hp
      exact (eU p).mpr (hA ha p ((mem_finiteGround _ _).mp hp))
    · apply checkConjunction_complete
      simpa only [eU,eV] using hc

def restrictedConjunctionDecidable (a : Algebra S A) (rooted absolute : Bool) :
    Decidable (HasRestrictedConjunction a rooted absolute) := by
  letI : ∀ T, Decidable (finiteTwoTable a rooted T) := by
    intro T
    unfold finiteTwoTable
    refine @Fintype.decidableExistsFintype _ _ ?_ inferInstance
    intro f
    refine @Fintype.decidableExistsFintype _ _ ?_ inferInstance
    intro j
    refine @Fintype.decidableExistsFintype _ _ ?_ inferInstance
    intro k
    refine @Fintype.decidableExistsFintype _ _ ?_ inferInstance
    intro v
    infer_instance
  haveI : Decidable (finiteConjunction a rooted absolute) := by unfold finiteConjunction; infer_instance
  exact decidable_of_iff (finiteConjunction a rooted absolute) (finiteConjunction_iff a rooted absolute)

end

theorem unrestrictedConjunction_iff {S : Signature.{0}} {A : Type} (a : Algebra S A) :
    HasRestrictedConjunction a false false ↔ HasConjunctiveContext a := by
  constructor
  · rintro ⟨d,P,R,_,_,h,hr⟩
    exact ⟨d,P,R,h,hr⟩
  · rintro ⟨d,P,R,h,hr⟩
    exact ⟨d,P,R,by simp,by simp,h,hr⟩

def hasConjunctiveContextDecidable {S : Signature.{0}} {A : Type}
    [Fintype S.Symbol] [Fintype A] [DecidableEq A] (a : Algebra S A) :
    Decidable (HasConjunctiveContext a) := by
  letI := restrictedConjunctionDecidable a false false
  exact decidable_of_iff _ (unrestrictedConjunction_iff a)

end P10
