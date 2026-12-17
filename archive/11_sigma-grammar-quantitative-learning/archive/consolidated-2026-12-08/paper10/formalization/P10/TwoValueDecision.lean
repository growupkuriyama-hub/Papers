import P10.FiniteContextOrbit
import P10.ConjunctionCertificate

namespace P10

def pairValues {A : Type} (p q : A) : Fin 2 → A := ![p,q]
def fourAnswers {A : Type} (p q : A) : Fin 4 → A := ![p,q,q,q]
def fourLeft : Fin 4 → Fin 2 := ![0,0,1,1]
def fourRight : Fin 4 → Fin 2 := ![0,1,0,1]

def exactTwoValueContext {S : Signature.{0}} {A : Type}
    (a : Algebra S A) (p q : A) : Prop :=
  ∃ d : TwoContext S, ∀ i : Fin 4,
    d.eval a (pairValues p q (fourLeft i)) (pairValues p q (fourRight i)) = fourAnswers p q i

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def twoValueRootTable (a : Algebra S A) (f : S.Symbol)
    (j k : Fin (S.arity f)) (v : Fin (S.arity f) → A) (L R : Fin 2 → A) : Fin 4 → A :=
  fun i => a.op f (fun t => if t = j then L (fourLeft i)
    else if t = k then R (fourRight i) else v t)

def twoValueSearch (a : Algebra S A) (p q : A) : Prop :=
  ∃ f : S.Symbol, ∃ j k : Fin (S.arity f), ∃ v : Fin (S.arity f) → A,
    ∃ L R : Fin 2 → A, j ≠ k ∧
      (∀ t, t ≠ j → t ≠ k → v t ∈ finiteGround a) ∧
      L ∈ finiteContextOrbit a (pairValues p q) ∧
      R ∈ finiteContextOrbit a (pairValues p q) ∧
      fourAnswers p q ∈ finiteContextOrbit a (twoValueRootTable a f j k v L R)

theorem twoValueSearch_iff (a : Algebra S A) (p q : A) :
    twoValueSearch a p q ↔ exactTwoValueContext a p q := by
  constructor
  · rintro ⟨f,j,k,v,L,R,hjk,hv,hL,hR,ho⟩
    obtain ⟨l,hl⟩ := (mem_finiteContextOrbit _ _ _).mp hL
    obtain ⟨r,hr⟩ := (mem_finiteContextOrbit _ _ _).mp hR
    obtain ⟨o,hoo⟩ := (mem_finiteContextOrbit _ _ _).mp ho
    have hex (t : { t : Fin (S.arity f) // t ≠ j ∧ t ≠ k }) :
        ∃ u : Term S, u.eval a = v t.val :=
      (mem_finiteGround _ _).mp (hv t.val t.property.1 t.property.2)
    choose side hs using hex
    let node : Rooted2 S :=
      ⟨f,j,k,hjk,(fun i h1 h2 => side ⟨i,⟨h1,h2⟩⟩),l,r⟩
    refine ⟨o.aroundTwo (.fork node),?_⟩
    intro i
    rw [Context.aroundTwo_eval]
    have he : node.eval a (pairValues p q (fourLeft i)) (pairValues p q (fourRight i)) =
        twoValueRootTable a f j k v L R i := by
      unfold Rooted2.eval twoValueRootTable
      dsimp only [node]
      congr 1
      funext t
      split
      · exact hl _
      · split
        · exact hr _
        · exact hs _
    change o.value a (node.eval a _ _) = _
    rw [he]
    exact hoo i
  · rintro ⟨d,hd⟩
    let o := d.split.1
    let r := d.split.2
    let v : Fin (S.arity r.symbol) → A := fun i =>
      if hj : i = r.left then p else if hk : i = r.right then p else (r.side i hj hk).eval a
    let L : Fin 2 → A := fun i => r.leftContext.value a (pairValues p q i)
    let R : Fin 2 → A := fun i => r.rightContext.value a (pairValues p q i)
    refine ⟨r.symbol,r.left,r.right,v,L,R,r.distinct,?_,?_,?_,?_⟩
    · intro i hj hk
      exact (mem_finiteGround _ _).mpr ⟨r.side i hj hk,by simp [v,hj,hk]⟩
    · exact (mem_finiteContextOrbit _ _ _).mpr ⟨r.leftContext,fun _ => rfl⟩
    · exact (mem_finiteContextOrbit _ _ _).mpr ⟨r.rightContext,fun _ => rfl⟩
    · apply (mem_finiteContextOrbit _ _ _).mpr
      refine ⟨o,?_⟩
      intro i
      have he : r.eval a (pairValues p q (fourLeft i)) (pairValues p q (fourRight i)) =
          twoValueRootTable a r.symbol r.left r.right v L R i := by
        unfold Rooted2.eval twoValueRootTable
        congr 1
        funext t
        split
        · rfl
        · rename_i hj
          split
          · rfl
          · rename_i hk
            simp [v,hj,hk]
      exact (congrArg (o.value a) he).symm.trans ((d.eval_split a _ _).symm.trans (hd i))

def exactTwoValueContextDecidable (a : Algebra S A) (p q : A) :
    Decidable (exactTwoValueContext a p q) := by
  haveI : Decidable (twoValueSearch a p q) := by
    unfold twoValueSearch
    infer_instance
  exact decidable_of_iff (twoValueSearch a p q) (twoValueSearch_iff a p q)

def groundTwoValueContextDecidable (a : Algebra S A) :
    Decidable (∃ p q, p ≠ q ∧ p ∈ finiteGround a ∧ q ∈ finiteGround a ∧
      exactTwoValueContext a p q) := by
  letI := exactTwoValueContextDecidable a
  infer_instance

end

theorem exactTwoValueContext_rel {S : Signature.{0}} {A : Type}
    (a : Algebra S A) (p q : A) (hne : p ≠ q) :
    exactTwoValueContext a p q ↔
      ∃ d : TwoContext S, RelativeConjunction (d.eval a) (fun x => x=p ∨ x=q) (· = p) := by
  constructor
  · rintro ⟨d,hd⟩
    have hpp : d.eval a p p = p := hd 0
    have hpq : d.eval a p q = q := hd 1
    have hqp : d.eval a q p = q := hd 2
    have hqq : d.eval a q q = q := hd 3
    refine ⟨d,⟨⟨p,rfl⟩,fun _ h => Or.inl h,⟨q,Or.inr rfl,hne.symm⟩,?_,?_⟩⟩
    · rintro x y (rfl | rfl) (rfl | rfl) <;> simp [hpp,hpq,hqp,hqq]
    · rintro x y (rfl | rfl) (rfl | rfl) <;> simp [hpp,hpq,hqp,hqq,hne.symm]
  · rintro ⟨d,hd⟩
    have hpp : d.eval a p p = p := (hd.iff_both p p (.inl rfl) (.inl rfl)).mpr ⟨rfl,rfl⟩
    have out (x y : A) (hx : x=p ∨ x=q) (hy : y=p ∨ y=q)
        (hn : ¬ (x=p ∧ y=p)) : d.eval a x y = q := by
      exact (hd.closed x y hx hy).resolve_left (fun h => hn ((hd.iff_both x y hx hy).mp h))
    have hpq : d.eval a p q = q := out p q (.inl rfl) (.inr rfl) (fun h => hne h.2.symm)
    have hqp : d.eval a q p = q := out q p (.inr rfl) (.inl rfl) (fun h => hne h.1.symm)
    have hqq : d.eval a q q = q := out q q (.inr rfl) (.inr rfl) (fun h => hne h.1.symm)
    refine ⟨d,?_⟩
    intro i
    fin_cases i
    · exact hpp
    · exact hpq
    · exact hqp
    · exact hqq

def existsGroundTwoValueConjunction {S : Signature.{0}} {A : Type}
    (a : Algebra S A) : Prop :=
  ∃ p q : A, p ≠ q ∧ (∃ t : Term S, t.eval a = p) ∧ (∃ t : Term S, t.eval a = q) ∧
    ∃ d : TwoContext S, RelativeConjunction (d.eval a) (fun x => x=p ∨ x=q) (· = p)

def relativeTwoValueDecidable {S : Signature.{0}} {A : Type}
    [Fintype S.Symbol] [Fintype A] [DecidableEq A] (a : Algebra S A) :
    Decidable (existsGroundTwoValueConjunction a) := by
  letI := groundTwoValueContextDecidable a
  refine decidable_of_iff (∃ p q, p ≠ q ∧ p ∈ finiteGround a ∧ q ∈ finiteGround a ∧ exactTwoValueContext a p q) ?_
  unfold existsGroundTwoValueConjunction
  constructor
  · rintro ⟨p,q,hne,hp,hq,hd⟩
    exact ⟨p,q,hne,(mem_finiteGround _ _).mp hp,(mem_finiteGround _ _).mp hq,
      (exactTwoValueContext_rel a p q hne).mp hd⟩
  · rintro ⟨p,q,hne,hp,hq,hd⟩
    exact ⟨p,q,hne,(mem_finiteGround _ _).mpr hp,(mem_finiteGround _ _).mpr hq,
      (exactTwoValueContext_rel a p q hne).mpr hd⟩

end P10
