import P10.ThreeCatalogTheorems
import P10.QuotientEmbedding

namespace P10

/-- Four entries ordered top-left, top-right, bottom-left, bottom-right. -/
structure TermMatrix (A : Type) where
  a : A
  b : A
  c : A
  d : A

def TermMatrix.op {A : Type} (m : A → A → A) (x y : TermMatrix A) : TermMatrix A :=
  ⟨m x.a y.a,m x.b y.b,m x.c y.c,m x.d y.d⟩

structure CentralCertificate {A : Type} (m : A → A → A) (below above : A → A → Prop) where
  seen : Set (TermMatrix A)
  row : ∀ x y, above x y → ⟨x,x,y,y⟩ ∈ seen
  col : ∀ x y, above x y → ⟨x,y,x,y⟩ ∈ seen
  diagonal : ∀ x, ⟨x,x,x,x⟩ ∈ seen
  step : ∀ x y, x ∈ seen → y ∈ seen → x.op m y ∈ seen
  central : ∀ x ∈ seen, below x.a x.b → below x.c x.d

def matrixOfValues {A : Type} (m : A → A → A) {H : Type}
    (c : LinearPolynomial (semigroupSignature A) A H) (w : H → TermMatrix A) : TermMatrix A :=
  ⟨c.value (namedBinaryObserver m) (fun i => (w i).a),
   c.value (namedBinaryObserver m) (fun i => (w i).b),
   c.value (namedBinaryObserver m) (fun i => (w i).c),
   c.value (namedBinaryObserver m) (fun i => (w i).d)⟩

theorem CentralCertificate.polynomial_mem {A : Type} {m : A → A → A}
    {below above : A → A → Prop} (e : CentralCertificate m below above) {H : Type}
    (c : LinearPolynomial (semigroupSignature A) A H) (w : H → TermMatrix A)
    (hw : ∀ i, w i ∈ e.seen) : matrixOfValues m c w ∈ e.seen := by
  induction c with
  | param p => exact e.diagonal p
  | hole => exact hw PUnit.unit
  | fork f cs ih =>
    cases f with
    | some p => exact e.diagonal p
    | none =>
      exact e.step _ _ (ih 0 _ (fun i => hw ⟨0,i⟩)) (ih 1 _ (fun i => hw ⟨1,i⟩))

theorem CentralCertificate.polynomial_central {A : Type} {m : A → A → A}
    {below above : A → A → Prop} (e : CentralCertificate m below above) {H : Type}
    [DecidableEq H] (c : LinearPolynomial (semigroupSignature A) A H)
    (U : Finset H) (v v' w w' : H → A)
    (hv : ∀ i, above (v i) (v' i)) (hw : ∀ i, above (w i) (w' i))
    (he : below
      (c.value (namedBinaryObserver m) (fun i => if i ∈ U then w i else v i))
      (c.value (namedBinaryObserver m) (fun i => if i ∈ U then w' i else v i))) :
    below
      (c.value (namedBinaryObserver m) (fun i => if i ∈ U then w i else v' i))
      (c.value (namedBinaryObserver m) (fun i => if i ∈ U then w' i else v' i)) := by
  let box (i : H) : TermMatrix A :=
    ⟨if i∈U then w i else v i, if i∈U then w' i else v i,
     if i∈U then w i else v' i, if i∈U then w' i else v' i⟩
  have hm (i : H) : box i ∈ e.seen := by
    by_cases hi : i∈U
    · simpa [box,hi] using e.col (w i) (w' i) (hw i)
    · simpa [box,hi] using e.row (v i) (v' i) (hv i)
  exact e.central _ (e.polynomial_mem c box hm) he

theorem CentralCertificate.linearAbelian {A : Type} {m : A → A → A}
    (e : ObserverCongruence (namedBinaryObserver m))
    (cert : CentralCertificate m Eq e.eqv.r) : e.LinearAbelian := by
  intro H _ _ c U base v v' w w' hv hv' hw hw'
  exact cert.polynomial_central c U v v' w w'
    (fun i => e.eqv.trans (e.eqv.symm (hv i)) (hv' i))
    (fun i => e.eqv.trans (e.eqv.symm (hw i)) (hw' i))

theorem LinearPolynomial.value_mapParams_quot {S : Signature.{0}} {A H : Type}
    {a : Algebra S A} (e : ObserverCongruence a) (c : LinearPolynomial S A H) (v : H → A) :
    (c.mapParams e.toQuot).value e.quotAlg (fun i => e.toQuot (v i)) = e.toQuot (c.value a v) := by
  induction c with
  | param p => rfl
  | hole => rfl
  | fork f cs ih => simp only [mapParams,value,ih,e.op_toQuot]

theorem LinearPolynomial.mapParams_of_section {S : Signature.{0}} {A B H : Type}
    (f : A → B) (g : B → A) (h : ∀ x, f (g x)=x) (c : LinearPolynomial S B H) :
    (c.mapParams g).mapParams f=c := by
  induction c with
  | param p => simp [LinearPolynomial.mapParams,h]
  | hole => rfl
  | fork f cs ih =>
    simp only [LinearPolynomial.mapParams]
    congr 1
    funext i
    exact ih i

theorem CentralCertificate.quotient_total_linearAbelian {A : Type} {m : A → A → A}
    (e : ObserverCongruence (namedBinaryObserver m))
    (cert : CentralCertificate m e.eqv.r (fun _ _ => True)) :
    (ObserverCongruence.total e.quotAlg).LinearAbelian := by
  classical
  intro H _ _ c U base v v' w w' _ _ _ _ he
  let c' := c.mapParams (fun q => q.out)
  have hmap (t : H → Quotient e.eqv) :
      e.toQuot (c'.value (namedBinaryObserver m) (fun i => (t i).out)) = c.value e.quotAlg t := by
    rw [← LinearPolynomial.value_mapParams_quot]
    have ht : (fun i => e.toQuot (t i).out)=t := funext fun i => Quotient.out_eq (t i)
    rw [ht]
    have hc : c'.mapParams e.toQuot = c :=
      LinearPolynomial.mapParams_of_section e.toQuot (fun q => q.out) (fun q => Quotient.out_eq q) c
    rw [hc]
  have hval (u t : H → Quotient e.eqv) :
      e.toQuot (c'.value (namedBinaryObserver m) (fun i => if i∈U then (t i).out else (u i).out)) =
      c.value e.quotAlg (fun i => if i∈U then t i else u i) := by
    rw [← hmap]
    congr 2
    funext i
    by_cases hi : i∈U <;> simp [hi]
  rw [← hval v w, ← hval v w'] at he
  rw [← hval v' w, ← hval v' w']
  exact e.toQuot_eq.mpr (cert.polynomial_central c' U
    (fun i => (v i).out) (fun i => (v' i).out) (fun i => (w i).out) (fun i => (w' i).out)
    (fun _ => trivial) (fun _ => trivial) (e.toQuot_eq.mp he))

end P10
