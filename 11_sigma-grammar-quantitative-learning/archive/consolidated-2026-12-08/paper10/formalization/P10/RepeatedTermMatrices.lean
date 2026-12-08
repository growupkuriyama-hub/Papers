import P10.CentralCertificates

namespace P10

/-- Ordinary binary polynomial syntax. Unlike LinearPolynomial, a
variable may occur more than once (or not occur at all). -/
inductive BinaryPolynomial (A H : Type)
  | param : A → BinaryPolynomial A H
  | var : H → BinaryPolynomial A H
  | fork : BinaryPolynomial A H → BinaryPolynomial A H → BinaryPolynomial A H

def BinaryPolynomial.value {A H : Type} (m : A → A → A)
    (v : H → A) : BinaryPolynomial A H → A
  | .param a => a
  | .var i => v i
  | .fork l r => m (l.value m v) (r.value m v)

def BinaryPolynomial.matrix {A H : Type} (m : A → A → A) (t : BinaryPolynomial A H)
    (w : H → TermMatrix A) : TermMatrix A :=
  ⟨t.value m (fun i => (w i).a),t.value m (fun i => (w i).b),
   t.value m (fun i => (w i).c),t.value m (fun i => (w i).d)⟩

theorem CentralCertificate.binaryPolynomial_mem {A H : Type} {m : A → A → A}
    {below above : A → A → Prop} (c : CentralCertificate m below above)
    (t : BinaryPolynomial A H) (w : H → TermMatrix A) (hw : ∀ i, w i ∈ c.seen) :
    t.matrix m w ∈ c.seen := by
  induction t with
  | param p => exact c.diagonal p
  | var i => exact hw i
  | fork l r hl hr => exact c.step _ _ hl hr

def OrdinaryCentral {A : Type} (m : A → A → A) (below above : A → A → Prop) : Prop :=
  ∀ (H : Type) [DecidableEq H] (t : BinaryPolynomial A H) (U : Finset H)
    (v v' w w' : H → A),
    (∀ i, above (v i) (v' i)) → (∀ i, above (w i) (w' i)) →
    below
      (t.value m (fun i => if i ∈ U then w i else v i))
      (t.value m (fun i => if i ∈ U then w' i else v i)) →
    below
      (t.value m (fun i => if i ∈ U then w i else v' i))
      (t.value m (fun i => if i ∈ U then w' i else v' i))

theorem CentralCertificate.ordinaryCentral {A : Type} {m : A → A → A}
    {below above : A → A → Prop} (cert : CentralCertificate m below above) :
    OrdinaryCentral m below above := by
  intro H _ t U v v' w w' hv hw he
  let z (i : H) : TermMatrix A :=
    ⟨if i∈U then w i else v i, if i∈U then w' i else v i,
     if i∈U then w i else v' i, if i∈U then w' i else v' i⟩
  have hz (i) : z i ∈ cert.seen := by
    by_cases hi : i∈U
    · simpa [z,hi] using cert.col (w i) (w' i) (hw i)
    · simpa [z,hi] using cert.row (v i) (v' i) (hv i)
  exact cert.central _ (cert.binaryPolynomial_mem t z hz) he

end P10
