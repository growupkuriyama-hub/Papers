import P11.LowerEvidenceWitness

open FreeMonoid P11.FixedTyping
open LowerSourceParser LowerCodeWords LowerEncodedMarkers LowerWitnessGrammar LowerEvidenceWitness

private def a : FreeMonoid Nat := ofList [0,0,1]
private def b : FreeMonoid Nat := ofList [0,1,0]
private def xi : FreeMonoid Nat := ofList [1]

example : Derives (table a b xi 2) (.all 2) (encode a b xi (fullWord 2)) :=
  (word_complete _ _ _ (fullWord_mem 2) le_rfl).1

example : Derives (table a b xi 2) (.required 2) (encode a b xi (reducedWord 2)) :=
  (word_complete _ _ _ (reducedWord_mem 2) le_rfl).2 (reducedWord_has_reduced (by decide))

example : (encode a b xi (reducedWord 2)).length = 240 := by
  rw [encode_length (b := b) (by decide), reducedWord_length]
  decide

example : presentationSize a b xi 2 ≤ 1089 :=
  presentation_bound (by decide : a.length = b.length) 2

example {M : Type*} [Monoid M] {s : FreeMonoid Nat →* M} (C : CodeCertificate s) :
    C.Lminus 2 = C.L 2 \ {C.longWord 2} := C.singleton_deletion 2
