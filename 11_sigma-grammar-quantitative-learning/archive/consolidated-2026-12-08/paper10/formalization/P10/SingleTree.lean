import P10.Evidence
import P10.Filter
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.List

namespace P10

def Term.code {S : Signature} [Encodable S.Symbol] : Term S → Nat
  | .node f cs => Nat.pair (Encodable.encode f) (Encodable.encode (List.ofFn fun i => (cs i).code))

theorem Term.code_injective {S : Signature} [Encodable S.Symbol] :
    Function.Injective (@Term.code S _) := by
  intro s
  induction s with
  | node f cs ih =>
    intro t ht
    cases t with
    | node g ds =>
      rw [Term.code, Term.code, Nat.pair_eq_pair] at ht
      obtain ⟨hf, hcs⟩ := ht
      have hfg : f = g := Encodable.encode_injective hf
      subst g
      have hd := List.ofFn_injective (Encodable.encode_injective hcs)
      congr 1
      funext i
      exact ih i (congrFun hd i)

instance {S : Signature} [Countable S.Symbol] : Countable (Term S) := by
  letI := Encodable.ofCountable S.Symbol
  exact ⟨Term.code, Term.code_injective⟩

theorem exists_text_of_nonempty {L : Language T} [Countable T]
    (hn : ∃ x, x ∈ L) : ∃ t, IsText L t := by
  classical
  obtain ⟨x0, hx0⟩ := hn
  obtain ⟨e, he⟩ := Countable.exists_injective_nat T
  let P (n : Nat) := ∃ x, x ∈ L ∧ e x = n
  let t (n : Nat) := if h : P n then Classical.choose h else x0
  refine ⟨t, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    refine ⟨e x, ?_⟩
    have hp : P (e x) := ⟨x, hx, rfl⟩
    simpa only [t, dif_pos hp] using he (Classical.choose_spec hp).2
  · rintro ⟨n, rfl⟩
    by_cases hp : P n
    · simpa only [t, dif_pos hp] using (Classical.choose_spec hp).1
    · simpa only [t, dif_neg hp] using hx0

theorem singleTree_filter {S : Signature} {A : Type} [Fintype A]
    (a : Algebra S A) {L : Language (Term S)} (hL : Regular L)
    (hs : HSubstitutable a L) (F : A → Prop) :
    Regular (TypeFilter a F L) ∧ HSubstitutable a (TypeFilter a F L) :=
  ⟨regular_filter a F hL, typeFilter_preserves_substitutability a L F hs⟩

theorem singleTree_characteristic {S : Signature} {L : Language (Term S)}
    {b : Term S} {hyp : Set (Term S) → H} {language : H → Language (Term S)}
    {K J : Set (Term S)} (hb : b ∈ L)
    (hK : CharSample hyp language L K) (hJ : CharSample hyp language (L \ {b}) J) :
    b ∈ K := charSample_exclusion hb hK hJ

theorem singleTree_locking {S : Signature} [Finite S.Symbol]
    {L : Language (Term S)} {b : Term S} {s : List (Term S)}
    {hyp : List (Term S) → H} {language : H → Language (Term S)}
    (hb : b ∈ L) (hs : Locking hyp language L s)
    (hex : TxtExOn hyp language (L \ {b}))
    (hn : ∃ x, x ∈ L \ {b}) :
    b ∈ s := locking_exclusion hb hs hex (exists_text_of_nonempty hn)

end P10
