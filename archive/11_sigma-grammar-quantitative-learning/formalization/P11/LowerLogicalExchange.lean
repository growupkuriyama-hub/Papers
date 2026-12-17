import P11.LowerTokenLists

/-! The source-token part of exchange for the actual fixed-alphabet
code. Accepting the replacement source word is not yet a statement
that the literal splice equals its encoding. -/

namespace P11.FixedTyping.LowerLogicalExchange

open FreeMonoid LowerCodeWords LowerEncodedMarkers LowerTokenLists LowerSourceParser
variable {A : Type*}

theorem source_replacement {a b xi : FreeMonoid A} (ha : Primitive a)
    (hd : 0 < a.length) (hl : a.length = b.length) (hne : a ≠ b)
    {n : ℕ} {u v w : List Letter} (hU : Word n u) (hV : Word n v) (hW : Word n w)
    {p e e' f q g : ℕ}
    (hu : p+e+f = (encode a b xi u).length)
    (hv : p+e'+f = (encode a b xi v).length)
    (hw : q+e+g = (encode a b xi w).length)
    (hpre : ∀ i < p, read a b xi u i = read a b xi v i)
    (hsuf : ∀ i < f, read a b xi u (p+e+i) = read a b xi v (p+e'+i))
    (hfact : ∀ i < e, read a b xi u (p+i) = read a b xi w (q+i)) :
    u = v ∨
      (Varied (tokens (width a xi) (offset a xi) u p e) ∧
        Varied (tokens (width a xi) (offset a xi) v p e') ∧
        p % width a xi = q % width a xi ∧
        (q+e) % width a xi = (p+e') % width a xi ∧
        Word n (tokens (width a xi) (offset a xi) w 0 q ++
          tokens (width a xi) (offset a xi) v p e' ++
          tokens (width a xi) (offset a xi) w (q+e) g)) := by
  let k := width a xi
  let o := offset a xi
  have ho : o < k := offset_lt_width hd
  have hP : tokens k o u 0 p = tokens k o v 0 p :=
    prefix_tokens_agree hd hl hne (by omega) (by omega) hpre
  have hQ : tokens k o u (p+e) f = tokens k o v (p+e') f :=
    suffix_tokens_agree hd hl hne hu hv hsuf
  have huT := partition_tokens ho (hu.trans (encode_length hl u))
  have hvT := partition_tokens ho (hv.trans (encode_length hl v))
  have hwT := partition_tokens ho (hw.trans (encode_length hl w))
  have hA : Word n (tokens k o u 0 p ++ tokens k o u p e ++ tokens k o u (p+e) f) :=
    huT.symm ▸ hU
  have hB : Word n (tokens k o u 0 p ++ tokens k o v p e' ++ tokens k o u (p+e) f) := by
    rwa [hP,hQ,hvT]
  rcases (sharing_context hA hB).2 with he | ⟨hVar, hVar'⟩
  · left
    rw [← huT, ← hvT, hP, hQ, he]
  · right
    obtain ⟨j,h₀,h₁⟩ := consecutive_tokens_of_varied hVar
    have hnU : p+e ≤ (encode a b xi u).length := by omega
    have hnW : q+e ≤ (encode a b xi w).length := by omega
    have hr : p ≡ q [MOD k] :=
      equal_factor_start_residue ha hd hl hne hnU hnW h₀ h₁ hfact
    have hright : p+e ≡ p+e' [MOD k] :=
      LowerCodePositions.same_right_residue (hu.trans (encode_length hl u))
        (hv.trans (encode_length hl v))
    refine ⟨hVar, hVar', hr, (hr.add_right e).symm.trans hright, ?_⟩
    have hT : tokens k o u p e = tokens k o w q e :=
      middle_tokens_agree ha hd hl hne hnU hnW h₀ h₁ hfact
    have hL : Word n (tokens k o w 0 q ++ tokens k o u p e ++ tokens k o w (q+e) g) := by
      rwa [hT,hwT]
    exact (substitution hA hB _ _).mp hL

end P11.FixedTyping.LowerLogicalExchange
