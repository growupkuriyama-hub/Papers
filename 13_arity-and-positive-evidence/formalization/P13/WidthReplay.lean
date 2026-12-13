import P13.AlternatingTyping

/-! A homogeneous chain long enough to make the alternating
replacement idempotent cannot occur in a slot with no
test-preserving strict shortening. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

theorem shortening_from_safe_chain (t : PosWord A →ₙ* T)
    (C : Tests T) (P : Set T) (hP : P∈C) (e f : T) (he : e*e=e)
    (hs : e∈safeIdeal C) (x y : WithOne T) (hAccept : passes P x y e)
    {l r : ℕ}
    (v : ShortChain p l r (2*(Fintype.card T).factorial+1))
    (hv : v.homogeneous t e f) :
    ∃ d : ParseChange p l r, d.factor.length<r-l ∧
      x*extendTyping t (FreeMonoid.ofList d.factor)*y ∈
        (fun z : T => (z : WithOne T)) '' P := by
  let m := (Fintype.card T).factorial
  obtain ⟨k,hk,_,_,_,hPass⟩ := factorial_alternating_safe hP e f he
    (not_exposed_of_safe hs) x y hAccept
  refine ⟨v.replay false,?_,?_⟩
  · let n := 2*m-1
    have h0 : 0<m := Nat.factorial_pos _
    have he : 2*m+1=n+2 := by dsimp only [n]; omega
    have cast_factor {i j : ℕ} (he : i=j) (w : ShortChain p l r i) :
        ((he ▸ w : ShortChain p l r j).replay false).factor=(w.replay false).factor := by
      cases he
      rfl
    have hh := (he ▸ v : ShortChain p l r (n+2)).replay_length_lt
    rwa [cast_factor] at hh
  · rw [v.replay_type_odd t e f hv,hk]
    exact hPass

end P13.OneHole
