import P13.PhysicalWriteOnlyOutput

/-! Bounded macro executions imply a bound even for physical
prefixes using different choices within a packet, or stopping
before the end of the packet. -/
namespace P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

theorem Within.front {q c n k : ℕ} {M : Program q c} {x : Fin n→Bool}
    {p : UnboundedState q n} (a b : List (Fin c)) (h : Within M x k p (a++b)) :
    Within M x k p a := by
  induction a generalizing p with
  | nil => cases h with
    | nil hp => exact .nil hp
    | cons hp _ => exact .nil hp
  | cons d a ih =>
    cases h with
    | cons hp h => exact .cons hp (ih h)

private theorem within_four_arbitrary {q c n k : ℕ} (M : Source q c) (x : Fin n→Bool)
    (p : Config q n) (a₀ a a₂ a₃ : Fin c) (rest : List (Fin c)) (hp : head p≤k)
    (h : Within (compile M) x (2*k+1) (encode (step M x p a)) rest) :
    Within (compile M) x (2*k+1) (encode p) ([a₀,a,a₂,a₃]++rest) := by
  let u := unboundedStep (compile M) x
  have h0 : workHead (encode p)≤2*k := by rw [head_encode]; omega
  have h1 : workHead (u (encode p) a₀)≤2*k+1 :=
    (workHead_step_le (compile M) x (encode p) a₀).trans (by omega)
  have h2 : workHead (u (u (encode p) a₀) a)≤2*k :=
    (head_after_two M x p a₀ a).trans (by omega)
  have h3 : workHead (u (u (u (encode p) a₀) a) a₂)≤2*k+1 :=
    (workHead_step_le (compile M) x _ a₂).trans (by omega)
  have he : u (u (u (u (encode p) a₀) a) a₂) a₃=encode (step M x p a) := four_steps M x p a₀ a a₂ a₃
  have hTail : Within (compile M) x (2*k+1) (u (u (u (u (encode p) a₀) a) a₂) a₃) rest := by rwa [he]
  exact .cons ((inside_iff_head ..).mpr (h0.trans (Nat.le_succ _)))
    (.cons ((inside_iff_head ..).mpr h1) (.cons ((inside_iff_head ..).mpr (h2.trans (Nat.le_succ _)))
      (.cons ((inside_iff_head ..).mpr h3) hTail)))

theorem compile_all_prefixes {q c n k : ℕ} (M : Source q c) (x : Fin n→Bool)
    (p : Config q n) (h : ∀ as, BoundedTrace M x k p as) (bs : List (Fin c)) :
    Within (compile M) x (2*k+1) (encode p) bs := by
  suffices H : ∀ l : ℕ, ∀ bs : List (Fin c), bs.length=l →
      ∀ p, (∀ as, BoundedTrace M x k p as) → Within (compile M) x (2*k+1) (encode p) bs by
    exact H bs.length bs rfl p h
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro bs hl p hB
    have hp : head p≤k := (hB []).initial_head_le
    have hNext (a : Fin c) (as : List (Fin c)) : BoundedTrace M x k (step M x p a) as := by
      cases hB (a::as) with | cons _ h => exact h
    have hShort (a : Fin c) : Within (compile M) x (2*k+1) (encode (step M x p a)) [] :=
      (hNext a []).expand
    match bs with
    | [] => exact (hB []).expand
    | [a₀] => exact Within.front [a₀] [a₀,a₀,a₀] (within_four_arbitrary M x p a₀ a₀ a₀ a₀ [] hp (hShort a₀))
    | [a₀,a] => exact Within.front [a₀,a] [a,a] (within_four_arbitrary M x p a₀ a a a [] hp (hShort a))
    | [a₀,a,a₂] => exact Within.front [a₀,a,a₂] [a] (within_four_arbitrary M x p a₀ a a₂ a [] hp (hShort a))
    | a₀::a::a₂::a₃::bs =>
      have hn : bs.length<l := by simp at hl; omega
      exact within_four_arbitrary M x p a₀ a a₂ a₃ bs hp
        (ih bs.length hn bs rfl (step M x p a) (hNext a))

end P11.Complexity.WorkTape.TwoTrack
