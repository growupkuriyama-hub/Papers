import P13.PhysicalInputRead.TwoTrackCompiler

/-! Exact end-to-end acceptance of the compiled fixed program. The
soundness direction examines every physical witness, not just words
chosen by the forward simulator. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def expand {A : Type*} : List A → List A
  | [] => []
  | a::w => a::a::a::a::expand w

theorem read_expand {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (p : Config q n) (w : List (Fin c)) :
    read (unboundedStep (compile m) input) (encode p) (expand w) =
      encode (read (step m input) p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change read (unboundedStep (compile m) input) (encode p) ([a,a,a,a]++expand w) = _
    rw [read_append,four_steps,ih]
    rfl

theorem accept_absorbs {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (w : List (Fin c)) : read (unboundedStep (compile m) input) none w=none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem extract_packets {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (k : ℕ) (w : List (Fin c)) (p : Config q n) (hl : w.length=4*k) :
    ∃ v, v.length=k ∧ read (unboundedStep (compile m) input) (encode p) w =
      encode (read (step m input) p v) := by
  induction k generalizing w p with
  | zero =>
    have : w=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst w
    exact ⟨[],rfl,rfl⟩
  | succ k ih =>
    match w with
    | a₀::a::a₂::a₃::w =>
      have hw : w.length=4*k := by simp at hl; omega
      obtain ⟨v,hv,he⟩ := ih w (step m input p a) hw
      refine ⟨a::v,by simp [hv],?_⟩
      change read (unboundedStep (compile m) input) (encode p) ([a₀,a,a₂,a₃]++w) = _
      rw [read_append,four_steps,he]
      rfl
    | [] => simp at hl
    | [_] => simp at hl; omega
    | [_,_] => simp at hl; omega
    | [_,_,_] => simp at hl; omega

theorem binary_reach_accept {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (p : Config q n) :
    Reach (unboundedStep (compile m) input) (encode p) none ↔ Reach (step m input) p none := by
  constructor
  · rintro ⟨w,hw⟩
    cases w with
    | nil => exact ⟨[],encode_accept p |>.mp hw⟩
    | cons a w =>
      let z := a::w
      let padded := z ++ List.replicate (4-z.length%4) a
      have hp : padded.length=4*(z.length/4+1) := by
        simp only [padded,List.length_append,List.length_replicate]; omega
      have hacc : read (unboundedStep (compile m) input) (encode p) padded=none := by
        rw [read_append,show read (unboundedStep (compile m) input) (encode p) z=none from hw]
        exact accept_absorbs m input _
      obtain ⟨v,_,he⟩ := extract_packets m input _ padded p hp
      exact ⟨v,(encode_accept _).mp (he.symm.trans hacc)⟩
  · rintro ⟨w,hw⟩
    exact ⟨expand w,by rw [read_expand,hw]; rfl⟩

theorem compile_accepts_iff {q c n : ℕ} (m : Source q c) (input : Fin n → Bool) :
    Reach (unboundedStep (compile m) input) (unboundedStart (compile m)) none ↔
      Reach (step m input) (initial m) none := by
  rw [←encode_initial]
  exact binary_reach_accept m input (initial m)

end P11.Complexity.WorkTape.TwoTrack
