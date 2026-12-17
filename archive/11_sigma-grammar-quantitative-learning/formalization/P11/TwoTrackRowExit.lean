import P11.TwoTrackBankPower

/-! Exit predicates in the caller model see only aligned control
states. They do not see the three internal row phases. -/
namespace P11.Complexity.WorkTape.TwoTrack.RowStride

open P11.FixedTyping.LabelledGraph

def alignedExit {q : ℕ} (exit : Fin q → Bool) (s : Fin (size q)) : Bool :=
  match codec q s with
  | .inl p => exit p
  | _ => false

@[simp] theorem exit_encode {q n : ℕ} (exit : Fin q → Bool) (s : Config q n) :
    atExit (alignedExit exit) (encode s)=atExit exit s := by
  rcases s with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp [encode,active,entry,atExit,alignedExit]

private theorem active_step {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (s : Stage q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (a : Fin c) :
    step (widen m) input (active s i j t) a =
      match action m s (readInput input i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next u b di dj =>
        match move di i,moveNat dj j with
        | some i',some j' => some (some (u,i',j',put t j b))
        | _,_ => some none := by
  simp only [step,widen,active,Equiv.apply_symm_apply]
  cases action m s (readInput input i) (t j) a <;> rfl

private theorem packet_internal {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (exit : Fin q → Bool) (s : Config q n) (a : Fin c) :
    let p := encode s
    let a₁ := step (widen m) input p a
    let a₂ := step (widen m) input a₁ a
    let a₃ := step (widen m) input a₂ a
    atExit (alignedExit exit) a₁=false ∧ atExit (alignedExit exit) a₂=false ∧
      atExit (alignedExit exit) a₃=false := by
  dsimp only
  rcases s with _ | (_ | ⟨s,i,j,t⟩)
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  let p₀ := active (entry s) i (2*j) (spread t)
  change atExit (alignedExit exit) (step (widen m) input p₀ a)=false ∧
    atExit (alignedExit exit) (step (widen m) input (step (widen m) input p₀ a) a)=false ∧
    atExit (alignedExit exit)
      (step (widen m) input (step (widen m) input (step (widen m) input p₀ a) a) a)=false
  have ht : step (widen m) input p₀ a =
      match m.action s (readInput input i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next s' z di dj =>
        match move di i with
        | none => some none
        | some i' => active (shadow s' z dj) i' (2*j+1) (put (spread t) (2*j) z) := by
    dsimp only [p₀]
    rw [active_step]
    simp only [action,entry,spread_first]
    cases m.action s (readInput input i) (t j) a with
    | accept => rfl
    | reject => rfl
    | next s b di dj => cases hi : move di i <;> simp [hi,moveNat,active]
  rw [ht]
  cases ha : m.action s (readInput input i) (t j) a with
  | accept => exact ⟨rfl,rfl,rfl⟩
  | reject => exact ⟨rfl,rfl,rfl⟩
  | next p b di dj =>
    cases hi : move di i with
    | none => simp [hi,step,atExit]
    | some i' =>
      simp only [hi]
      let t' := put (spread t) (2*j) b
      let t'' := put t' (2*j+1) (padding b)
      change atExit _ (active (shadow p b dj) i' (2*j+1) t')=false ∧ _ ∧ _
      have h₁ (d : Direction) :
          atExit (alignedExit exit) (active (shadow p b d) i' (2*j+1) t')=false := by
        simp [active,atExit,alignedExit,shadow]
      refine ⟨h₁ _,?_⟩
      have z : 2*j+1≠0 := by omega
      rw [active_step]
      cases dj with
      | right =>
        simp only [action,shadow,move,moveNat]
        change atExit _ (active (retreat p .right) i' (2*j+1+1) t'')=false ∧
          atExit _ (step (widen m) input (active (retreat p .right) i' (2*j+1+1) t'') a)=false
        rw [active_step]
        simp [action,retreat,realign,retreatMove,move,moveNat,active,alignedExit,atExit]
      | stay =>
        simp only [action,shadow,move,moveNat,if_neg z,Nat.add_sub_cancel]
        change atExit _ (active (retreat p .stay) i' (2*j) t'')=false ∧
          atExit _ (step (widen m) input (active (retreat p .stay) i' (2*j) t'') a)=false
        rw [active_step]
        simp [action,retreat,realign,retreatMove,move,moveNat,active,alignedExit,atExit]
      | left =>
        simp only [action,shadow,move,moveNat,if_neg z,Nat.add_sub_cancel]
        change atExit _ (active (retreat p .left) i' (2*j) t'')=false ∧
          atExit _ (step (widen m) input (active (retreat p .left) i' (2*j) t'') a)=false
        rw [active_step]
        by_cases h₀ : 2*j=0 <;> simp [action,retreat,realign,retreatMove,move,moveNat,active,alignedExit,atExit,h₀]

theorem FirstExit_widen {q c n : ℕ} {m : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {s t : Config q n} {as : List (Fin c)}
    (h : FirstExit m input exit s as t) :
    FirstExit (widen m) input (alignedExit exit) (encode s) (expand as) (encode t) := by
  induction h with
  | done he => exact .done (by simpa using he)
  | @more s a as t hs ht ih =>
    obtain ⟨h₁,h₂,h₃⟩ := packet_internal m input exit s a
    have h₀ : atExit (alignedExit exit) (encode s)=false := by simpa using hs
    have h₄ := four_steps m input s a a a a
    simp only [read_cons,read_nil] at h₄
    change FirstExit (widen m) input (alignedExit exit) (encode s) (a::a::a::a::expand as) (encode t)
    refine .more h₀ (.more h₁ (.more h₂ (.more h₃ ?_)))
    rw [h₄]
    exact ih

def exitN {q : ℕ} (exit : Fin q → Bool) : (r : ℕ) → Fin (sizeN r q) → Bool
  | 0 => exit
  | r+1 => alignedExit (exitN exit r)

theorem first_exit_widenN {q c n : ℕ} {m : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {s t : Config q n} {as : List (Fin c)}
    (h : FirstExit m input exit s as t) (r : ℕ) :
    FirstExit (widenN m r) input (exitN exit r) (encodeN s r) (expandN as r) (encodeN t r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact FirstExit_widen ih

end P11.Complexity.WorkTape.TwoTrack.RowStride
