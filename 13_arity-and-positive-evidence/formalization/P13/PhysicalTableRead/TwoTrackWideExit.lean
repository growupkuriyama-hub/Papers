import P13.PhysicalTableRead.TwoTrackWideBank

/-! A bank command can be called repeatedly, provided the caller
waits for the stable done state. Extract the actual first exit and
its trace bound together. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

theorem bounded_first_exit_of_completed {q c n k : ℕ} (m : Source q c) (input : Fin n → Bool)
    (exit : Fin q → Bool) (stable : ∀ s a, atExit exit s=true → step m input s a=s)
    (p : Config q n) (w : List (Fin c))
    (hw : atExit exit (read (step m input) p w)=true)
    (hs : BoundedTrace m input k p w) :
    ∃ v, v.length≤w.length ∧ FirstExit m input exit p v (read (step m input) p w) ∧
      BoundedTrace m input k p v := by
  induction w generalizing p with
  | nil => exact ⟨[],le_rfl,.done hw,hs⟩
  | cons a w ih =>
    cases hs with
    | cons hp hs =>
      cases he : atExit exit p with
      | true =>
        have hread (v : List (Fin c)) : read (step m input) p v=p := by
          induction v with
          | nil => rfl
          | cons a v ih => rw [read_cons,stable _ _ he,ih]
        rw [hread]
        exact ⟨[],Nat.zero_le _,.done he,.nil hp⟩
      | false =>
        rw [read_cons] at hw ⊢
        obtain ⟨v,hv,h₁,h₂⟩ := ih _ hw hs
        exact ⟨a::v,Nat.succ_le_succ hv,.more he h₁,.cons hp h₂⟩

namespace Wide

def doneFlag {C : ℕ} (p : Fin (size C)) : Option Bool :=
  match codec C p with
  | .inr (.inr (.inr (.inr f))) => some f
  | _ => none

def exit {C : ℕ} (p : Fin (size C)) : Bool := (doneFlag (C:=C) p).isSome

@[simp] theorem flag_done {C : ℕ} (f : Bool) :
    doneFlag ((codec C).symm (done f))=some f := by simp [doneFlag,done]

theorem step_done {C c n : ℕ} (mode : Register.Mode) (src dst : Fin C) (f g : Bool)
    (input : Fin n → Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (a : Fin c) :
    step (program mode src dst f) input (active (done g) i j t) a=active (done g) i j t :=
  local_same mode src dst f input i a (d:=.stay) rfl rfl

theorem exit_stable {C c n : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool)
    (input : Fin n → Bool) (p : Config (size C) n) (a : Fin c)
    (h : atExit (exit (C:=C)) p=true) :
    step (program mode src dst f) input p a=p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · cases h
  · cases h
  have hs : ∃ g, codec C s=done g := by
    change ((doneFlag (C:=C) s).isSome)=true at h
    unfold doneFlag at h
    cases hf : codec C s with
    | inl p => simp [hf] at h
    | inr q =>
      rcases q with p | (p | (g | g)) <;> simp [hf] at h
      exact ⟨g,rfl⟩
  obtain ⟨g,hg⟩ := hs
  have he : s=(codec C).symm (done g) := (Equiv.eq_symm_apply _).mpr hg
  subst s
  exact step_done mode src dst f g input i j t a

theorem bank_first_exit {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (f : Bool) (a : Fin c) (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=Counter.marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=Counter.marker) :
    let q := evaluate mode src dst f ws
    ∃ (trace : List (Fin c)) (u : ℕ → Symbol), trace.length≤4*(C*ws.length)+2 ∧
      FirstExit (program mode src dst f) input (exit (C:=C))
        (active (ready src f) i (b+1) t) trace (active (done q.1) i b u) ∧
      BoundedTrace (program mode src dst f) input (b+1+C*ws.length)
        (active (ready src f) i (b+1) t) trace ∧
      Rows u (b+1) q.2 ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨fuel,u,hf,hr,hu,ho⟩ := bank_replay mode src dst f a input i b t ws hl hw hm
  have he : atExit (exit (C:=C)) (read (step (program mode src dst f) input)
      (active (ready src f) i (b+1) t) (List.replicate fuel a))=true := by
    rw [hr.exec]
    simp [atExit,active,exit]
  obtain ⟨as,ha,ht,hs⟩ := bounded_first_exit_of_completed (program mode src dst f)
    input (exit (C:=C)) (exit_stable mode src dst f input) _ _ he hr.space
  rw [hr.exec] at ht
  rw [List.length_replicate] at ha
  exact ⟨as,u,ha.trans hf,ht,hs,hu,ho⟩

end Wide
end P11.Complexity.WorkTape.TwoTrack
