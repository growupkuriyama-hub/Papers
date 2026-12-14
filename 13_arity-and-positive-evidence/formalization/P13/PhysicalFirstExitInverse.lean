import P13.PhysicalFirstExitLink

/-! Recover each called program's actual return from a linked trace.
No determinism or well-formed input is needed for the decomposition. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack

theorem right_first_exit_inv {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (f : Fin q→Bool) (g : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p : Config r n} {v : Config (q+r) n} {as : List (Fin c)}
    (h : FirstExit (link M N f resume) x (secondExit g) (mapConfig rightPC p) as v) :
    ∃ u, v=mapConfig rightPC u ∧ FirstExit N x g p as u := by
  induction as generalizing p with
  | nil =>
    cases h with
    | done he => exact ⟨p,rfl,.done (by simpa only [exit_right_exact] using he)⟩
  | cons a as ih =>
    cases h with
    | more hf he =>
      rw [link_second_step] at he
      obtain ⟨u,rfl,hu⟩ := ih he
      exact ⟨u,rfl,.more (by simpa only [exit_right_exact] using hf) hu⟩

theorem linked_first_exit_inv {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (f : Fin q→Bool) (g : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p : Config q n} {v : Config (q+r) n} {as : List (Fin c)}
    (h : FirstExit (link M N f resume) x (secondExit g) (mapConfig leftPC p) as v) :
    ∃ (s : Config q n) (u : Config r n) (as₁ : List (Fin c)) (a : Fin c) (as₂ : List (Fin c)), as=as₁++a::as₂ ∧ v=mapConfig rightPC u ∧
      FirstExit M x f p as₁ s ∧ FirstExit N x g (resumeConfig resume s) as₂ u := by
  induction as generalizing p with
  | nil =>
    cases h with
    | done he => rw [exit_left_false] at he; cases he
  | cons a as ih =>
    cases h with
    | more _ he =>
      cases hp : atExit f p with
      | false =>
        rw [link_first_step M N f resume x p a hp] at he
        obtain ⟨s,u,as₁,b,as₂,hr,rfl,h₁,h₂⟩ := ih he
        exact ⟨s,u,a::as₁,b,as₂,by rw [hr]; rfl,rfl,.more hp h₁,h₂⟩
      | true =>
        rw [link_switch M N f resume x p a hp] at he
        obtain ⟨u,rfl,hR⟩ := right_first_exit_inv M N f g resume x he
        exact ⟨p,u,[],a,as,rfl,rfl,.done hp,hR⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
