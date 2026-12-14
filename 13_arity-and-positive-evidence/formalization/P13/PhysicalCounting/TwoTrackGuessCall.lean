import P13.PhysicalCounting.TwoTrackGuess
import P13.PhysicalTableRead.TwoTrackBoundedLink

/-! An arbitrary nondeterministic caller can continue after a guess.
The converse handles every binary choice word through packet
extraction, not only the padded witness used in constructive replay. -/
namespace P11.Complexity.WorkTape.TwoTrack.Guess

open P11.FixedTyping.LabelledGraph
open Counter (marker)
open Wide (Row Rows)

private theorem rows_same {C : ℕ} {t u : ℕ → Symbol} {j : ℕ} {ws : List (Row C)}
    (ht : Rows t j ws) (hu : Rows u j ws) (p : ℕ) (h₁ : j≤p)
    (h₂ : p<j+C*ws.length) : t p=u p := by
  induction ht with
  | nil => simp at h₂; omega
  | @cons j w ws hw hs ih =>
    cases hu with
    | cons hw' hs' =>
      simp only [List.length_cons,Nat.mul_succ] at h₂
      by_cases h : p<j+C
      · let col : Fin C := ⟨p-j,by omega⟩
        have he : j+col.val=p := by dsimp [col]; omega
        rw [←he,hw col,hw' col]
      · exact ih hs' (by omega) (by omega)

theorem bank_unique {C : ℕ} {t r u : ℕ → Symbol} {b : ℕ} {ws : List (Row C)}
    (ht : Rows t (b+1) ws) (hu : Rows u (b+1) ws)
    (ht' : ∀ p, p≤b ∨ b+C*ws.length<p → t p=r p)
    (hu' : ∀ p, p≤b ∨ b+C*ws.length<p → u p=r p) : t=u := by
  funext p
  by_cases h : p≤b ∨ b+C*ws.length<p
  · exact (ht' p h).trans (hu' p h).symm
  · exact rows_same ht hu p (by omega) (by omega)

def MayAccept {q n : ℕ} (M : Source q 2) (input : Fin n → Bool) (k : ℕ) (p : Config q n) : Prop :=
  ∃ w, BoundedTrace M input k p w ∧ read (step M input) p w=none

theorem compiled_guess_call_iff {C q n k : ℕ} (dst : Fin C) (N : Source q 2) (pc : Fin q)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) :
    let L := compile (link (program dst) N (exit (C:=C)) (fun _ => pc))
    let p := encode (mapConfig leftPC (active (ready dst) i (b+1) t))
    (∃ w, Within L input (2*k+1) p w ∧ read (unboundedStep L input) p w=none) ↔
    ∃ (a : ℕ → Fin 2) (u : ℕ → Symbol), Rows u (b+1) (fill dst a 0 ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) ∧
      MayAccept N input k (some (some (pc,i,b,u))) := by
  dsimp only
  rw [bounded_compile_from_iff,link_virtual_bounded_accepts_cases]
  constructor
  · rintro (⟨z,hz,_⟩ | ⟨p,z,_,w,hz,_,hb,hr⟩)
    · exact (never_accepts dst input _ (by simp [active]) z hz.replay).elim
    · obtain ⟨u,_,rfl,hu,_,ho⟩ := exact_first_exit dst input i b t ws hl hw hm hz
      exact ⟨_,u,hu,ho,w,hb,hr⟩
  · rintro ⟨a,u,hu,ho,w,hb,hr⟩
    obtain ⟨v,h,hs,hv,hout⟩ := first_exit_for_stream dst input i b t ws hl hw hm a
    have hl' : b+C*(fill dst a 0 ws).length=b+C*ws.length := by rw [fill_length]
    have e := bank_unique hu hv (by simpa only [hl'] using ho) (by simpa only [hl'] using hout)
    subst v
    exact Or.inr ⟨_,_,0,w,h,hs.mono hk,hb,hr⟩

end P11.Complexity.WorkTape.TwoTrack.Guess
