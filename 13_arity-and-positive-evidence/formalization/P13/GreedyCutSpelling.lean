import P13.GreedySafeCuts
import P13.AlignedSiteChange

/-! The literal decomposition after the greedy cuts: keep one
letter per cut, and every other piece is either short or outside
the safe ideal. No shortening is done in this pass. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T]

def ChunkOK (t : PosWord A →ₙ* T) (C : Tests T) (H : ℕ) (w : List A) : Prop :=
  w.length≤H ∨ ¬∃ e ∈ safeIdeal C, extendTyping t (FreeMonoid.ofList w)=(e : WithOne T)

theorem unchanged_factor_append (p : Parse G X) {l m r : ℕ} (hl : l≤m) (hr : m≤r) :
    (ParseChange.unchanged p l r).factor=
      (ParseChange.unchanged p l m).factor++(ParseChange.unchanged p m r).factor :=
  ParseChange.factor_append (ParseChange.unchanged p l m) (ParseChange.unchanged p m r) hl hr

theorem SafePrefix.before_last_ok (t : PosWord A →ₙ* T) (C : Tests T) {l r H : ℕ}
    (w : SafePrefix t C p H l r) (hr : r≤p.yield.length) :
    ChunkOK t C H (ParseChange.unchanged p l (w.atCut-1)).factor := by
  by_cases h : w.atCut-1-l≤H
  · left
    rw [ParseChange.unchanged_len p ((Nat.sub_le _ _).trans (w.fit.trans hr))]
    exact h
  · right
    have hl := w.long
    exact w.first (w.atCut-1) (by omega) (by omega)

theorem SafePrefixChain.literal_chunks {t : PosWord A →ₙ* T} {C : Tests T} {H l r : ℕ}
    (v : SafePrefixChain t C p H l r) (hr : r≤p.yield.length) :
    ∃ pieces : List (List A),
      pieces.flatten=(ParseChange.unchanged p l r).factor ∧
      pieces.length=2*v.count+1 ∧
      ∀ w∈pieces, ChunkOK t C (max H 1) w := by
  induction v with
  | @rem l r hl hStop =>
    refine ⟨[(ParseChange.unchanged p l r).factor],by simp,by simp [count],?_⟩
    intro w hw
    rw [List.mem_singleton.mp hw]
    by_cases h : r-l≤H
    · left
      exact (ParseChange.unchanged_len p hr).trans_le (h.trans (le_max_left _ _))
    · right
      exact fun hs => hStop ⟨r,le_rfl,by omega,hs⟩
  | @next l r w tail ih =>
    obtain ⟨ds,hFlat,hLen,hOK⟩ := ih hr
    let x := (ParseChange.unchanged p l (w.atCut-1)).factor
    let a := (ParseChange.unchanged p (w.atCut-1) w.atCut).factor
    let xa := x::a::ds
    have hl := w.long
    have hf := w.fit
    have hAA : a.length≤1 := by
      rw [ParseChange.unchanged_len p (hf.trans hr)]
      omega
    refine ⟨xa,?_,?_,?_⟩
    · simp only [xa,List.flatten_cons,hFlat]
      have h1 := unchanged_factor_append p (l:=l) (m:=w.atCut) (r:=r) (by omega) hf
      have h2 := unchanged_factor_append p (l:=l) (m:=w.atCut-1) (r:=w.atCut)
        (by omega) (Nat.sub_le _ _)
      rw [h1,h2]
      simp only [x,a,List.append_assoc]
    · simp only [xa,List.length_cons,hLen,count]
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with h | hy
      · subst y
        exact (w.before_last_ok t C hr).elim (fun s => Or.inl (s.trans (le_max_left _ _))) Or.inr
      · rcases List.mem_cons.mp hy with h | hy
        · subst y; exact Or.inl (hAA.trans (le_max_right _ _))
        · exact hOK _ hy

end P13.OneHole
