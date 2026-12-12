import P11.TwoTrackReturnOnly

/-! A first-return proof for a dispatcher which also preserves the
*actual* accepting boundary. The ordinary existential AcceptRun
theorem is insufficient to identify the tape seen by a later caller. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop

open P11.FixedTyping.LabelledGraph
open Outgoing (NoAccept noAccept_read)
open AcceptReturn (saved)

inductive BoundaryRun {K Q F c n : ℕ} (D : Driver K Q F c) (inp : Fin n → Bool)
    (k : ℕ) : Fin K → Config Q n → Config (K*Q) n → Prop
  | final {p s t w a} : FirstExit (D.cmd p) inp (D.exit p) s w t →
      BoundedTrace (D.cmd p) inp k s w → resume D inp p t a=.accept →
      BoundaryRun D inp k p s (mapConfig (pc p) t)
  | next {p s t w a q u z} : FirstExit (D.cmd p) inp (D.exit p) s w t →
      BoundedTrace (D.cmd p) inp k s w → resume D inp p t a=.regular q u →
      BoundaryRun D inp k q u z → BoundaryRun D inp k p s z

private theorem absorb_term {q c n : ℕ} (M : Source q c) (inp : Fin n → Bool)
    (w : List (Fin c)) (x : Config q n) (h : x=none ∨ x=some none) :
    read (step M inp) x w=x := by
  induction w with
  | nil => rfl
  | cons a w ih => rcases h with rfl | rfl <;> exact ih

theorem boundary_extract {K Q F c n k : ℕ} (D : Driver K Q F c) (inp : Fin n → Bool)
    (hno : ∀ p, NoAccept (D.cmd p)) (p : Fin K) (s : Config Q n) (w : List (Fin c))
    (a : Fin c) (z : Config (K*Q) n)
    (hs : BoundedTrace (program D) inp k (mapConfig (pc p) s) w)
    (hr : read (step (program D) inp) (mapConfig (pc p) s) w=z)
    (hz : z≠none) (ha : step (program D) inp z a=none) :
    BoundaryRun D inp k p s z := by
  induction w generalizing p s with
  | nil =>
    change mapConfig (pc p) s=z at hr
    subst z
    have hn : s≠none := fun h => hz (by simp [h,mapConfig])
    cases hx : atExit (D.exit p) s with
    | false =>
      rw [not_returned_step D inp p s a hx,mapConfig_none] at ha
      exact (noAccept_read (D.cmd p) (hno p) inp s [a] hn ha).elim
    | true =>
      rw [returned_step D inp p s a hx] at ha
      have he : resume D inp p s a=.accept := by
        cases hh : resume D inp p s a with
        | accept => rfl
        | reject => simp [hh,Result.lower] at ha
        | regular q u =>
          rw [hh,Result.lower,mapConfig_none] at ha
          rcases s with (_ | (_ | ⟨r,i,j,t⟩))
          · simp [atExit] at hx
          · simp [atExit] at hx
          · simp only [resume] at hh
            split at hh
            · contradiction
            · split at hh <;> try contradiction
              split at hh <;> simp_all
      exact .final (.done hx) (.nil (by simpa using hs.initial_head_le)) he
  | cons x w ih =>
    cases hs with
    | cons hhead hspace =>
      rw [read_cons] at hr
      have hk : head s≤k := by simpa using hhead
      cases hx : atExit (D.exit p) s with
      | false =>
        rw [not_returned_step D inp p s x hx] at hr hspace
        have h' := ih _ _ hspace hr
        cases h' with
        | final hf hb he => exact .final (.more hx hf) (.cons hk hb) he
        | next hf hb he htail => exact .next (.more hx hf) (.cons hk hb) he htail
      | true =>
        rw [returned_step D inp p s x hx] at hr hspace
        cases he : resume D inp p s x with
        | regular p' s' =>
          rw [he,Result.lower] at hr hspace
          exact .next (.done hx) (.nil hk) he (ih p' s' hspace hr)
        | accept =>
          rw [he,Result.lower,absorb_term _ _ _ none (.inl rfl)] at hr
          exact (hz hr.symm).elim
        | reject =>
          rw [he,Result.lower,absorb_term _ _ _ (some none) (.inr rfl)] at hr
          subst z
          cases ha

theorem BoundaryRun.replay {K Q F c n k : ℕ} {D : Driver K Q F c} {inp : Fin n → Bool}
    {p : Fin K} {s : Config Q n} {z : Config (K*Q) n}
    (h : BoundaryRun D inp k p s z) :
    ∃ w a, z≠none ∧ BoundedTrace (program D) inp k (mapConfig (pc p) s) w ∧
      read (step (program D) inp) (mapConfig (pc p) s) w=z ∧ step (program D) inp z a=none := by
  induction h with
  | @final p s t w a h hs he =>
    obtain ⟨hr,ht⟩ := lift_prefix D inp p h.before hs
    have hx := returned_step D inp p t a h.at_end
    rw [he] at hx
    refine ⟨w,a,?_,ht,hr,hx⟩
    intro hnone
    have ht' := (mapConfig_none _ _).mp hnone
    have hh := h.at_end
    simp [ht',atExit] at hh
  | @next p s t w a q u z h hs he _ ih =>
    obtain ⟨v,d,hz,hv,hr,hacc⟩ := ih
    obtain ⟨hx,ht⟩ := lift_prefix D inp p h.before hs
    have hx' := returned_step D inp p t a h.at_end
    rw [he] at hx'
    refine ⟨w++a::v,d,hz,ht.append ?_,?_,hacc⟩
    · rw [hx]
      apply BoundedTrace.cons
      · rw [←hx]; exact last_head ht
      · rw [hx']; exact hv
    · rw [read_append,hx,read_cons,hx']; exact hr

private theorem prefix_bound {q c n k : ℕ} {M : Source q c} {inp : Fin n → Bool}
    (s : Config q n) (w v : List (Fin c)) (h : BoundedTrace M inp k s (w++v)) :
    BoundedTrace M inp k s w := by
  induction w generalizing s with
  | nil => exact .nil h.initial_head_le
  | cons a w ih => cases h with | cons hp hb => exact .cons hp (ih _ hb)

theorem returned_boundary_iff {K Q F c n k : ℕ} (D : Driver K Q F c) (inp : Fin n → Bool)
    (hno : ∀ p, NoAccept (D.cmd p)) (p : Fin K) (s : Config Q n) (hn : s≠none)
    (y : Config (K*Q+1) n) :
    (∃ w, FirstExit (AcceptReturn.program (program D)) inp AcceptReturn.exit
        (mapConfig leftPC (mapConfig (pc p) s)) w y ∧
      BoundedTrace (AcceptReturn.program (program D)) inp k (mapConfig leftPC (mapConfig (pc p) s)) w) ↔
      ∃ z, BoundaryRun D inp k p s z ∧ y=saved z := by
  constructor
  · rintro ⟨w,h,hs⟩
    obtain ⟨v,a,z,rfl,rfl,hr,hz,he,hb⟩ :=
      AcceptReturn.to_acceptance (program D) inp _ _ w (fun h => hn ((mapConfig_none _ _).mp h)) h hs
    exact ⟨z,boundary_extract D inp hno p s v a z (prefix_bound _ v [a] hb) hr hz he,rfl⟩
  · rintro ⟨z,h,rfl⟩
    obtain ⟨v,a,hz,hs,hr,ha⟩ := h.replay
    obtain ⟨h₁,h₂⟩ := AcceptReturn.at_accepting_boundary (program D) inp _ z v a hr hz ha hs
    exact ⟨v++[a],h₁,h₂⟩

theorem pad_preserves_no_accept {q r c : ℕ} (M : Source q c) (h : q≤r)
    (hm : NoAccept M) : NoAccept (pad h M) := by
  intro p i t a
  simp only [pad]
  split
  · rename_i hp
    have hh := hm ⟨p.val,hp⟩ i t a
    cases he : M.action ⟨p.val,hp⟩ i t a <;> simp [he,mapOp] at hh ⊢
  · simp

/-- A bank invariant at dispatcher entries suffices to recover
the output invariant of the real last return, not merely an
unrelated accepting path with the same input. -/
theorem BoundaryRun.invariant {K Q F c n k : ℕ} {D : Driver K Q F c} {inp : Fin n → Bool}
    (I : Fin K → Config Q n → Prop) (O : Config (K*Q) n → Prop)
    (keep : ∀ {p s t w a q u},
      I p s → FirstExit (D.cmd p) inp (D.exit p) s w t → BoundedTrace (D.cmd p) inp k s w →
      resume D inp p t a=.regular q u → I q u)
    (last : ∀ {p s t w a},
      I p s → FirstExit (D.cmd p) inp (D.exit p) s w t → BoundedTrace (D.cmd p) inp k s w →
      resume D inp p t a=.accept → O (mapConfig (pc p) t))
    {p : Fin K} {s : Config Q n} {z : Config (K*Q) n}
    (h : BoundaryRun D inp k p s z) (hi : I p s) : O z := by
  induction h with
  | final hr hs ha => exact last hi hr hs ha
  | next hr hs ha _ ih => exact ih (keep hi hr hs ha)

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
