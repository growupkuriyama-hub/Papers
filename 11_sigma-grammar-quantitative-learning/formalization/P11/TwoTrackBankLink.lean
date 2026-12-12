import P11.TwoTrackLengthLink
import P11.TwoTrackRowExit

/-! Exact bounded caller semantics for the fixed multi-column bank.
In particular, a nested row compiler cannot create a new accepting
execution or hand over a partial row. -/
namespace P11.Complexity.WorkTape.TwoTrack.RowStride

open P11.FixedTyping.LabelledGraph

private def ChoiceBlind {q c : ℕ} (m : Source q c) : Prop :=
  ∀ s x t a b, m.action s x t a=m.action s x t b

private theorem blind_widen {q c : ℕ} {m : Source q c} (h : ChoiceBlind m) :
    ChoiceBlind (widen m) := by
  intro s x t a b
  change action m (codec q s) x t a=action m (codec q s) x t b
  cases hs : codec q s with
  | inl s => simp [action,h s x t a b]
  | inr s => rcases s with p | (p | p) <;> rfl

private def NeverAcceptOp {q c : ℕ} (m : Source q c) : Prop :=
  ∀ s x t a, m.action s x t a≠.accept

private theorem never_widen {q c : ℕ} {m : Source q c} (h : NeverAcceptOp m) :
    NeverAcceptOp (widen m) := by
  intro s x t a he
  change action m (codec q s) x t a=.accept at he
  cases hs : codec q s with
  | inl p =>
    cases hm : m.action p x t a with
    | accept => exact h p x t a hm
    | reject => simp [action,hs,hm] at he
    | next p z di dj => simp [action,hs,hm] at he
  | inr c =>
    rcases c with p | (p | p) <;> simp [action,hs] at he

private theorem blindN {q c : ℕ} {m : Source q c} (h : ChoiceBlind m) (r : ℕ) :
    ChoiceBlind (widenN m r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact blind_widen ih

private theorem neverN {q c : ℕ} {m : Source q c} (h : NeverAcceptOp m) (r : ℕ) :
    NeverAcceptOp (widenN m r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact never_widen ih

private theorem step_choice {q c n : ℕ} {m : Source q c} (h : ChoiceBlind m)
    (input : Fin n → Bool) (p : Config q n) (a b : Fin c) :
    step m input p a=step m input p b := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,h s (readInput input i) (t j) a b]

private theorem exit_unique {q c n : ℕ} {m : Source q c} (hm : ChoiceBlind m)
    {input : Fin n → Bool} {exit : Fin q → Bool} {p u v : Config q n}
    {as bs : List (Fin c)} (ha : FirstExit m input exit p as u)
    (hb : FirstExit m input exit p bs v) : u=v := by
  induction ha generalizing bs v with
  | done he =>
    cases hb with
    | done => rfl
    | more hf _ => rw [he] at hf; contradiction
  | @more p a as u he _ ih =>
    cases hb with
    | done hf => rw [he] at hf; contradiction
    | @more _ b _ _ _ ht =>
      rw [step_choice hm input p b a] at ht
      exact ih ht

private theorem never_step {q c n : ℕ} {m : Source q c} (h : NeverAcceptOp m)
    (input : Fin n → Bool) (p : Config q n) (a : Fin c) (hp : p≠none) :
    step m input p a≠none := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · exact (hp rfl).elim
  · simp [step]
  simp only [step]
  cases hc : m.action s (readInput input i) (t j) a with
  | accept => exact (h s (readInput input i) (t j) a hc).elim
  | reject => simp
  | next v b di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]

private theorem never_read {q c n : ℕ} {m : Source q c} (h : NeverAcceptOp m)
    (input : Fin n → Bool) (p : Config q n) (as : List (Fin c)) (hp : p≠none) :
    read (step m input) p as≠none := by
  induction as generalizing p with
  | nil => exact hp
  | cons a as ih => exact ih _ (never_step h input p a hp)

def withBank {q c : ℕ} (m : Source q c) (r : ℕ) : Source (sizeN r 7+q) c :=
  link (widenN (Length.promote c) r) m (exitN Length.done r) (fun _ => m.initial)

private theorem handoff_config {q c n : ℕ} (m : Source q c) (r : ℕ) (i : Fin (n+2)) (t : ℕ → Symbol) :
    resumeConfig (fun _ => m.initial) (encodeN (Length.live 6 i 0 t) r)=
      some (some (m.initial,i,0,spreadN t r)) := by
  have h : ∃ s, encodeN (Length.live 6 i 0 t) r=some (some (s,i,0,spreadN t r)) := by
    induction r with
    | zero => exact ⟨(6 : Fin 7),rfl⟩
    | succ r ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨(codec (sizeN r 7)).symm (entry s),?_⟩
      rw [encodeN,hs]
      rfl
  obtain ⟨s,hs⟩ := h
  rw [hs]
  rfl

/-- An initializer plus any caller accepts with the supplied physical
space iff that caller accepts starting on the correct bank. All
initializer choices are ignored, and no acceptance is possible until
the aligned first exit. -/
theorem with_bank_accepts_iff {q c n k : ℕ} (m : Source q c) (a : Fin c)
    (input : Fin n → Bool) (r : ℕ) (hk : maxIndex (Length.width n+1) r≤k) :
    ∃ (u : ℕ → Symbol) (w : List Bool), u 0=Counter.marker ∧ Length.EndFrame u 1 w ∧
      Counter.value w=n ∧ w.length=Length.width n ∧
      let p : Config q n := some (some (m.initial,(⟨n+1,by omega⟩ : Fin (n+2)),0,spreadN u r))
      Accepts (compile (withBank m r)) input (2*k+1) ↔
        ∃ as, BoundedTrace m input k p as ∧ read (step m input) p as=none := by
  obtain ⟨z,u,w,_,he,hs,hl,hf,hv,hw⟩ := Length.promote_first_exit input a
  have he' := first_exit_widenN he r
  have hs' := bounded_expandN hs r
  rw [encodeN_initial] at he' hs'
  have hb : ChoiceBlind (Length.promote c) := fun _ _ _ _ _ => rfl
  have hn : NeverAcceptOp (Length.promote c) := Length.promote_no_accept
  refine ⟨u,w,hl,hf,hv,hw,?_⟩
  dsimp only
  rw [withBank,link_bounded_accepts_cases]
  constructor
  · rintro (⟨v,h,_⟩ | ⟨t,x,_,y,he'',_,hy,hr⟩)
    · exact (never_read (neverN hn r) input _ v (by simp [initial]) h.replay).elim
    · rw [exit_unique (blindN hb r) he'' he',handoff_config] at hy hr
      exact ⟨y,hy,hr⟩
  · rintro ⟨as,hs₀,hr₀⟩
    refine Or.inr ⟨_,expandN z r,a,as,he',hs'.mono hk,?_,?_⟩
    · rw [handoff_config]; exact hs₀
    · rw [handoff_config]; exact hr₀

end P11.Complexity.WorkTape.TwoTrack.RowStride
