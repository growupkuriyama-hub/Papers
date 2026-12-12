import P11.TwoTrackWalkControls
import P11.TwoTrackCommandRefinement

/-! Inversion of the concrete three-site walk dispatcher. The
arithmetic sites are deterministic; the advance site is not.
Every successful controller transition crosses a real first exit. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open CommandLoop
open Counter (marker value)
open Wide (Rows Row column)

def SiteAccepts {n : ℕ} (input : Fin n → Bool) (k : ℕ) (p : Fin 3) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) : Prop :=
  AcceptRun walkDriver input k p (some (some ((walkDriver.cmd p).initial,i,b+1,t)))

def siteStart {n : ℕ} (p : Fin 3) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config walkControlSize n :=
  some (some ((walkDriver.cmd p).initial,i,b+1,t))

def Continues {n : ℕ} (inp : Fin n → Bool) (k : ℕ) : Result 3 walkControlSize n → Prop
  | .accept => True
  | .reject => False
  | .regular q u => AcceptRun walkDriver inp k q u

theorem site_after_iff {n k : ℕ} (inp : Fin n → Bool) (p : Fin 3) (x : Config walkControlSize n)
    (hno : ∀ w, BeforeExit (walkDriver.cmd p) inp (walkDriver.exit p) x w none → False) :
    AcceptRun walkDriver inp k p x ↔
      ∃ y w a, FirstExit (walkDriver.cmd p) inp (walkDriver.exit p) x w y ∧
        BoundedTrace (walkDriver.cmd p) inp k x w ∧ Continues inp k (resume walkDriver inp p y a) := by
  constructor
  · intro h
    cases h with
    | direct hd _ => exact (hno _ hd).elim
    | final hr hs he => exact ⟨_,_,_,hr,hs,by rw [he]; trivial⟩
    | next hr hs he hy => exact ⟨_,_,_,hr,hs,by rw [he]; exact hy⟩
  · rintro ⟨y,w,a,hr,hs,h⟩
    cases he : resume walkDriver inp p y a with
    | reject => rw [he] at h; exact h.elim
    | accept => exact .final hr hs he
    | regular q u => rw [he] at h; exact .next hr hs he h

private theorem arithBlind {n : ℕ} (inp : Fin n → Bool) (p : Fin 3)
    (op : Wide.Command C) (he : walkBlock p=arithmeticBlock op)
    (s : Config walkControlSize n) (a d : Fin 2) :
    step (walkDriver.cmd p) inp s a=step (walkDriver.cmd p) inp s d := by
  rcases s with _ | (_ | ⟨q,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,walkDriver,blocks,pad]
  by_cases hh : q.val<(walkBlock p).controls
  · simp only [dif_pos hh]
    have h (B : Block 2 2) (hB : B=arithmeticBlock op) (s : Fin B.controls) :
        B.source.action s (readInput inp i) (t j) a=B.source.action s (readInput inp i) (t j) d := by
      subst B
      rfl
    rw [h (walkBlock p) he ⟨q.val,hh⟩]
  · simp only [dif_neg hh]

def arithReturn {n : ℕ} (p : Fin 3) (op : Wide.Command C) (he : walkBlock p=arithmeticBlock op)
    (f : Bool) (i : Fin (n+2)) (b : ℕ) (u : ℕ → Symbol) : Config walkControlSize n :=
  mapConfig (Fin.castLE (fits_walkBlock p))
    (he.symm ▸ (Wide.active (Wide.done (C:=C) f) i b u : Config (arithmeticBlock op).controls n))

theorem arith_padded_first {n k : ℕ} (inp : Fin n → Bool) (p : Fin 3) (op : Wide.Command C)
    (he : walkBlock p=arithmeticBlock op) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) (hk : b+1+C*ws.length≤k) :
    ∃ u w, w.length≤4*(C*ws.length)+2 ∧
      FirstExit (walkDriver.cmd p) inp (walkDriver.exit p) (siteStart p i b t) w
        (arithReturn p op he (op.effect ws).1 i b u) ∧
      BoundedTrace (walkDriver.cmd p) inp k (siteStart p i b t) w ∧
      Rows u (b+1) (op.effect ws).2 ∧ (∀ c, c≤b ∨ b+C*ws.length<c → u c=t c) := by
  obtain ⟨w,u,hcost,hf,hs,hu,hf'⟩ := Wide.bank_first_exit op.mode op.src op.dst op.flag
    (0 : Fin 2) inp i b t ws hl hw hm
  let start : Config (walkBlock p).controls n :=
    some (some ((walkBlock p).source.initial,i,b+1,t))
  let out : Config (walkBlock p).controls n :=
    he.symm ▸ (Wide.active (Wide.done (op.effect ws).1) i b u : Config (arithmeticBlock op).controls n)
  have hlift (B : Block 2 2) (hB : B=arithmeticBlock op) :
      FirstExit B.source inp B.exit (some (some (B.source.initial,i,b+1,t))) w
        (hB.symm ▸ (Wide.active (Wide.done (op.effect ws).1) i b u :
          Config (arithmeticBlock op).controls n)) ∧
      BoundedTrace B.source inp k (some (some (B.source.initial,i,b+1,t))) w := by
    subst B
    exact ⟨by simpa only [arithmeticBlock_exit] using hf,hs.mono hk⟩
  have hh := hlift (walkBlock p) he
  obtain ⟨h,hsp⟩ := (padded_block_returns walkBlock fits_walkBlock 0 p walkBranch inp start out w).mpr hh
  exact ⟨u,w,hcost,h,hsp,hu,hf'⟩

theorem arith_site_iff {n k : ℕ} (inp : Fin n → Bool) (p : Fin 3) (op : Wide.Command C)
    (he : walkBlock p=arithmeticBlock op) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) (hk : b+1+C*ws.length≤k) :
    ∃ u, Rows u (b+1) (op.effect ws).2 ∧ (∀ c, c≤b ∨ b+C*ws.length<c → u c=t c) ∧
      (SiteAccepts inp k p i b t ↔ ∃ a,
        Continues inp k (resume walkDriver inp p (arithReturn p op he (op.effect ws).1 i b u) a)) := by
  obtain ⟨u,w,_,hr,hs,hu,hf⟩ := arith_padded_first inp p op he i b t ws hl hw hm hk
  refine ⟨u,hu,hf,?_⟩
  change AcceptRun walkDriver inp k p (siteStart p i b t) ↔ _
  rw [site_after_iff inp p _ (fun w h => hr.before_not_accepted (arithBlind inp p op he) h rfl)]
  constructor
  · rintro ⟨y,z,a,hy,_,hf⟩
    rw [hy.same_result (arithBlind inp p op he) hr] at hf
    exact ⟨a,hf⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,w,a,hr,hs,ha⟩


@[simp] theorem decBlock : walkBlock 0=arithmeticBlock decrement := rfl
@[simp] theorem advBlock : walkBlock 1=advanceBlock := rfl
@[simp] theorem cmpBlock : walkBlock 2=arithmeticBlock compareTarget := rfl

theorem dec_handoff {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    Continues inp k (resume walkDriver inp 0 (arithReturn 0 decrement decBlock f i b t) a) ↔
      SiteAccepts inp k (if f then 2 else 1) i b t := by
  cases f <;> simp [arithReturn,walkDriver,blocks,resume,advanceBlock,arithmeticBlock,Wide.active,
    mapConfig,walkBranch,move,moveNat,Continues,SiteAccepts,flagLabel]

theorem cmp_handoff {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    Continues inp k (resume walkDriver inp 2 (arithReturn 2 compareTarget cmpBlock f i b t) a) ↔ f=false := by
  cases f <;> simp [arithReturn,walkDriver,blocks,resume,arithmeticBlock,Wide.active,
    mapConfig,walkBranch,Continues,flagLabel]

theorem advanceBlock_exit : advanceBlock.exit=advanceExit := by
  funext p
  cases h : advanceExit p <;> simp [Block.exit,advanceBlock,h]

def advPadded {n : ℕ} (s : Config advanceSize n) : Config walkControlSize n :=
  mapConfig (Fin.castLE (show advanceSize≤walkControlSize from by decide)) s

theorem adv_handoff {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    Continues inp k (resume walkDriver inp 1 (advPadded (mapConfig rightPC (commitReturn f i b t))) a) ↔
      SiteAccepts inp k 0 i b t := by
  simp [advPadded,walkDriver,blocks,resume,advanceBlock,commitReturn,Wide.active,mapConfig,rightPC,
    advanceExit,finalExit,Wide.exit,walkBranch,move,moveNat,Continues,SiteAccepts]

private def NoAccept {q c : ℕ} (M : Source q c) : Prop := ∀ p i t a, M.action p i t a≠.accept

private theorem map_not_accept {q r : ℕ} (f : Fin q → Fin r) (op : Op q) (h : op≠.accept) :
    mapOp f op≠.accept := by cases op <;> simp [mapOp] at h ⊢

private theorem link_noAccept {q r c : ℕ} {M : Source q c} {N : Source r c}
    (hM : NoAccept M) (hN : NoAccept N) (e : Fin q → Bool) (f : Fin q → Fin r) :
    NoAccept (link M N e f) := by
  intro p i t a
  simp only [link]
  split
  · rename_i s _
    by_cases he : e s=true
    · simp [he]
    · simpa only [if_neg he] using map_not_accept leftPC _ (hM s i t a)
  · exact map_not_accept rightPC _ (hN _ i t a)

private theorem return_noAccept {q c : ℕ} (M : Source q c) : NoAccept (AcceptReturn.program M) := by
  intro p i t a
  simp only [AcceptReturn.program]
  split
  · rename_i s _
    cases hx : M.action s i t a <;> simp [mapOp,hx]
  · simp

private theorem advance_noAccept : NoAccept advance := by
  have h₁ : NoAccept Guess.enterRows := by
    intro p i t a
    simp only [Guess.enterRows]
    split <;> simp
  have h₂ : NoAccept writeCurrent := by
    intro p i t a
    simp only [writeCurrent,Wide.program]
    split <;> simp
  exact link_noAccept (return_noAccept _) (link_noAccept h₁ h₂ Guess.enterExit
    (fun _ => writeCurrent.initial)) edgeReturnBlock.exit (fun _ => commit.initial)

private theorem noAccept_read {q c n : ℕ} (M : Source q c) (hM : NoAccept M) (input : Fin n → Bool)
    (s : Config q n) (w : List (Fin c)) (hn : s≠none) :
    read (step M input) s w≠none := by
  induction w generalizing s with
  | nil => exact hn
  | cons a w ih =>
    apply ih
    rcases s with _ | (_ | ⟨p,i,j,t⟩)
    · contradiction
    · simp [step]
    have he := hM p (readInput input i) (t j) a
    simp only [step]
    cases hc : M.action p (readInput input i) (t j) a with
    | accept => exact (he hc).elim
    | reject => simp
    | next u b di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]

/-- At the nondeterministic advance site, accepting continuations
must pass through a permitted physical first return. -/
theorem adv_site_iff {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    SiteAccepts inp k 1 i b t ↔ ∃ u w a,
      FirstExit advance inp advanceExit (advanceStart i b t) w u ∧
      BoundedTrace advance inp k (advanceStart i b t) w ∧
      Continues inp k (resume walkDriver inp 1 (advPadded u) a) := by
  have hq : (walkDriver.cmd (1 : Fin 3))=pad (fits_walkBlock 1) (walkBlock 1).source := rfl
  have he : walkDriver.exit (1 : Fin 3)=padExit (walkBlock 1).exit := by
    funext p
    exact pad_returned_isSome (walkBlock 1).returned p
  have hs : siteStart 1 i b t=mapConfig (Fin.castLE (fits_walkBlock 1)) (advanceStart i b t) := rfl
  have hs' : ∀ w, BeforeExit (walkDriver.cmd 1) inp (walkDriver.exit 1) (siteStart 1 i b t) w none → False := by
    intro w hf
    have hr := hf.replay
    rw [hq,hs,pad_replay,mapConfig_none] at hr
    exact noAccept_read advance advance_noAccept inp _ w (by simp [advanceStart,mapConfig,entry]) hr
  change AcceptRun walkDriver inp k 1 (siteStart 1 i b t) ↔ _
  rw [site_after_iff inp 1 _ hs']
  constructor
  · rintro ⟨u,w,a,h,hb,hc⟩
    rw [hq,he,hs] at h
    obtain ⟨v,rfl,hv⟩ := pad_first_inverse (fits_walkBlock 1) (walkBlock 1).source inp (walkBlock 1).exit
      _ _ _ h
    rw [hq,hs,pad_bounded_iff] at hb
    exact ⟨v,w,a,by simpa only [advBlock,advanceBlock_exit] using hv,hb,hc⟩
  · rintro ⟨u,w,a,h,hb,hc⟩
    refine ⟨advPadded u,w,a,?_,?_,hc⟩
    · rw [hq,he,hs]
      apply pad_first
      simpa only [advBlock,advanceBlock_exit] using h
    · rw [hq,hs,pad_bounded_iff]
      exact hb

end P11.Complexity.WorkTape.TwoTrack.Outgoing
