import P11.TwoTrackSurveyIncrement

/-! The physical ordinal survey (count-only version). Each ordinal is
visited once; a branch either skips it or obtains a successful walk
before adding one. The final compare reads the expected total from
the caller's bank. The test flag used by rounds is a separate stage. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing
open CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Machine
open Counter (marker value)
open Wide (Row Rows column)

abbrev scanControlSize := Wide.size slots+includeSize
def compareCount : Wide.Command slots := ⟨.compare,countSlot,priorSlot,false⟩

def includeBlock : Block 2 2 where
  controls := includeSize
  source := includeVertex
  returned p := if includeExit p then some 0 else none

def scanBlock (p : Fin 3) : Block 2 2 :=
  if p=0 then arithmeticBlock decrementIndex else if p=1 then includeBlock else arithmeticBlock compareCount

theorem scanFits (p : Fin 3) : (scanBlock p).controls≤scanControlSize := by
  unfold scanBlock
  split
  · decide
  · split <;> decide

def scanBranch (p : Fin 3) (f : Fin 2) (_ : InputSymbol) (_ : Symbol) (a : Fin 2) : Jump 3 :=
  if p=0 then .next (if f=1 then 2 else if a=0 then 0 else 1) .stay .right
  else if p=1 then .next 0 .stay .right
  else if f=0 then .accept else .reject

def scanDriver : Driver 3 scanControlSize 2 2 := blocks scanBlock scanFits 0 scanBranch

def scanStart {n : ℕ} (p : Fin 3) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config scanControlSize n :=
  some (some ((scanDriver.cmd p).initial,i,2*(b+1),t))

def AtSite {n : ℕ} (input : Fin n → Bool) (k : ℕ) (p : Fin 3)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Prop :=
  AcceptRun scanDriver input k p (scanStart p i b t)

def After {n : ℕ} (input : Fin n → Bool) (k : ℕ) : Result 3 scanControlSize n → Prop
  | .accept => True
  | .reject => False
  | .regular q u => AcceptRun scanDriver input k q u

private theorem after_iff {n k : ℕ} (inp : Fin n → Bool) (p : Fin 3) (x : Config scanControlSize n)
    (hno : ∀ w, BeforeExit (scanDriver.cmd p) inp (scanDriver.exit p) x w none → False) :
    AcceptRun scanDriver inp k p x ↔
      ∃ y w a, FirstExit (scanDriver.cmd p) inp (scanDriver.exit p) x w y ∧
        BoundedTrace (scanDriver.cmd p) inp k x w ∧ After inp k (resume scanDriver inp p y a) := by
  constructor
  · intro h
    cases h with
    | direct hd _ => exact (hno _ hd).elim
    | final hr hs he => exact ⟨_,_,_,hr,hs,by rw [he]; trivial⟩
    | next hr hs he hy => exact ⟨_,_,_,hr,hs,by rw [he]; exact hy⟩
  · rintro ⟨y,w,a,hr,hs,h⟩
    cases he : resume scanDriver inp p y a with
    | reject => rw [he] at h; exact h.elim
    | accept => exact .final hr hs he
    | regular q u => rw [he] at h; exact .next hr hs he h

private theorem bounds {N b W : ℕ} (B : Bank N b W) :
    (2*b+1)+1=2*(b+1) ∧ (2*b+1)+1+slots*B.rows.length=2*(b+1+C*W) := by
  refine ⟨by omega,?_⟩
  rw [B.width]
  change (2*b+1)+1+(2*C)*W=2*(b+1+C*W)
  ring

@[simp] theorem scanDecBlock : scanBlock 0=arithmeticBlock decrementIndex := rfl
@[simp] theorem scanCmpBlock : scanBlock 2=arithmeticBlock compareCount := rfl
@[simp] theorem scanInclBlock : scanBlock 1=includeBlock := rfl

def arithResult {n : ℕ} (p : Fin 3) (op : Wide.Command slots) (he : scanBlock p=arithmeticBlock op)
    (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config scanControlSize n :=
  mapConfig (Fin.castLE (scanFits p)) (he.symm ▸
    (Wide.active (Wide.done (C:=slots) f) i (2*b+1) t : Config (arithmeticBlock op).controls n))

private theorem arith_blind {n : ℕ} (inp : Fin n → Bool) (p : Fin 3) (op : Wide.Command slots)
    (he : scanBlock p=arithmeticBlock op) (s : Config scanControlSize n) (a d : Fin 2) :
    step (scanDriver.cmd p) inp s a=step (scanDriver.cmd p) inp s d := by
  rcases s with _ | (_ | ⟨q,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,scanDriver,blocks,pad]
  by_cases hh : q.val<(scanBlock p).controls
  · simp only [dif_pos hh]
    have h (B : Block 2 2) (hB : B=arithmeticBlock op) (s : Fin B.controls) :
        B.source.action s (readInput inp i) (t j) a=B.source.action s (readInput inp i) (t j) d := by
      subst B
      rfl
    rw [h (scanBlock p) he ⟨q.val,hh⟩]
  · simp only [dif_neg hh]

theorem scan_arith {n N b W k : ℕ} (inp : Fin n → Bool) (p : Fin 3) (op : Wide.Command slots)
    (he : scanBlock p=arithmeticBlock op) (i : Fin (n+2)) (B : Bank N b W)
    (hk : 2*(b+1+C*W)≤k) (hz : ev zero≠op.dst) (hd : ev dim≠op.dst) :
    ∃ V : Bank N b W, V.rows=(op.effect B.rows).2 ∧
      (AtSite inp k p i b B.tape ↔ ∃ a,
        After inp k (resume scanDriver inp p (arithResult p op he (op.effect B.rows).1 i b V.tape) a)) := by
  obtain ⟨hpos,hend⟩ := bounds B
  have hend' : 2*b+1+1+slots*B.rows.length=2*(b+1+C*B.rows.length) := by
    change 2*b+1+1+(2*C)*B.rows.length=2*(b+1+C*B.rows.length)
    ring
  have hm : B.tape ((2*b+1)+1+slots*B.rows.length)=marker := by rw [hend']; exact B.right
  obtain ⟨w,u,_,hf,hs,hu,hout⟩ := Wide.bank_first_exit op.mode op.src op.dst op.flag (0 : Fin 2)
    inp i (2*b+1) B.tape B.rows B.leftPartner (by rw [hpos]; exact B.layout) hm
  rw [hpos] at hf hu
  rw [hend,hpos] at hs
  have hl : (op.effect B.rows).2.length=B.rows.length := Wide.eval_length ..
  have hr : u (2*(b+1+C*(op.effect B.rows).2.length))=marker := by
    rw [hl,←hend']
    exact (hout _ (.inr (by omega))).trans hm
  let V : Bank N b W := ⟨u,(op.effect B.rows).2,hl.trans B.width,
    (hout _ (.inl (by omega))).trans B.left,(hout _ (.inl le_rfl)).trans B.leftPartner,
    hu,hr,(congrArg value (Wide.other_column _ _ _ _ _ _ hz)).trans B.zeroed,
    (congrArg value (Wide.other_column _ _ _ _ _ _ hd)).trans B.dimension⟩
  have hlift (X : Block 2 2) (hX : X=arithmeticBlock op) :
      FirstExit X.source inp X.exit (some (some (X.source.initial,i,2*(b+1),B.tape))) w
        (hX.symm ▸ (Wide.active (Wide.done (op.effect B.rows).1) i (2*b+1) u :
          Config (arithmeticBlock op).controls n)) ∧
      BoundedTrace X.source inp k (some (some (X.source.initial,i,2*(b+1),B.tape))) w := by
    subst X
    exact ⟨by simpa only [arithmeticBlock_exit] using hf,hs.mono hk⟩
  obtain ⟨h,hs'⟩ := (padded_block_returns (k:=k) scanBlock scanFits 0 p scanBranch inp _ _ w).mpr
    (hlift (scanBlock p) he)
  change FirstExit (scanDriver.cmd p) inp (scanDriver.exit p) (scanStart p i b B.tape) w
    (arithResult p op he (op.effect B.rows).1 i b u) at h
  refine ⟨V,rfl,?_⟩
  change AcceptRun scanDriver inp k p (scanStart p i b B.tape) ↔ _
  rw [after_iff inp p _ (fun _ hno => h.before_not_accepted (arith_blind inp p op he) hno rfl)]
  constructor
  · rintro ⟨y,z,a,hy,_,hcont⟩
    rw [hy.same_result (arith_blind inp p op he) h] at hcont
    exact ⟨a,hcont⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,w,a,h,hs',ha⟩


private theorem map_no_accept {q r : ℕ} (f : Fin q → Fin r) (op : Op q) (h : op≠.accept) :
    mapOp f op≠.accept := by cases op <;> simp [mapOp] at h ⊢

private theorem link_no_accept {q r c : ℕ} {M : Source q c} {N : Source r c}
    (hm : NoAccept M) (hn : NoAccept N) (e : Fin q → Bool) (resume : Fin q → Fin r) :
    NoAccept (link M N e resume) := by
  intro p i t a
  simp only [link]
  split
  · rename_i q _
    by_cases he : e q=true
    · simp [he]
    · simpa only [if_neg he] using map_no_accept leftPC _ (hm q i t a)
  · exact map_no_accept rightPC _ (hn _ i t a)

private theorem return_no_accept {q c : ℕ} (M : Source q c) : NoAccept (AcceptReturn.program M) := by
  intro p i t a
  simp only [AcceptReturn.program]
  split
  · rename_i s _
    cases hs : M.action s i t a <;> simp [mapOp,hs]
  · simp

private theorem stride_no_accept {q c : ℕ} {M : Source q c} (hm : NoAccept M) :
    NoAccept (PreservedStride.program M) := by
  intro p i t a
  simp only [PreservedStride.program,PreservedStride.action]
  split
  · rename_i s _
    cases hs : M.action s i t a with
    | accept => exact (hm s i t a hs).elim
    | reject => simp
    | next _ _ _ _ => simp
  · simp
  · simp

private theorem alu_no_accept {c : ℕ} (op : Wide.Command slots) : NoAccept (op.macro (c:=c)) := by
  intro p i t a
  simp only [Wide.Command.macro,Wide.program]
  split <;> simp

private theorem setup_no_accept : NoAccept (singleChoice (Wide.drive setupDriver) 2) := by
  intro p i t a
  let ps := (finProdFinEquiv (m:=4) (n:=Wide.size slots)).symm p
  change Wide.driveAction setupDriver ps.1 ps.2 i t (0 : Fin 1)≠.accept
  cases h : Wide.doneFlag ps.2 with
  | none =>
    simp only [Wide.driveAction,h]
    exact map_no_accept _ _ (alu_no_accept _ _ _ _ _)
  | some f => simp [Wide.driveAction,h,setupDriver]

private theorem include_no_accept : NoAccept includeVertex := by
  have hb : NoAccept enterBump := by
    intro p i t a
    simp only [enterBump]
    split
    · simp
    · split <;> simp
  have hf : NoAccept framedWalk := stride_no_accept (return_no_accept (program walkDriver))
  exact link_no_accept (link_no_accept setup_no_accept hf (Wide.nodeExit setupExit) _)
    (link_no_accept hb (alu_no_accept incrementTotal) atPayload _) claimExit _

private theorem dec_after {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    After inp k (resume scanDriver inp 0 (arithResult 0 decrementIndex scanDecBlock f i b t) a) ↔
      AtSite inp k (if f then 2 else if a=0 then 0 else 1) i b t := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [arithResult,scanDriver,blocks,resume,arithmeticBlock,Wide.active,
    mapConfig,scanBranch,move,moveNat,After,AtSite,scanStart,flagLabel,hpos]

private theorem cmp_after {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    After inp k (resume scanDriver inp 2 (arithResult 2 compareCount scanCmpBlock f i b t) a) ↔ f=false := by
  cases f <;> simp [arithResult,scanDriver,blocks,resume,arithmeticBlock,Wide.active,mapConfig,scanBranch,After,flagLabel]

private theorem includeBlock_exit : includeBlock.exit=includeExit := by
  funext p
  cases h : includeExit p <;> simp [Block.exit,includeBlock,h]

private def inclPadded {n : ℕ} (u : Config includeSize n) : Config scanControlSize n :=
  mapConfig (Fin.castLE (show includeSize≤scanControlSize from by decide)) u

private theorem incl_after {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (a : Fin 2) :
    After inp k (resume scanDriver inp 1 (inclPadded (includeDone i b t)) a) ↔ AtSite inp k 0 i b t := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  simp [inclPadded,scanDriver,blocks,resume,includeBlock,includeDone,bumpDone,Wide.active,mapConfig,rightPC,
    includeExit,bumpExit,finalExit,Wide.exit,scanBranch,move,moveNat,After,AtSite,scanStart,hpos]

theorem include_site_iff {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    AtSite inp k 1 i b t ↔ ∃ u w a,
      FirstExit includeVertex inp includeExit (includeStart i b t) w u ∧
      BoundedTrace includeVertex inp k (includeStart i b t) w ∧
      After inp k (resume scanDriver inp 1 (inclPadded u) a) := by
  have hq : scanDriver.cmd 1=pad (scanFits 1) (scanBlock 1).source := rfl
  have he : scanDriver.exit (1 : Fin 3)=padExit (scanBlock 1).exit := by
    funext p; exact pad_returned_isSome (scanBlock 1).returned p
  have hstart : scanStart 1 i b t=mapConfig (Fin.castLE (scanFits 1)) (includeStart i b t) := rfl
  change AcceptRun scanDriver inp k 1 (scanStart 1 i b t) ↔ _
  rw [after_iff inp 1 _ (fun w h => ?_)]
  · constructor
    · rintro ⟨u,w,a,hf,hs,hr⟩
      rw [hq,he,hstart] at hf
      obtain ⟨u',rfl,hh⟩ := pad_first_inverse (scanFits 1) (scanBlock 1).source inp (scanBlock 1).exit _ _ _ hf
      rw [hq,hstart,pad_bounded_iff] at hs
      exact ⟨u',w,a,by simpa only [scanInclBlock,includeBlock_exit] using hh,hs,hr⟩
    · rintro ⟨u,w,a,hf,hs,hr⟩
      refine ⟨inclPadded u,w,a,?_,?_,hr⟩
      · rw [hq,he,hstart]; apply pad_first
        simpa only [scanInclBlock,includeBlock_exit] using hf
      · rw [hq,hstart,pad_bounded_iff]; exact hs
  · have hh := h.replay
    rw [hq,hstart,pad_replay,mapConfig_none] at hh
    exact noAccept_read includeVertex include_no_accept inp _ w (by simp [includeStart,claimStart,Wide.driveStart,
      mapConfig,Wide.active]) hh

private theorem same_value_bits (xs ys : List Bool) (h : xs.length=ys.length) (hv : value xs=value ys) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hh : xs.length=ys.length := by simpa using h
      cases x <;> cases y <;> simp only [value,if_false,if_true,Bool.false_eq_true,Nat.zero_add] at hv
      · rw [ih ys hh (by omega)]
      · omega
      · omega
      · rw [ih ys hh (by omega)]

theorem scan_cmp_exact {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W)
    (hk : 2*(b+1+C*W)≤k) :
    AtSite inp k 2 i b B.tape ↔ value (column countSlot B.rows)=value (column priorSlot B.rows) := by
  obtain ⟨V,_,ht⟩ := scan_arith inp 2 compareCount scanCmpBlock i B hk (by decide) (by decide)
  have he : (compareCount.effect B.rows).1=false ↔
      value (column countSlot B.rows)=value (column priorSlot B.rows) := by
    change (Wide.evaluate .compare countSlot priorSlot false B.rows).1=false ↔ _
    rw [Wide.compare_flag]
    simp only [true_and]
    exact ⟨congrArg value,same_value_bits _ _ (by simp [column])⟩
  rw [ht]
  constructor
  · rintro ⟨a,h⟩
    exact he.mp ((cmp_after inp i b V.tape _ a).mp h)
  · intro h
    exact ⟨0,(cmp_after inp i b V.tape _ 0).mpr (he.mpr h)⟩


private theorem include_continuation {N b W k : ℕ} (A : Fin N → Fin N → Bool)
    (s z source goal : Fin N) (i : Fin (Wide.graphSize s z+2)) (d : ℕ) (B : Bank N b W)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hgoal : value (column indexSlot B.rows)=goal.val) (hdepth : value (column depthSlot B.rows)=d)
    (hfit : value (column countSlot B.rows)+1<2^W) (P : Prop)
    (continuation : ∀ (i' : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      value (column countSlot V.rows)=value (column countSlot B.rows)+1 →
      (∀ p, od p≠countSlot → column (od p) V.rows=column (od p) B.rows) →
      (AtSite (Wide.graphInput (Wide.graphArc A) s z) (2*k+1) 0 i' b V.tape ↔ P)) :
    AtSite (Wide.graphInput (Wide.graphArc A) s z) (2*k+1) 1 i b B.tape ↔
      Walk (Wide.graphDelta A) goal d source ∧ P := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  rw [include_site_iff]
  constructor
  · rintro ⟨ret,w,a,h,hs,hcont⟩
    obtain ⟨hw,i',V,rfl,hcount,hkeep⟩ :=
      include_return_sound A s z source goal i B d hk hcap hsrc hgoal hdepth hfit h hs
    exact ⟨hw,(continuation i' V hcount hkeep).mp ((incl_after inp i' b V.tape a).mp hcont)⟩
  · rintro ⟨hw,hp⟩
    obtain ⟨w,ret,_,h,hs⟩ :=
      include_return_complete A s z source goal i B d hk hcap hsrc hgoal hdepth hfit hw
    obtain ⟨_,i',V,rfl,hcount,hkeep⟩ :=
      include_return_sound A s z source goal i B d hk hcap hsrc hgoal hdepth hfit h hs
    exact ⟨_,w,0,h,hs,(incl_after inp i' b V.tape 0).mpr ((continuation i' V hcount hkeep).mpr hp)⟩

/-- Complete count-only ordinal survey on a prepared wider bank.
Each ordinal can contribute at most once and only after reachability
has been physically certified. All bounded accepting choice words
are covered. The output flag of the abstract survey is constantly
false here; computing the round-specific predicate is separate. -/
theorem scan_count_exact {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s z source : Fin N)
    (depth expected m c : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hs : value (column sourceSlot B.rows)=source.val)
    (hd : value (column depthSlot B.rows)=depth)
    (hp : value (column priorSlot B.rows)=expected)
    (hm : value (column indexSlot B.rows)=m)
    (hc : value (column countSlot B.rows)=c) (hbudget : m+c≤N) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    AtSite inp (2*k+1) 0 i b B.tape ↔
      ∃ gained, Survey (Wide.graphDelta A) source depth (fun _ => false)
        (down (ordinalVertex source) m) gained false ∧ c+gained=expected := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  change AtSite inp (2*k+1) 0 i b B.tape ↔ _
  induction m generalizing c i B with
  | zero =>
    obtain ⟨V,hV,h⟩ := scan_arith inp 0 decrementIndex scanDecBlock i B (k:=2*k+1) (by omega) (by decide) (by decide)
    have hf := (index_zero_iff B.rows B.zeroed).mpr hm
    rw [h]
    have hcmp := scan_cmp_exact inp i V (k:=2*k+1) (by omega)
    have hkeep (p : Fin slots) (hn : p≠indexSlot) : column p V.rows=column p B.rows := by
      rw [hV]; exact Wide.other_column _ _ _ _ _ _ hn
    rw [hkeep _ (by decide : countSlot≠indexSlot),hkeep _ (by decide : priorSlot≠indexSlot),hc,hp] at hcmp
    constructor
    · rintro ⟨a,h₁⟩
      have h₂ := (dec_after inp i b V.tape _ a).mp h₁
      rw [hf] at h₂
      exact ⟨0,.done,by simpa using hcmp.mp h₂⟩
    · rintro ⟨g,h₁,hg⟩
      have h₁' : Survey (Wide.graphDelta A) source depth (fun _ => false) [] g false := h₁
      cases h₁'
      refine ⟨0,(dec_after inp i b V.tape _ 0).mpr ?_⟩
      rw [hf]
      exact hcmp.mpr (by simpa using hg)
  | succ m ih =>
    obtain ⟨V,hV,he⟩ := scan_arith inp 0 decrementIndex scanDecBlock i B (k:=2*k+1) (by omega) (by decide) (by decide)
    have hkeep (p : Fin slots) (hn : p≠indexSlot) : column p V.rows=column p B.rows := by
      rw [hV]; exact Wide.other_column _ _ _ _ _ _ hn
    have hf : (decrementIndex.effect B.rows).1=false := by
      have hh : (decrementIndex.effect B.rows).1≠true := fun hv => by
        have hh := (index_zero_iff B.rows B.zeroed).mp hv
        omega
      simpa only [Bool.not_eq_true] using hh
    have hVm : value (column indexSlot V.rows)=m := by
      rw [hV]
      have h := index_decrement B.rows B.zeroed hf
      omega
    have hVs : value (column sourceSlot V.rows)=source.val := by rw [hkeep _ (by decide),hs]
    have hVd : value (column depthSlot V.rows)=depth := by rw [hkeep _ (by decide),hd]
    have hVp : value (column priorSlot V.rows)=expected := by rw [hkeep _ (by decide),hp]
    have hVc : value (column countSlot V.rows)=c := by rw [hkeep _ (by decide),hc]
    let goal : Fin N := ⟨m,by omega⟩
    have hlist : down (ordinalVertex source) (m+1)=goal::down (ordinalVertex source) m := by
      simp [down,ordinalVertex,goal,show m<N by omega]
    have hfit : value (column countSlot V.rows)+1<2^W := by
      have hN : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
      rw [hVc]
      omega
    have hskip := ih c i V hVs hVd hVp hVm hVc (by omega)
    let P := ∃ gained, Survey (Wide.graphDelta A) source depth (fun _ => false)
          (down (ordinalVertex source) m) gained false ∧ c+1+gained=expected
    have hcont (i' : Fin (Wide.graphSize s z+2)) (D : Bank N b W)
        (hcnt : value (column countSlot D.rows)=value (column countSlot V.rows)+1)
        (hcols : ∀ p, od p≠countSlot → column (od p) D.rows=column (od p) V.rows) :
        AtSite inp (2*k+1) 0 i' b D.tape ↔ P := by
      apply ih (c+1) i' D
      · rw [show column sourceSlot D.rows = column sourceSlot V.rows from hcols 0 (by decide)]; exact hVs
      · rw [show column depthSlot D.rows = column depthSlot V.rows from hcols 1 (by decide)]; exact hVd
      · rw [show column priorSlot D.rows = column priorSlot V.rows from hcols 7 (by decide)]; exact hVp
      · rw [show column indexSlot D.rows = column indexSlot V.rows from hcols 2 (by decide)]; exact hVm
      · rw [hcnt,hVc]
      · omega
    have hinc := include_continuation A s z source goal i depth V hk hcap hVs hVm hVd hfit P hcont
    rw [he,hlist]
    constructor
    · rintro ⟨a,ha⟩
      have hh := (dec_after inp i b V.tape _ a).mp ha
      by_cases hz : a=0
      · simp only [hf,Bool.false_eq_true,if_false,hz,if_pos rfl] at hh
        obtain ⟨g,hg,ht⟩ := hskip.mp hh
        exact ⟨g,.skip hg,ht⟩
      · simp only [hf,Bool.false_eq_true,if_false,if_neg hz] at hh
        obtain ⟨hw,g,hg,ht⟩ := hinc.mp hh
        exact ⟨g+1,.count hw hg,by omega⟩
    · rintro ⟨g,hg,ht⟩
      cases hg with
      | skip htail =>
        refine ⟨0,(dec_after inp i b V.tape _ 0).mpr ?_⟩
        rw [hf]
        exact hskip.mpr ⟨_,htail,ht⟩
      | count hw htail =>
        refine ⟨1,(dec_after inp i b V.tape _ 1).mpr ?_⟩
        rw [hf]
        exact hinc.mpr ⟨hw,_,htail,by omega⟩

/-- Exact physical count-only acceptance from the prepared survey
bank. It does not yet compute the final test flag for the full
inductive-counting algorithm. -/
theorem compiled_survey_count_iff {N b W : ℕ} (A : Fin N → Fin N → Bool) (s z source : Fin N)
    (depth expected : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hp : value (column priorSlot B.rows)=expected) (hm : value (column indexSlot B.rows)=N)
    (hc : value (column countSlot B.rows)=0) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    let M := compile (program scanDriver)
    let start := encode (mapConfig (pc (0 : Fin 3)) (scanStart 0 i b B.tape))
    (∃ w, Within M inp (2*(2*(b+1+C*W)+1)+1) start w ∧ read (unboundedStep M inp) start w=none) ↔
      Survey (Wide.graphDelta A) source depth (fun _ => false) (down (ordinalVertex source) N) expected false := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  exact (compiled_driver_iff (k:=2*(b+1+C*W)+1) scanDriver inp 0 (scanStart 0 i b B.tape)).trans
    ((scan_count_exact (k:=b+1+C*W) A s z source depth expected N 0 i B le_rfl hcap hs hd hp hm hc (by simp)).trans
      ⟨by rintro ⟨g,hg,h⟩; simpa [show g=expected by omega] using hg,fun h => ⟨expected,h,by simp⟩⟩)

/-- The count-only check can certify any size up to the size of the
reachable layer, and cannot certify a larger size. In particular this
pass alone is not an exact *cardinality measurement*: too small a
claimed count can still pass. -/
theorem count_only_iff_le_layer {N : ℕ} (A : Fin N → Fin N → Bool)
    (source : Fin N) (depth expected : ℕ) :
    Survey (Wide.graphDelta A) source depth (fun _ => false)
      (down (ordinalVertex source) N) expected false ↔
        expected ≤ (layer (Wide.graphDelta A) source depth).card := by
  constructor
  · intro h
    obtain ⟨U,hu,hreach,_⟩ := h.sound (ordinal_nodup source)
    rw [← hu]
    apply Finset.card_le_card
    intro q hq
    exact (mem_layer _ _ _ _).mpr (hreach q hq).2
  · intro h
    obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq h
    obtain ⟨f,hsv,hf⟩ := Survey.complete (Wide.graphDelta A) source depth
      (fun _ => false) (down (ordinalVertex source) N) (ordinal_nodup source) U
        (fun q _ => ordinal_mem source q)
        (fun q hq => (mem_layer _ _ _ _).mp (hU hq))
    have hf' : f = false := by
      cases f
      · rfl
      · obtain ⟨q,_,ht⟩ := hf.mp rfl
        contradiction
    simpa only [hc,hf'] using hsv

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
