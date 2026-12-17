import P11.TwoTrackSurveyRemember
import P11.TwoTrackReturnOnly

/-! The ordinal survey now keeps the query flag as well as the
checked count. The four sites are decrement, include, compare count,
and read the flag. Only the last site's dispatcher can accept. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
set_option maxRecDepth 4096

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream Machine
open Counter (value)
open Wide (column)

def testFound : Wide.Command slots := ⟨.subtract,ev zero,flagSlot,true⟩

def arith (op : Wide.Command slots) : Block 2 2 :=
  { arithmeticBlock op with source := returnOnly op.macro }

def includeBlock (q : Query) : Block 2 2 where
  controls := (includeSize+(2+q.block.controls))+flagControlSize
  source := returnOnly q.rememberInclude
  returned p := if q.rememberExit p then some 0 else none

def block (q : Query) (p : Fin 4) : Block 2 2 :=
  if p=0 then arith decrementIndex else if p=1 then includeBlock q
  else if p=2 then arith compareCount else arith testFound

abbrev ctl (q : Query) := Wide.size slots+(includeBlock q).controls

theorem fits (q : Query) (p : Fin 4) : (block q p).controls≤ctl q := by
  unfold block
  split
  · exact Nat.le_add_right _ _
  · split
    · exact Nat.le_add_left _ _
    · split <;> exact Nat.le_add_right _ _

def branch (want : Bool) (p : Fin 4) (f : Fin 2) (_ : InputSymbol) (_ : Symbol) (a : Fin 2) : Jump 4 :=
  if p=0 then .next (if f=1 then 2 else if a=0 then 0 else 1) .stay .right
  else if p=1 then .next 0 .stay .right
  else if p=2 then if f=0 then .next 3 .stay .right else .reject
  else if f=flagLabel (!want) then .accept else .reject

def driver (q : Query) (want : Bool) : Driver 4 (ctl q) 2 2 :=
  blocks (block q) (fits q) 0 (branch want)

def start {n : ℕ} (q : Query) (want : Bool) (p : Fin 4) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (ctl q) n := some (some (((driver q want).cmd p).initial,i,2*(b+1),t))

def At {n : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool) (k : ℕ) (p : Fin 4)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Prop :=
  AcceptRun (driver q want) inp k p (start q want p i b t)

@[simp] theorem block_dec (q : Query) : block q 0=arith decrementIndex := rfl
@[simp] theorem block_inc (q : Query) : block q 1=includeBlock q := rfl
@[simp] theorem block_cmp (q : Query) : block q 2=arith compareCount := rfl
@[simp] theorem block_flag (q : Query) : block q 3=arith testFound := rfl

private theorem arith_exit (op : Wide.Command slots) : (arith op).exit=Wide.exit (C:=slots) :=
  arithmeticBlock_exit op

private theorem include_exit (q : Query) : (includeBlock q).exit=q.rememberExit := by
  funext p
  cases h : q.rememberExit p <;> simp [Block.exit,includeBlock,h]

def arithOut {n : ℕ} (q : Query) (p : Fin 4) (op : Wide.Command slots)
    (he : block q p=arith op) (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (ctl q) n := mapConfig (Fin.castLE (fits q p))
      (he.symm ▸ (censusArithResult f i b t : Config (arith op).controls n))

private theorem arith_contract {n N b W k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (p : Fin 4) (op : Wide.Command slots) (he : block q p=arith op) (i : Fin (n+2)) (B : Bank N b W)
    (hk : 2*(b+1+C*W)≤k) (hz : ev zero≠op.dst) (hd : ev dim≠op.dst) :
    ∃ V : Bank N b W, V.rows=(op.effect B.rows).2 ∧
      (At q want inp k p i b B.tape ↔ ∃ a, CommandLoop.Continues (driver q want) inp k
        (resume (driver q want) inp p (arithOut q p op he (op.effect B.rows).1 i b V.tape) a)) := by
  let D := driver q want
  obtain ⟨w,V,_,hf,hs,hV,_⟩ := census_arithmetic_replay inp i B op hz hd
  let Y := censusArithResult (op.effect B.rows).1 i b V.tape
  have hh {X : Block 2 2} (hX : X=arith op) :
      let x : Config X.controls n := some (some (X.source.initial,i,2*(b+1),B.tape))
      ∃ _ : x≠none, NoAccept X.source ∧
       ((∃ y z a, FirstExit X.source inp X.exit x z y ∧ BoundedTrace X.source inp k x z ∧
          CommandLoop.Continues D inp k (resume D inp p
            (mapConfig (Fin.castLE (by rw [hX,←he]; exact fits q p : X.controls≤ctl q)) y) a)) ↔
        (∃ a, CommandLoop.Continues D inp k (resume D inp p
            (mapConfig (Fin.castLE (by rw [hX,←he]; exact fits q p : X.controls≤ctl q)) (hX.symm ▸ Y)) a))) := by
    subst X
    let g : Fin (arith op).controls → Fin (ctl q) :=
      Fin.castLE (by rw [←he]; exact fits q p)
    refine ⟨by simp,return_only_no_accept _,?_⟩
    constructor
    · rintro ⟨y,z,a,h,hs',hc⟩
      rw [arith_exit] at h
      have hh := (return_only_first_exit_iff op.macro inp (Wide.exit (C:=slots)) _ _ _).mp ⟨h,hs'⟩
      have hy := hh.1.same_result (census_arithmetic_blind inp op) hf
      exact ⟨a,by rwa [show y=Y from hy] at hc⟩
    · rintro ⟨a,ha⟩
      have hh := (return_only_first_exit_iff op.macro inp (Wide.exit (C:=slots)) _ _ _).mpr
        ⟨hf,hs.mono hk⟩
      exact ⟨Y,w,a,by rw [arith_exit]; exact hh.1,hh.2,ha⟩
  obtain ⟨hn,hno,h⟩ := hh he
  refine ⟨V,hV,?_⟩
  have h' := blocks_accept_via_return (k:=k) (block q) (fits q) 0 p (branch want) inp _ hn hno
  exact h'.trans h

private theorem dec_resume {n k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    CommandLoop.Continues (driver q want) inp k
      (resume (driver q want) inp 0 (arithOut q 0 decrementIndex (block_dec q) f i b t) a) ↔
      At q want inp k (if f then 2 else if a=0 then 0 else 1) i b t := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [arithOut,driver,blocks,resume,arith,arithmeticBlock,censusArithResult,Wide.active,
    mapConfig,branch,move,moveNat,CommandLoop.Continues,At,start,flagLabel,hpos]

private theorem cmp_resume {n k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    CommandLoop.Continues (driver q want) inp k
      (resume (driver q want) inp 2 (arithOut q 2 compareCount (block_cmp q) f i b t) a) ↔
      f=false ∧ At q want inp k 3 i b t := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [arithOut,driver,blocks,resume,arith,arithmeticBlock,censusArithResult,Wide.active,
    mapConfig,branch,move,moveNat,CommandLoop.Continues,At,start,flagLabel,hpos]

private theorem flag_resume {n k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    CommandLoop.Continues (driver q want) inp k
      (resume (driver q want) inp 3 (arithOut q 3 testFound (block_flag q) f i b t) a) ↔ f=(!want) := by
  cases f <;> cases want <;> simp [arithOut,driver,blocks,resume,arith,arithmeticBlock,censusArithResult,
    Wide.active,mapConfig,branch,CommandLoop.Continues,flagLabel]

private theorem flag_exact {n N b W k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (B : Bank N b W) (hk : 2*(b+1+C*W)≤k) :
    At q want inp k 3 i b B.tape ↔ B.found=want := by
  obtain ⟨V,_,hf⟩ := arith_contract q want inp 3 testFound (block_flag q) i B hk (by decide) (by decide)
  have hh : (testFound.effect B.rows).1=true ↔ value (column flagSlot B.rows)=0 :=
    Wide.bank_borrow_iff (ev zero) flagSlot B.rows B.zeroed
  have he : (testFound.effect B.rows).1 = !B.found := by
    unfold Bank.found
    cases hV : (testFound.effect B.rows).1
    · have hp : value (column flagSlot B.rows)≠0 := by intro h; have := hh.mpr h; simp [hV] at this
      simp [Nat.pos_of_ne_zero hp]
    · simp [(hh.mp hV)]
  rw [hf]
  simp only [flag_resume,he]
  cases hB : B.found <;> cases want <;> simp [hB]

private theorem words_equal (xs ys : List Bool) (h : xs.length=ys.length)
    (hv : value xs=value ys) : xs=ys := by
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

private theorem count_and_flag {n N b W k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (B : Bank N b W) (hk : 2*(b+1+C*W)≤k) :
    At q want inp k 2 i b B.tape ↔
      value (column countSlot B.rows)=value (column priorSlot B.rows) ∧ B.found=want := by
  obtain ⟨V,hV,hc⟩ := arith_contract q want inp 2 compareCount (block_cmp q) i B hk (by decide) (by decide)
  have he : (compareCount.effect B.rows).1=false ↔
      value (column countSlot B.rows)=value (column priorSlot B.rows) := by
    change (Wide.evaluate .compare countSlot priorSlot false B.rows).1=false ↔ _
    rw [Wide.compare_flag]
    simp only [true_and]
    exact ⟨congrArg value,words_equal _ _ (by simp [column])⟩
  have hfound : V.found=B.found := by
    unfold Bank.found
    rw [hV,show column flagSlot (compareCount.effect B.rows).2=column flagSlot B.rows from
      Wide.other_column .compare countSlot priorSlot flagSlot false B.rows (by decide)]
  rw [hc]
  simp only [cmp_resume,he,flag_exact q want inp i V hk,hfound]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

private def inclOut {n : ℕ} (q : Query)
    (x : Config ((includeSize+(2+q.block.controls))+flagControlSize) n) : Config (ctl q) n :=
  mapConfig (Fin.castLE (fits q 1)) x

private theorem incl_resume {n k : ℕ} (q : Query) (want f : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    CommandLoop.Continues (driver q want) inp k
      (resume (driver q want) inp 1 (inclOut q (q.rememberDone f i b t)) a) ↔
      At q want inp k 0 i b t := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [inclOut,driver,blocks,resume,includeBlock,Query.rememberDone,flagControlDone,
    rememberedPC,mapConfig,rightPC,leftPC,Query.rememberExit,finalExit,flagControlExit,
    setFromOddExit,Wide.exit,branch,move,moveNat,CommandLoop.Continues,At,start,hpos]

private theorem incl_site {n k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    At q want inp k 1 i b t ↔ ∃ u w a,
      FirstExit q.rememberInclude inp q.rememberExit (q.rememberStart i b t) w u ∧
      BoundedTrace q.rememberInclude inp k (q.rememberStart i b t) w ∧
      CommandLoop.Continues (driver q want) inp k (resume (driver q want) inp 1 (inclOut q u) a) := by
  have hh := blocks_accept_via_return (k:=k) (block q) (fits q) 0 1 (branch want) inp
    (q.rememberStart i b t) (by cases q <;> simp [Query.rememberStart,Query.observeStart,includeStart,
      claimStart,Wide.driveStart,Wide.active,mapConfig]) (return_only_no_accept q.rememberInclude)
  change At q want inp k 1 i b t ↔ _ at hh
  rw [hh]
  constructor
  · rintro ⟨u,w,a,hf,hs,hr⟩
    rw [show (block q 1).exit=q.rememberExit from include_exit q] at hf
    have he := (return_only_first_exit_iff q.rememberInclude inp q.rememberExit _ _ _).mp ⟨hf,hs⟩
    exact ⟨u,w,a,he.1,he.2,hr⟩
  · rintro ⟨u,w,a,hf,hs,hr⟩
    have he := (return_only_first_exit_iff q.rememberInclude inp q.rememberExit _ _ _).mpr ⟨hf,hs⟩
    exact ⟨u,w,a,by simpa only [block_inc,include_exit] using he.1,he.2,hr⟩

private theorem incl_cont {N b W k : ℕ} (q : Query) (want : Bool)
    (A : Fin N → Fin N → Bool) (s z source goal query : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (d : ℕ) (B : Bank N b W)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hgoal : value (column indexSlot B.rows)=goal.val) (hquery : value (column querySlot B.rows)=query.val)
    (hdepth : value (column depthSlot B.rows)=d)
    (hfit : value (column countSlot B.rows)+1<2^W) (P : Prop)
    (continuation : ∀ (i' : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      value (column countSlot V.rows)=value (column countSlot B.rows)+1 →
      V.found=(q.observe A goal query || B.found) →
      (∀ p, od p≠countSlot → od p≠flagSlot → column (od p) V.rows=column (od p) B.rows) →
      (At q want (Wide.graphInput (Wide.graphArc A) s z) (2*k+1) 0 i' b V.tape ↔ P)) :
    At q want (Wide.graphInput (Wide.graphArc A) s z) (2*k+1) 1 i b B.tape ↔
      Walk (Wide.graphDelta A) goal d source ∧ P := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  rw [incl_site]
  constructor
  · rintro ⟨ret,w,a,h,hs,hcont⟩
    obtain ⟨hw,j,V,rfl,hcount,hflag,hkeep⟩ :=
      remembered_include_sound q A s z source goal query i B d hk hcap hW
        hsrc hgoal hquery hdepth hfit h hs
    exact ⟨hw,(continuation j V hcount hflag hkeep).mp ((incl_resume q want _ inp j b V.tape a).mp hcont)⟩
  · rintro ⟨hw,hp⟩
    obtain ⟨w,ret,_,h,hs⟩ :=
      remembered_include_complete q A s z source goal query i B d hk hcap hW
        hsrc hgoal hquery hdepth hfit hw
    obtain ⟨_,j,V,rfl,hcount,hflag,hkeep⟩ :=
      remembered_include_sound q A s z source goal query i B d hk hcap hW
        hsrc hgoal hquery hdepth hfit h hs
    exact ⟨_,w,0,h,hs,(incl_resume q want _ inp j b V.tape 0).mpr ((continuation j V hcount hflag hkeep).mpr hp)⟩

/-- Complete physical counted survey, with both query modes and the
computed Boolean flag. The starting bank may be a suffix state of a
survey; the inductive invariant records the current count and flag. -/
theorem exact_suffix {N b W k : ℕ} (q : Query) (want : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth expected m c : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val) (hp : value (column priorSlot B.rows)=expected)
    (hm : value (column indexSlot B.rows)=m) (hc : value (column countSlot B.rows)=c)
    (hbudget : m+c≤N) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    At q want inp (2*k+1) 0 i b B.tape ↔
      ∃ gained f, Survey (Wide.graphDelta A) source depth (fun x => q.observe A x query)
        (down (ordinalVertex source) m) gained f ∧ c+gained=expected ∧ (f || B.found)=want := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  change At q want inp (2*k+1) 0 i b B.tape ↔ _
  induction m generalizing c i B with
  | zero =>
    obtain ⟨V,hV,he⟩ := arith_contract (k:=2*k+1) q want inp 0 decrementIndex (block_dec q) i B
      (by omega) (by decide) (by decide)
    have hf := (index_zero_iff B.rows B.zeroed).mpr hm
    have hkeep (p : Fin slots) (h : p≠indexSlot) : column p V.rows=column p B.rows := by
      rw [hV]; exact Wide.other_column _ _ _ _ _ _ h
    have hfound : V.found=B.found := by unfold Bank.found; rw [hkeep _ (by decide)]
    have hh := count_and_flag (k:=2*k+1) q want inp i V (by omega)
    rw [hkeep _ (by decide : countSlot≠indexSlot),hkeep _ (by decide : priorSlot≠indexSlot),
      hc,hp,hfound] at hh
    rw [he]
    simp only [dec_resume,hf,if_true]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨h₁,h₂⟩ := hh.mp ha
      exact ⟨0,false,.done,by simpa using h₁,by simpa using h₂⟩
    · rintro ⟨g,f,h,h₁,h₂⟩
      have h0 : Survey (Wide.graphDelta A) source depth (fun x => q.observe A x query) [] g f := h
      cases h0
      exact ⟨0,hh.mpr ⟨by simpa using h₁,by simpa using h₂⟩⟩
  | succ m ih =>
    obtain ⟨V,hV,he⟩ := arith_contract (k:=2*k+1) q want inp 0 decrementIndex (block_dec q) i B
      (by omega) (by decide) (by decide)
    have hkeep (p : Fin slots) (h : p≠indexSlot) : column p V.rows=column p B.rows := by
      rw [hV]; exact Wide.other_column _ _ _ _ _ _ h
    have hfound : V.found=B.found := by unfold Bank.found; rw [hkeep _ (by decide)]
    have hf : (decrementIndex.effect B.rows).1=false := by
      have hh : (decrementIndex.effect B.rows).1≠true := fun hv => by
        have hh := (index_zero_iff B.rows B.zeroed).mp hv
        omega
      simpa only [Bool.not_eq_true] using hh
    have hVm : value (column indexSlot V.rows)=m := by
      rw [hV]
      have hh := index_decrement B.rows B.zeroed hf
      omega
    have hVs : value (column sourceSlot V.rows)=source.val := by rw [hkeep _ (by decide),hs]
    have hVd : value (column depthSlot V.rows)=depth := by rw [hkeep _ (by decide),hd]
    have hVy : value (column querySlot V.rows)=query.val := by rw [hkeep _ (by decide),hy]
    have hVp : value (column priorSlot V.rows)=expected := by rw [hkeep _ (by decide),hp]
    have hVc : value (column countSlot V.rows)=c := by rw [hkeep _ (by decide),hc]
    let goal : Fin N := ⟨m,by omega⟩
    have hlist : down (ordinalVertex source) (m+1)=goal::down (ordinalVertex source) m := by
      simp [down,ordinalVertex,goal,show m<N by omega]
    have hfit : value (column countSlot V.rows)+1<2^W := by
      have hN : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
      rw [hVc]
      omega
    have hskip := ih c i V hVs hVd hVy hVp hVm hVc (by omega)
    rw [hfound] at hskip
    let P := ∃ g f, Survey (Wide.graphDelta A) source depth (fun x => q.observe A x query)
        (down (ordinalVertex source) m) g f ∧
        c+1+g=expected ∧ (f || (q.observe A goal query || B.found))=want
    have hcont (i' : Fin (Wide.graphSize s z+2)) (D : Bank N b W)
        (hcnt : value (column countSlot D.rows)=value (column countSlot V.rows)+1)
        (hflag : D.found=(q.observe A goal query || V.found))
        (hcols : ∀ p, od p≠countSlot → od p≠flagSlot → column (od p) D.rows=column (od p) V.rows) :
        At q want inp (2*k+1) 0 i' b D.tape ↔ P := by
      have hh := ih (c+1) i' D
        ((congrArg value (hcols 0 (by decide) (by decide))).trans hVs)
        ((congrArg value (hcols 1 (by decide) (by decide))).trans hVd)
        ((congrArg value (hcols 5 (by decide) (by decide))).trans hVy)
        ((congrArg value (hcols 7 (by decide) (by decide))).trans hVp)
        ((congrArg value (hcols 2 (by decide) (by decide))).trans hVm)
        (by rw [hcnt,hVc]) (by omega)
      rwa [hflag,hfound] at hh
    have hinc := incl_cont q want A s z source goal query i depth V hk hcap hW
      hVs hVm hVy hVd hfit P hcont
    rw [he,hlist]
    constructor
    · rintro ⟨a,ha⟩
      have hh := (dec_resume q want inp i b V.tape _ a).mp ha
      by_cases hz : a=0
      · simp only [hf,Bool.false_eq_true,if_false,hz,if_pos rfl] at hh
        obtain ⟨g,f,hg,ht,hf'⟩ := hskip.mp hh
        exact ⟨g,f,.skip hg,ht,hf'⟩
      · simp only [hf,Bool.false_eq_true,if_false,if_neg hz] at hh
        obtain ⟨hw,g,f,hg,ht,hf'⟩ := hinc.mp hh
        refine ⟨g+1,q.observe A goal query || f,.count hw hg,by omega,?_⟩
        rw [show ((q.observe A goal query || f) || B.found) = (f || (q.observe A goal query || B.found)) by ac_rfl]
        exact hf'
    · rintro ⟨g,f,hg,ht,hf'⟩
      cases hg with
      | skip tail =>
        refine ⟨0,(dec_resume q want inp i b V.tape _ 0).mpr ?_⟩
        rw [hf]
        exact hskip.mpr ⟨_,_,tail,ht,hf'⟩
      | @count _ _ g f hw tail =>
        refine ⟨1,(dec_resume q want inp i b V.tape _ 1).mpr ?_⟩
        rw [hf]
        refine hinc.mpr ⟨hw,g,f,tail,by omega,?_⟩
        rw [show (f || (q.observe A goal query || B.found)) = ((q.observe A goal query || f) || B.found) by ac_rfl]
        exact hf'

/-- Exact bounded binary acceptance of one complete prepared-bank
survey, with caller initialization of the counter and flag. -/
theorem compiled_iff {N b W : ℕ} (q : Query) (want : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth expected : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val) (hp : value (column priorSlot B.rows)=expected)
    (hm : value (column indexSlot B.rows)=N) (hc : value (column countSlot B.rows)=0)
    (hf : B.found=false) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    let M := compile (program (driver q want))
    let x := encode (mapConfig (pc (0 : Fin 4)) (start q want 0 i b B.tape))
    (∃ w, Within M inp (2*(2*(b+1+C*W)+1)+1) x w ∧ read (unboundedStep M inp) x w=none) ↔
      Survey (Wide.graphDelta A) source depth (fun x => q.observe A x query)
        (down (ordinalVertex source) N) expected want := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  exact (compiled_driver_iff (k:=2*(b+1+C*W)+1) (driver q want) inp 0 (start q want 0 i b B.tape)).trans
    ((exact_suffix (k:=b+1+C*W) q want A s z source query depth expected N 0 i B
        le_rfl hcap hW hs hd hy hp hm hc (by simp)).trans <| by
      simp only [hf,Bool.or_false,Nat.zero_add]
      constructor
      · rintro ⟨g,f,h,rfl,rfl⟩
        exact h
      · intro h
        exact ⟨expected,want,h,rfl,rfl⟩)

def PreparedAccepts {N b W : ℕ} (q : Query) (want : Bool) (A : Fin N → Fin N → Bool)
    (s z : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) : Prop :=
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let M := compile (program (driver q want))
  let x := encode (mapConfig (pc (0 : Fin 4)) (start q want 0 i b B.tape))
  ∃ w, Within M inp (2*(2*(b+1+C*W)+1)+1) x w ∧ read (unboundedStep M inp) x w=none

/-- One prepared-bank physical round query computes next-layer
membership exactly, provided the caller supplies the true previous
layer cardinality. -/
theorem prepared_edge_iff {N b W : ℕ} (want : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    (hm : value (column indexSlot B.rows)=N) (hc : value (column countSlot B.rows)=0)
    (hf : B.found=false) :
    PreparedAccepts .edge want A s z i B ↔
      (want=true ↔ Walk (Wide.graphDelta A) query (depth+1) source) :=
  (compiled_iff .edge want A s z source query depth _ i B hcap hW hs hd hy hp hm hc hf).trans
    (checked_edge_flag_iff A source query depth want)

/-- The final survey physically certifies target absence under the
same exact prior-count invariant. -/
theorem prepared_target_absent_iff {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source target : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=target.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    (hm : value (column indexSlot B.rows)=N) (hc : value (column countSlot B.rows)=0)
    (hf : B.found=false) :
    PreparedAccepts .target false A s z i B ↔ ¬ Walk (Wide.graphDelta A) target depth source :=
  (compiled_iff .target false A s z source target depth _ i B hcap hW hs hd hy hp hm hc hf).trans
    (checked_target_false_iff A source target depth)

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
