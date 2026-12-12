import P11.TwoTrackFramedWalk
import P11.TwoTrackCommandBoundary
import Mathlib.Tactic.FinCases

/-! Proven even-bank frame across a successful walk call. This tracks
the concrete final configuration, so the next survey iteration can
reuse the allocation rather than assuming a freshly initialized tape. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open CommandLoop
open Counter (marker value)
open Wide (Rows Row column)

structure BankAt (N b W : ℕ) where
  tape : ℕ → Symbol
  rows : List (Row C)
  width : rows.length=W
  left : tape b=marker
  layout : Rows tape (b+1) rows
  right : tape (b+1+C*rows.length)=marker
  zeroed : value (column zero rows)=0
  dimension : value (column dim rows)=N
  current : value (column rowSlot rows)<N

def BankAt.row {N b W : ℕ} (B : BankAt N b W) : Fin N :=
  ⟨value (column rowSlot B.rows),B.current⟩

private def retained {N b W : ℕ} (B : BankAt N b W)
    (v : ℕ → Symbol) (rs : List (Row C)) (hr : Rows v (b+1) rs) (hl : rs.length=B.rows.length)
    (hout : ∀ p, p≤b ∨ b+C*B.rows.length<p → v p=B.tape p)
    (hz : column zero rs=column zero B.rows) (hN : column dim rs=column dim B.rows)
    (hc : value (column rowSlot rs)<N) : BankAt N b W where
  tape := v
  rows := rs
  layout := hr
  width := hl.trans B.width
  left := (hout b (.inl le_rfl)).trans B.left
  right := by rw [hl,hout _ (.inr (by omega))]; exact B.right
  zeroed := (congrArg value hz).trans B.zeroed
  dimension := (congrArg value hN).trans B.dimension
  current := hc

private theorem add_last {q c n : ℕ} {M : Source q c} {inp : Fin n → Bool} {e : Fin q → Bool}
    {s t : Config q n} {w : List (Fin c)} {a : Fin c}
    (h : BeforeExit M inp e s w t) (he : atExit e t=false) (ha : step M inp t a=none) :
    BeforeExit M inp e s (w++[a]) none := by
  induction h with
  | nil => exact .cons he (ha.symm ▸ BeforeExit.nil none)
  | cons hf _ ih => exact .cons hf (ih he ha)

private theorem no_inside {N b W n k : ℕ} (inp : Fin n → Bool) (p : Fin 3) (i : Fin (n+2))
    (B : BankAt N b W) {w : List (Fin 2)}
    (hk : b+1+C*W≤k)
    (he : BeforeExit (walkDriver.cmd p) inp (walkDriver.exit p) (siteStart p i b B.tape) w none) : False := by
  have hwb : b+1+C*B.rows.length≤k := by rwa [B.width]
  have hArith (p : Fin 3) (op : Wide.Command C) (hb : walkBlock p=arithmeticBlock op)
      (he' : BeforeExit (walkDriver.cmd p) inp (walkDriver.exit p) (siteStart p i b B.tape) w none) : False := by
    obtain ⟨u,z,_,h,_,_,_⟩ := arith_padded_first inp p op hb i b B.tape B.rows B.left B.layout B.right hwb
    exact h.before_not_accepted (arithBlind inp p op hb) he' rfl
  fin_cases p
  · exact hArith 0 decrement decBlock he
  · have hp : siteStart 1 i b B.tape=mapConfig (Fin.castLE (fits_walkBlock 1)) (advanceStart i b B.tape) := rfl
    have hh := he.replay
    change read (step (walkDriver.cmd 1) inp) (siteStart 1 i b B.tape) w=none at hh
    rw [show walkDriver.cmd 1=pad (fits_walkBlock 1) (walkBlock 1).source from rfl,hp,pad_replay,mapConfig_none] at hh
    exact noAccept_read advance advance_noAccept inp _ w (by simp [advanceStart,mapConfig,entry]) hh
  · exact hArith 2 compareTarget cmpBlock he

private theorem arith_return_bank {N b W n k : ℕ} (inp : Fin n → Bool) (p : Fin 3)
    (op : Wide.Command C) (he : walkBlock p=arithmeticBlock op) (i : Fin (n+2))
    (B : BankAt N b W) (hk : b+1+C*W≤k)
    (hz : zero≠op.dst) (hd : dim≠op.dst) (hc : rowSlot≠op.dst)
    {r : Config walkControlSize n} {w : List (Fin 2)}
    (h : FirstExit (walkDriver.cmd p) inp (walkDriver.exit p) (siteStart p i b B.tape) w r) :
    ∃ B' : BankAt N b W, r=arithReturn p op he (op.effect B.rows).1 i b B'.tape := by
  obtain ⟨u,z,_,hf,_,hr,hf'⟩ := arith_padded_first inp p op he i b B.tape B.rows B.left B.layout B.right
    (show b+1+C*B.rows.length≤k by rwa [B.width])
  let ws := (op.effect B.rows).2
  have hl : ws.length=B.rows.length := Wide.eval_length ..
  have hz' : column zero ws=column zero B.rows := Wide.other_column _ _ _ _ _ _ hz
  have hd' : column dim ws=column dim B.rows := Wide.other_column _ _ _ _ _ _ hd
  have hc' : column rowSlot ws=column rowSlot B.rows := Wide.other_column _ _ _ _ _ _ hc
  have hpos : value (column rowSlot ws)<N := by rw [hc']; exact B.current
  exact ⟨retained B u ws hr hl hf' hz' hd' hpos,h.same_result (arithBlind inp p op he) hf⟩

private theorem dec_switch {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (u : ℕ → Symbol)
    (f : Bool) (a : Fin 2) :
    let p : Fin 3 := if f then 2 else 1
    resume walkDriver inp 0 (arithReturn 0 decrement decBlock f i b u) a=.regular p (siteStart p i b u) := by
  cases f <;> simp [arithReturn,walkDriver,blocks,resume,arithmeticBlock,Wide.active,mapConfig,
    walkBranch,move,moveNat,siteStart,flagLabel]

private theorem cmp_switch {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (u : ℕ → Symbol)
    (f : Bool) (a : Fin 2) :
    resume walkDriver inp 2 (arithReturn 2 compareTarget cmpBlock f i b u) a=(if f then .reject else .accept) := by
  cases f <;> simp [arithReturn,walkDriver,blocks,resume,arithmeticBlock,Wide.active,mapConfig,walkBranch,flagLabel]

private theorem adv_switch {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (u : ℕ → Symbol)
    (f : Bool) (a : Fin 2) :
    resume walkDriver inp 1 (advPadded (mapConfig rightPC (commitReturn f i b u))) a =
      .regular 0 (siteStart 0 i b u) := by
  simp [advPadded,walkDriver,blocks,resume,advanceBlock,commitReturn,Wide.active,mapConfig,rightPC,
    advanceExit,finalExit,Wide.exit,walkBranch,move,moveNat,siteStart]

private theorem advance_return_bank {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (B : BankAt N b W)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s t<2^W)
    {r : Config walkControlSize (Wide.graphSize s t)} {w : List (Fin 2)}
    (h : FirstExit (walkDriver.cmd 1) (Wide.graphInput (Wide.graphArc A) s t) (walkDriver.exit 1)
      (siteStart 1 i b B.tape) w r)
    (hsp : BoundedTrace (walkDriver.cmd 1) (Wide.graphInput (Wide.graphArc A) s t) k (siteStart 1 i b B.tape) w) :
    ∃ (i' : Fin (Wide.graphSize s t+2)) (B' : BankAt N b W) (f : Bool),
      r=advPadded (mapConfig rightPC (commitReturn f i' b B'.tape)) := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  have hq : (walkDriver.cmd (1 : Fin 3))=pad (fits_walkBlock 1) (walkBlock 1).source := rfl
  have he : walkDriver.exit (1 : Fin 3)=padExit (walkBlock 1).exit := by
    funext q; exact pad_returned_isSome (walkBlock 1).returned q
  have hs : siteStart 1 i b B.tape=mapConfig (Fin.castLE (fits_walkBlock 1))
      (advanceStart i b B.tape) := rfl
  rw [hq,he,hs] at h
  obtain ⟨u,rfl,hu⟩ := pad_first_inverse (fits_walkBlock 1) (walkBlock 1).source inp (walkBlock 1).exit
    _ _ _ h
  rw [hq,hs,pad_bounded_iff] at hsp
  obtain ⟨col,v,ws,f,_,rfl,hrows,hlen,hnum,hkeep,hframe⟩ :=
    advance_exact_within (Wide.graphArc A) s t B.row i b B.tape B.rows B.zeroed rfl B.dimension
      (by rwa [B.width]) B.left B.layout B.right (by rwa [B.width])
      (by simpa only [advBlock,advanceBlock_exit] using hu) hsp
  have hz : column zero ws=column zero B.rows := hkeep zero (by decide) (by decide) (by decide) (by decide)
  have hN : column dim ws=column dim B.rows := hkeep dim (by decide) (by decide) (by decide) (by decide)
  exact ⟨Wide.graphDataAt s t B.row col,retained B v ws hrows hlen hframe hz hN (hnum ▸ col.isLt),f,rfl⟩

/-- On every successful path, the preacceptance work head is the
left delimiter of an intact bank of the original width. The caller
may reuse that allocation in the next survey step. -/
theorem pending_walk_bank {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N)
    {p : Fin 3} {x : Config walkControlSize (Wide.graphSize s t)}
    {last : Config coreSize (Wide.graphSize s t)}
    (h : Pending walkDriver (Wide.graphInput (Wide.graphArc A) s t) k last p x)
    (i : Fin (Wide.graphSize s t+2)) (B : BankAt N b W) (hx : x=siteStart p i b B.tape)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s t<2^W) :
    ∃ (i' : Fin (Wide.graphSize s t+2)) (B' : BankAt N b W),
      last=mapConfig (pc (2 : Fin 3)) (arithReturn 2 compareTarget cmpBlock false i' b B'.tape) := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  induction h generalizing i B with
  | @inside p x r w a hpre _ hnr ha _ =>
    subst x
    exact (no_inside inp p i B hk (add_last hpre hnr ha)).elim
  | @final p x r w a hfirst hs hnext hlast =>
    subst x
    fin_cases p
    · obtain ⟨B',rfl⟩ := arith_return_bank inp 0 decrement decBlock i B hk (by decide) (by decide) (by decide) hfirst
      change resume walkDriver inp 0 (arithReturn 0 decrement decBlock (decrement.effect B.rows).1 i b B'.tape) a=.accept at hnext
      rw [dec_switch] at hnext
      cases hnext
    · obtain ⟨i',B',f,rfl⟩ := advance_return_bank A s t i B hk hcap hfirst hs
      change resume walkDriver inp 1 (advPadded (mapConfig rightPC (commitReturn f i' b B'.tape))) a=.accept at hnext
      rw [adv_switch] at hnext
      cases hnext
    · obtain ⟨B',rfl⟩ := arith_return_bank inp 2 compareTarget cmpBlock i B hk (by decide) (by decide) (by decide) hfirst
      change resume walkDriver inp 2 (arithReturn 2 compareTarget cmpBlock (compareTarget.effect B.rows).1 i b B'.tape) a=.accept at hnext
      rw [cmp_switch] at hnext
      cases hf : (compareTarget.effect B.rows).1 with
      | false => exact ⟨i,B',by simpa only [hf] using hlast⟩
      | true => simp [hf] at hnext
  | @next p x r w a q u hfirst hs hnext _ ih =>
    subst x
    fin_cases p
    · obtain ⟨B',rfl⟩ := arith_return_bank inp 0 decrement decBlock i B hk (by decide) (by decide) (by decide) hfirst
      change resume walkDriver inp 0 (arithReturn 0 decrement decBlock (decrement.effect B.rows).1 i b B'.tape) a=.regular q u at hnext
      rw [dec_switch] at hnext
      cases hnext
      exact ih i B' rfl
    · obtain ⟨i',B',f,rfl⟩ := advance_return_bank A s t i B hk hcap hfirst hs
      change resume walkDriver inp 1 (advPadded (mapConfig rightPC (commitReturn f i' b B'.tape))) a=.regular q u at hnext
      rw [adv_switch] at hnext
      cases hnext
      exact ih i' B' rfl
    · obtain ⟨B',rfl⟩ := arith_return_bank inp 2 compareTarget cmpBlock i B hk (by decide) (by decide) (by decide) hfirst
      change resume walkDriver inp 2 (arithReturn 2 compareTarget cmpBlock (compareTarget.effect B.rows).1 i b B'.tape) a=.regular q u at hnext
      rw [cmp_switch] at hnext
      cases hf : (compareTarget.effect B.rows).1 <;> simp [hf] at hnext


private theorem prefix_trace {q c n k : ℕ} {M : Source q c} {inp : Fin n → Bool}
    {s : Config q n} {w z : List (Fin c)} (h : BoundedTrace M inp k s (w++z)) : BoundedTrace M inp k s w := by
  induction w generalizing s with
  | nil => exact .nil h.initial_head_le
  | cons a w ih =>
    cases h with
    | cons hp ht => exact .cons hp (ih ht)

def framedPC : Fin framedSize := (RowStride.codec (coreSize+1)).symm
  (RowStride.entry (AcceptReturn.returnPC (q:=coreSize)))

/-- The re-entrant caller gets the same allocated wide bank back:
width, the even markers and the complete auxiliary tape are intact.
The cursor is at the even left delimiter. -/
theorem framed_banks_at_return {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N)
    (aux : ℕ → Symbol) (as : List (Row C)) (ha : Rows aux (b+1) as) (hal : as.length=W)
    (i : Fin (Wide.graphSize s t+2)) (B : BankAt N b W) (hk : b+1+C*W≤k)
    (hcap : Wide.graphSize s t<2^W)
    {v : Config framedSize (Wide.graphSize s t)} {w : List (Fin 2)}
    (hf : FirstExit framedWalk (Wide.graphInput (Wide.graphArc A) s t) framedExit
      (framedStart aux i b B.tape) w v)
    (hs : BoundedTrace framedWalk (Wide.graphInput (Wide.graphArc A) s t) (2*k+1)
      (framedStart aux i b B.tape) w) :
    ∃ (i' : Fin (Wide.graphSize s t+2)) (B' : BankAt N b W), v=some (some (framedPC,i',2*b,PreservedStride.weave B'.tape aux)) ∧
      Rows (PreservedStride.weave B'.tape aux) (2*(b+1)) (List.zipWith PreservedStride.mergeRow B'.rows as) ∧
      (∀ p, (PreservedStride.weave B'.tape aux) (2*p+1)=aux p) := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  let start := mapConfig (pc (0 : Fin 3)) (walkStart i b B.tape)
  obtain ⟨u,z,hv,_,he,hb⟩ := PreservedStride.first_inverse returnWalk inp AcceptReturn.exit aux
    (mapConfig leftPC start) v w hf hs
  have hp : start≠none := by simp [start,walkStart,mapConfig]
  obtain ⟨pre,a,last,rfl,hu,hr,hl,ha',ht⟩ :=
    AcceptReturn.to_acceptance (program walkDriver) inp start u z hp he hb
  have h := pending_of_boundary walkDriver inp 0 (walkStart i b B.tape) last pre a hl ha' (prefix_trace ht) hr
  obtain ⟨i',B',hret⟩ := pending_walk_bank A s t h i B rfl hk hcap
  refine ⟨i',B',?_,PreservedStride.woven_rows B'.layout ha (B'.width.trans hal.symm),?_⟩
  · rw [hv,hu,hret]
    rfl
  · exact PreservedStride.weave_odd B'.tape aux

end P11.Complexity.WorkTape.TwoTrack.Outgoing
