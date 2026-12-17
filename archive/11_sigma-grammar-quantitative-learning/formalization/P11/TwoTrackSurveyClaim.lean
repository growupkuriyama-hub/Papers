import P11.TwoTrackSurveyRegisters

/-! Physical claim of one selected survey vertex. Its setup copies
the odd registers, and first return is exactly a bounded walk.
This is the positive branch of the census, not the skip/count loop. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (marker value)
open Wide (Row Rows column)

abbrev setupSize := 4*Wide.size slots
abbrev claimSize := setupSize+framedSize

def claim : Source claimSize 2 :=
  link (singleChoice (Wide.drive setupDriver) 2) framedWalk (Wide.nodeExit setupExit)
    (fun _ => framedWalk.initial)

def claimExit : Fin claimSize → Bool := finalExit framedExit

def claimStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config claimSize n :=
  mapConfig leftPC (Wide.driveStart setupDriver 0 i (2*(b+1)) t)

structure Bank (N b W : ℕ) where
  tape : ℕ → Symbol
  rows : List (Row slots)
  width : rows.length=W
  left : tape (2*b)=marker
  leftPartner : tape (2*b+1)=marker
  layout : Rows tape (2*(b+1)) rows
  right : tape (2*(b+1+C*rows.length))=marker
  zeroed : value (column (ev zero) rows)=0
  dimension : value (column (ev dim) rows)=N

private theorem setup_resume {n : ℕ} (i : Fin (n+2)) (b : ℕ) (u : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin setupSize) => framedWalk.initial)
      (Wide.driveStart setupDriver 3 i (2*(b+1)) u)=
    framedStart (PreservedStride.laneTape 1 u) i b (PreservedStride.laneTape 0 u) := by
  have he := PreservedStride.reweave u
  change some (some (framedWalk.initial,i,2*(b+1),u))=
    some (some (framedWalk.initial,i,2*(b+1),PreservedStride.weave (PreservedStride.laneTape 0 u)
      (PreservedStride.laneTape 1 u)))
  rw [he]

def claimCost (n W d : ℕ) : ℕ := 3*(4*(slots*W)+3)+1+2*walkCost n W d

/-- The single physical positive branch has a bounded return exactly
when the indexed reachability test for the selected ordinal succeeds. -/
theorem claim_walk_iff {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s z source goal : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hgoal : value (column indexSlot B.rows)=goal.val)
    (hdepth : value (column depthSlot B.rows)=d) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    (∃ (w : List (Fin 2)) (out : Config claimSize (Wide.graphSize s z)),
      w.length≤claimCost (Wide.graphSize s z) W d ∧
      FirstExit claim inp claimExit (claimStart i b B.tape) w out ∧
      BoundedTrace claim inp (2*k+1) (claimStart i b B.tape) w) ↔
        Walk (Wide.graphDelta A) goal d source := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let S := Wide.drive setupDriver
  let init := Wide.driveStart setupDriver 0 i (2*(b+1)) B.tape
  let f : Fin setupSize → Fin framedSize := fun _ => framedWalk.initial
  obtain ⟨w,u,V,hcostW,hfirst,hbound,htape,hcur,htgt,hfuel,_⟩ :=
    setup_prepares_walk inp i b B.tape B.rows source goal d B.left B.leftPartner B.layout
      B.right B.zeroed B.dimension hsrc hgoal hdepth
  have hlen : V.rows.length=W := V.width.trans B.width
  have hfit : Wide.graphSize s z<2^V.rows.length := by rwa [hlen]
  have hh : b+1+C*V.rows.length≤k := by rwa [hlen]
  have hbound' := hbound.mono (show 2*(b+1+C*B.rows.length)≤2*k+1 by rw [B.width]; omega)
  obtain ⟨hf,hb⟩ := hfirst.singleChoice hbound' (0 : Fin 2)
  let aux := PreservedStride.laneTape 1 u
  have he : resumeConfig f (Wide.driveStart setupDriver 3 i (2*(b+1)) u)=framedStart aux i b V.tape := by
    rw [htape]
    exact setup_resume i b u
  constructor
  · rintro ⟨a,out,_,hr,hs⟩
    obtain ⟨p,u',as,a',bs,_,_,h₁,_,h₂,h₃⟩ := hr.sequential_inverse (singleChoice S 2)
      framedWalk (Wide.nodeExit setupExit) framedExit f inp init out a hs
    have hsame := h₁.same_result (fun p a d => by simp [S]) hf
    rw [hsame,he] at h₂ h₃
    exact (framed_return_sound A s z source goal aux i b d V.tape V.rows V.left V.layout V.right hh hfit
      V.zeroed V.dimension hcur htgt hfuel h₂ h₃).1
  · intro h
    obtain ⟨p,v,_,hl,hr,hs⟩ := framed_return_complete A s z source goal aux i b d V.tape V.rows
      V.left V.layout V.right hh hfit V.zeroed V.dimension hcur htgt hfuel h
    have hr' : FirstExit framedWalk inp framedExit
        (resumeConfig f (Wide.driveStart setupDriver 3 i (2*(b+1)) u)) v (framedResult aux p) := he.symm ▸ hr
    have hs' : BoundedTrace framedWalk inp (2*k+1)
        (resumeConfig f (Wide.driveStart setupDriver 3 i (2*(b+1)) u)) v := he.symm ▸ hs
    obtain ⟨hret,htrace⟩ := hf.sequential (singleChoice S 2) framedWalk (Wide.nodeExit setupExit)
      framedExit f inp 0 hr' hb hs'
    rw [hlen] at hl
    rw [B.width] at hcostW
    refine ⟨List.replicate w.length 0++0::v,_,?_,hret,htrace⟩
    simp only [List.length_append,List.length_replicate,List.length_cons,claimCost]
    omega


private def tapeAt {q n : ℕ} : Config q n → Option (ℕ → Symbol)
  | some (some (_,_,_,t)) => some t
  | _ => none

private theorem setup_bank_at_end {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t u : ℕ → Symbol) (rs : List (Row slots))
    (hl : t b=marker) (hw : Rows t (b+1) rs) (hm : t (b+1+slots*rs.length)=marker)
    {w : List (Fin 1)}
    (h : FirstExit (Wide.drive setupDriver) input (Wide.nodeExit setupExit)
      (Wide.driveStart setupDriver 0 i (b+1) t) w (Wide.driveStart setupDriver 3 i (b+1) u)) :
    Rows u (b+1) (prepared rs) ∧ (∀ p, p≤b ∨ b+slots*rs.length<p → u p=t p) := by
  obtain ⟨w',v,_,h',_,hv,hf⟩ := setup_replay input i b t rs hl hw hm
  have hh := h.same_result (fun p a d => by rw [Subsingleton.elim a d]) h'
  have hq : u=v := by
    simpa [tapeAt,Wide.driveStart,mapConfig,Wide.active] using congrArg tapeAt hh
  subst v
  exact ⟨hv,hf⟩

private theorem even_zip_column {D : ℕ} (p : Fin D) (xs ys : List (Row D))
    (hl : xs.length=ys.length) :
    column (PreservedStride.laneCol 0 p) (List.zipWith PreservedStride.mergeRow xs ys)=column p xs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      change PreservedStride.mergeRow x y (PreservedStride.laneCol 0 p)::
        column (PreservedStride.laneCol 0 p) (List.zipWith PreservedStride.mergeRow xs ys)=x p::column p xs
      rw [PreservedStride.merge_even,ih ys (by simpa using hl)]

/-- A returned claim preserves every live odd register and the
allocation of the wider bank, for arbitrary choices. It returns
exactly at the even left delimiter, ready for the increment phase. -/
theorem claim_bank_at_return {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s z source goal : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hgoal : value (column indexSlot B.rows)=goal.val)
    (hdepth : value (column depthSlot B.rows)=d)
    {w : List (Fin 2)} {out : Config claimSize (Wide.graphSize s z)}
    (hf : FirstExit claim (Wide.graphInput (Wide.graphArc A) s z) claimExit (claimStart i b B.tape) w out)
    (hs : BoundedTrace claim (Wide.graphInput (Wide.graphArc A) s z) (2*k+1) (claimStart i b B.tape) w) :
    Walk (Wide.graphDelta A) goal d source ∧
      ∃ (i' : Fin (Wide.graphSize s z+2)) (B' : Bank N b W),
        out=some (some (rightPC framedPC,i',2*b,B'.tape)) ∧
        (∀ p, column (od p) B'.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let S := Wide.drive setupDriver
  let init := Wide.driveStart setupDriver 0 i (2*(b+1)) B.tape
  let f : Fin setupSize → Fin framedSize := fun _ => framedWalk.initial
  obtain ⟨w',u,V,_,hfirst,hbound,htape,hcur,htgt,hfuel,_⟩ :=
    setup_prepares_walk inp i b B.tape B.rows source goal d B.left B.leftPartner B.layout
      B.right B.zeroed B.dimension hsrc hgoal hdepth
  have hlen : V.rows.length=W := V.width.trans B.width
  have hfit : Wide.graphSize s z<2^V.rows.length := by rwa [hlen]
  have hh : b+1+C*V.rows.length≤k := by rwa [hlen]
  have hbound' := hbound.mono (show 2*(b+1+C*B.rows.length)≤2*k+1 by rw [B.width]; omega)
  obtain ⟨hfirst',_⟩ := hfirst.singleChoice hbound' (0 : Fin 2)
  let aux := PreservedStride.laneTape 1 u
  have he : resumeConfig f (Wide.driveStart setupDriver 3 i (2*(b+1)) u)=framedStart aux i b V.tape := by
    rw [htape]
    exact setup_resume i b u
  obtain ⟨p,u',as,a',bs,_,rfl,h₁,_,h₂,h₃⟩ := hf.sequential_inverse (singleChoice S 2)
    framedWalk (Wide.nodeExit setupExit) framedExit f inp init out w hs
  have hsame := h₁.same_result (fun p a d => by simp [S]) hfirst'
  rw [hsame,he] at h₂ h₃
  have hwalk := (framed_return_sound A s z source goal aux i b d V.tape V.rows V.left V.layout V.right
    hh hfit V.zeroed V.dimension hcur htgt hfuel h₂ h₃).1
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend : 2*b+1+1+slots*B.rows.length=2*(b+1+C*B.rows.length) := by
    change 2*b+1+1+(2*C)*B.rows.length=2*(b+1+C*B.rows.length)
    ring
  have hh' : FirstExit S inp (Wide.nodeExit setupExit)
      (Wide.driveStart setupDriver 0 i (2*b+1+1) B.tape) w'
      (Wide.driveStart setupDriver 3 i (2*b+1+1) u) := by rw [hpos]; exact hfirst
  obtain ⟨hw,houtside⟩ := setup_bank_at_end inp i (2*b+1) B.tape u B.rows B.leftPartner
    (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right) hh'
  rw [hpos] at hw
  let ys := (prepared B.rows).map (PreservedStride.laneRow (1 : Fin 2))
  have haux : Rows aux (b+1) ys := PreservedStride.split_bank hw 1
  have hy : ys.length=W := by simp [ys,B.width]
  let V' : BankAt N b W := ⟨V.tape,V.rows,hlen,V.left,V.layout,V.right,V.zeroed,V.dimension,V.current⟩
  obtain ⟨i',U,hu,hurs,_⟩ := framed_banks_at_return A s z aux ys haux hy i V' hk hcap h₂ h₃
  let rows := List.zipWith PreservedStride.mergeRow U.rows ys
  let v := PreservedStride.weave U.tape aux
  have hlen' : rows.length=W := by simp [rows,U.width,hy]
  have hleft : v (2*b)=marker := (PreservedStride.weave_even U.tape aux b).trans U.left
  have hleft' : v (2*b+1)=marker := by
    rw [show v (2*b+1)=aux b from PreservedStride.weave_odd U.tape aux b]
    exact (houtside _ (.inl le_rfl)).trans B.leftPartner
  have hright' : v (2*(b+1+C*rows.length))=marker := by
    rw [hlen',←U.width]
    exact (PreservedStride.weave_even U.tape aux _).trans U.right
  have hzero : value (column (ev zero) rows)=0 := by
    rw [show column (ev zero) rows=column zero U.rows from even_zip_column zero U.rows ys (U.width.trans hy.symm)]
    exact U.zeroed
  have hdim : value (column (ev dim) rows)=N := by
    rw [show column (ev dim) rows=column dim U.rows from even_zip_column dim U.rows ys (U.width.trans hy.symm)]
    exact U.dimension
  let ready : Bank N b W := ⟨v,rows,hlen',hleft,hleft',hurs,hright',hzero,hdim⟩
  refine ⟨hwalk,i',ready,by rw [hu]; rfl,?_⟩
  intro j
  change column (od j) rows=column (od j) B.rows
  rw [show column (od j) rows=column j ys from PreservedStride.odd_column_saved _ _ _ (U.width.trans hy.symm),
    show column j ys=column (od j) (prepared B.rows) from lane_column ..,
    prepared_keeps_odd]

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
