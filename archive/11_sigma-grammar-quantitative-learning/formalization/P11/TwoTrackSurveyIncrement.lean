import P11.TwoTrackSurveyClaim

/-! A survey may increment its count only after a successful claim
returns. The two-cell entry adjustment follows the two physical
left delimiters. All other odd registers survive the increment. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (marker value)
open Wide (Row Rows column)

def enterBump : Source 3 2 where
  initial := 0
  action p _ t _ := if p=0 then .next 1 t .stay .right
    else if p=1 then .next 2 t .stay .right else .next 2 t .stay .stay

def atPayload (p : Fin 3) : Bool := p==2
def bumpCore : Source (Wide.size slots) 2 := incrementTotal.macro
abbrev bumpSize := 3+Wide.size slots
def bump : Source bumpSize 2 :=
  link enterBump bumpCore atPayload (fun _ => bumpCore.initial)
def bumpExit : Fin bumpSize → Bool := finalExit (Wide.exit (C:=slots))

def bumpStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config bumpSize n :=
  mapConfig leftPC (some (some ((0 : Fin 3),i,2*b,t)))

def bumpDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config bumpSize n :=
  mapConfig rightPC (Wide.active (Wide.done (C:=slots) false) i (2*b+1) t)

private theorem two_entry {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (hk : 2*(b+1)≤k) :
    FirstExit enterBump inp atPayload (some (some ((0 : Fin 3),i,2*b,t))) [0,0]
      (some (some ((2 : Fin 3),i,2*(b+1),t))) ∧
    BoundedTrace enterBump inp k (some (some ((0 : Fin 3),i,2*b,t))) [0,0] := by
  have h0 : step enterBump inp (some (some ((0 : Fin 3),i,2*b,t))) 0=
      some (some ((1 : Fin 3),i,2*b+1,t)) := by simp [step,enterBump,move,moveNat,Counter.put_same]
  have h1 : step enterBump inp (some (some ((1 : Fin 3),i,2*b+1,t))) 0=
      some (some ((2 : Fin 3),i,2*(b+1),t)) := by
    rw [show 2*(b+1)=2*b+1+1 by omega]
    simp [step,enterBump,move,moveNat,Counter.put_same,show (1 : Fin 3)≠0 by decide]
  constructor
  · apply FirstExit.more (by rfl)
    rw [h0]
    apply FirstExit.more (by rfl)
    rw [h1]
    exact .done rfl
  · apply BoundedTrace.cons (show 2*b≤k from by omega)
    rw [h0]
    apply BoundedTrace.cons (show 2*b+1≤k from by omega)
    rw [h1]
    exact .nil hk

theorem bump_replay {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W)
    (hk : 2*(b+1+C*W)≤k) (hfit : value (column countSlot B.rows)+1<2^W) :
    ∃ u w, w.length≤4*(slots*W)+5 ∧
      FirstExit bump inp bumpExit (bumpStart i b B.tape) w (bumpDone i b u) ∧
      BoundedTrace bump inp k (bumpStart i b B.tape) w ∧
      Rows u (2*(b+1)) (incrementTotal.effect B.rows).2 ∧
      (∀ p, p≤2*b+1 ∨ 2*b+1+slots*W<p → u p=B.tape p) := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend : 2*b+1+1+slots*B.rows.length=2*(b+1+C*B.rows.length) := by
    change 2*b+1+1+(2*C)*B.rows.length=2*(b+1+C*B.rows.length)
    ring
  obtain ⟨w,u,hcost,hf,hs,hu,hout⟩ := Wide.bank_first_exit .add (ev zero) countSlot true (0 : Fin 2)
    inp i (2*b+1) B.tape B.rows B.leftPartner (by rw [hpos]; exact B.layout)
      (by rw [hend]; exact B.right)
  have hflag := (total_increment B.rows B.zeroed (by rwa [B.width])).1
  change (Wide.evaluate .add (ev zero) countSlot true B.rows).1=false at hflag
  rw [hflag,hpos] at hf
  rw [hend,B.width,hpos] at hs
  rw [B.width] at hcost hout
  obtain ⟨he,hs0⟩ := two_entry (k:=k) inp i b B.tape (by omega)
  obtain ⟨hret,htrace⟩ := he.sequential enterBump bumpCore atPayload (Wide.exit (C:=slots))
    (fun _ => bumpCore.initial) inp 0 hf hs0 (hs.mono hk)
  exact ⟨u,[0,0]++0::w,by simp; omega,hret,htrace,by rwa [hpos] at hu,hout⟩

private theorem bump_blind {n : ℕ} (inp : Fin n → Bool) (p : Config bumpSize n) (a d : Fin 2) :
    step bump inp p a=step bump inp p d := by
  rcases p with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,bump,link]
  cases h : finSumFinEquiv.symm p <;> rfl

private def bumped_bank {N b W : ℕ} (B : Bank N b W) (u : ℕ → Symbol)
    (hu : Rows u (2*(b+1)) (incrementTotal.effect B.rows).2)
    (hf : ∀ p, p≤2*b+1 ∨ 2*b+1+slots*W<p → u p=B.tape p) :
    Bank N b W := by
  let ws := (incrementTotal.effect B.rows).2
  have he : ws.length=B.rows.length := Wide.eval_length ..
  have hright : 2*b+1+slots*W<2*(b+1+C*ws.length) := by
    rw [he,B.width]
    change 2*b+1+(2*C)*W<2*(b+1+C*W)
    rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_add]
    omega
  exact ⟨u,ws,he.trans B.width,(hf _ (.inl (by omega))).trans B.left,
    (hf _ (.inl le_rfl)).trans B.leftPartner,hu,
    (hf _ (.inr hright)).trans (by rw [he]; exact B.right),
    (congrArg value (Wide.other_column .add (ev zero) countSlot (ev zero) true B.rows (by decide))).trans B.zeroed,
    (congrArg value (Wide.other_column .add (ev zero) countSlot (ev dim) true B.rows (by decide))).trans B.dimension⟩

theorem bump_bank {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W)
    (hk : 2*(b+1+C*W)≤k) (hfit : value (column countSlot B.rows)+1<2^W)
    {w : List (Fin 2)} {out : Config bumpSize n}
    (h : FirstExit bump inp bumpExit (bumpStart i b B.tape) w out) :
    ∃ B' : Bank N b W, out=bumpDone i b B'.tape ∧
      value (column countSlot B'.rows)=value (column countSlot B.rows)+1 ∧
      (∀ p, p≠countSlot → column p B'.rows=column p B.rows) := by
  obtain ⟨u,v,_,he,_,hu,hf⟩ := bump_replay inp i B hk hfit
  let B' := bumped_bank B u hu hf
  refine ⟨B',h.same_result (bump_blind inp) he,?_,?_⟩
  · exact (total_increment B.rows B.zeroed (by rwa [B.width])).2
  · intro p hp
    exact Wide.other_column .add (ev zero) countSlot p true B.rows hp

abbrev includeSize := claimSize+bumpSize
def includeVertex : Source includeSize 2 := link claim bump claimExit (fun _ => bump.initial)
def includeExit : Fin includeSize → Bool := finalExit bumpExit


def includeStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config includeSize n :=
  mapConfig leftPC (claimStart i b t)

def includeDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config includeSize n :=
  mapConfig rightPC (bumpDone i b t)

def includeCost (n W d : ℕ) : ℕ := claimCost n W d+4*(slots*W)+6

private theorem include_post_start {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin claimSize) => bump.initial)
      (some (some (rightPC framedPC,i,2*b,t)))=bumpStart i b t := rfl

/-- Every successful positive iteration must have a valid walk before
updating the total. The next ordinal and all other odd registers are
unchanged. This excludes spurious counts even for arbitrary choices. -/
theorem include_return_sound {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s z source goal : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hgoal : value (column indexSlot B.rows)=goal.val)
    (hdepth : value (column depthSlot B.rows)=d)
    (hfit : value (column countSlot B.rows)+1<2^W)
    {w : List (Fin 2)} {out : Config includeSize (Wide.graphSize s z)}
    (hf : FirstExit includeVertex (Wide.graphInput (Wide.graphArc A) s z) includeExit
      (includeStart i b B.tape) w out)
    (hs : BoundedTrace includeVertex (Wide.graphInput (Wide.graphArc A) s z) (2*k+1)
      (includeStart i b B.tape) w) :
    Walk (Wide.graphDelta A) goal d source ∧
      ∃ (i' : Fin (Wide.graphSize s z+2)) (B' : Bank N b W),
        out=includeDone i' b B'.tape ∧
        value (column countSlot B'.rows)=value (column countSlot B.rows)+1 ∧
        (∀ p, od p≠countSlot → column (od p) B'.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨p,u,a,_,w',_,rfl,h,ht,hb,_⟩ := hf.sequential_inverse claim bump claimExit bumpExit
    (fun _ => bump.initial) inp _ _ _ hs
  obtain ⟨hw,i',C',hp,hc⟩ := claim_bank_at_return A s z source goal i B d hk hcap hsrc hgoal hdepth h ht
  rw [hp,include_post_start] at hb
  have hval : column countSlot C'.rows=column countSlot B.rows := hc (3 : Fin C)
  have hr : value (column countSlot C'.rows)+1<2^W := by rwa [hval]
  obtain ⟨B',rfl,hcount,hkeep⟩ := bump_bank (k:=2*k+1) inp i' C' (by omega) hr hb
  refine ⟨hw,i',B',rfl,?_,fun p hp => (hkeep _ hp).trans (hc p)⟩
  rwa [hval] at hcount

/-- Every indexed success gives a physical inclusion branch, with its
actual setup, walk and increment time counted. -/
theorem include_return_complete {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s z source goal : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hgoal : value (column indexSlot B.rows)=goal.val)
    (hdepth : value (column depthSlot B.rows)=d)
    (hfit : value (column countSlot B.rows)+1<2^W)
    (h : Walk (Wide.graphDelta A) goal d source) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (out : Config includeSize (Wide.graphSize s z)),
      w.length≤ includeCost (Wide.graphSize s z) W d ∧
      FirstExit includeVertex inp includeExit (includeStart i b B.tape) w out ∧
      BoundedTrace includeVertex inp (2*k+1) (includeStart i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,v,hw,hr,hs⟩ := (claim_walk_iff A s z source goal i B d hk hcap hsrc hgoal hdepth).mpr h
  obtain ⟨_,i',C',hv,hc⟩ := claim_bank_at_return A s z source goal i B d hk hcap hsrc hgoal hdepth hr hs
  have hval : column countSlot C'.rows=column countSlot B.rows := hc (3 : Fin C)
  have hc' : value (column countSlot C'.rows)+1<2^W := by rwa [hval]
  obtain ⟨u,w',hcost,he,hsp,_,_⟩ := bump_replay (k:=2*k+1) inp i' C' (by omega) hc'
  have hb : resumeConfig (fun (_ : Fin claimSize) => bump.initial) v=bumpStart i' b C'.tape := by
    rw [hv]
    exact include_post_start i' b C'.tape
  obtain ⟨hret,htrace⟩ := hr.sequential claim bump claimExit bumpExit (fun _ => bump.initial) inp 0
    (hb.symm ▸ he) hs (hb.symm ▸ hsp)
  refine ⟨w++0::w',includeDone i' b u,?_,hret,htrace⟩
  simp only [List.length_append,List.length_cons,includeCost]
  omega

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
