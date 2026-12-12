import P11.TwoTrackWalkFrame
import P11.TwoTrackDriverFirstExit

/-! Sixteen-column layout for the first physical census stage. A
claimed vertex copies three live odd registers to the even walk
bank; no caller value is consumed by preparation or the walk. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value marker)
open Wide (Row Rows column)

abbrev slots := 2*C
def ev (p : Fin C) : Fin slots := PreservedStride.laneCol 0 p
def od (p : Fin C) : Fin slots := PreservedStride.laneCol 1 p

def sourceSlot : Fin slots := od 0
def depthSlot : Fin slots := od 1
def indexSlot : Fin slots := od 2
def countSlot : Fin slots := od 3
def flagSlot : Fin slots := od 4
def querySlot : Fin slots := od 5
def roundSlot : Fin slots := od 6
def priorSlot : Fin slots := od 7

theorem odd_even_disjoint (p q : Fin C) : od p≠ev q := by
  intro h
  have h' : 2*p.val+1=2*q.val := congrArg Fin.val h
  omega

def prepare0 (rs : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy sourceSlot (ev rowSlot) false rs).2
def prepare1 (rs : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy depthSlot (ev fuel) false (prepare0 rs)).2
def prepared (rs : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy indexSlot (ev target) false (prepare1 rs)).2

@[simp] theorem prepared_width (rs : List (Row slots)) : (prepared rs).length=rs.length := by
  simp [prepared,prepare1,prepare0]

theorem prepared_keeps (rs : List (Row slots)) (p : Fin slots)
    (h₁ : p≠ev rowSlot) (h₂ : p≠ev fuel) (h₃ : p≠ev target) :
    column p (prepared rs)=column p rs := by
  rw [prepared,Wide.other_column .copy indexSlot _ p false _ h₃,
    prepare1,Wide.other_column .copy depthSlot _ p false _ h₂,
    prepare0,Wide.other_column .copy sourceSlot _ p false _ h₁]

theorem prepared_keeps_odd (rs : List (Row slots)) (p : Fin C) :
    column (od p) (prepared rs)=column (od p) rs :=
  prepared_keeps rs _ (odd_even_disjoint p _) (odd_even_disjoint p _) (odd_even_disjoint p _)

theorem prepared_source (rs : List (Row slots)) : column (ev rowSlot) (prepared rs)=column sourceSlot rs := by
  rw [prepared,Wide.other_column .copy indexSlot _ (ev rowSlot) false _ (by decide),
    prepare1,Wide.other_column .copy depthSlot _ (ev rowSlot) false _ (by decide),
    prepare0,Wide.copy_destination]

theorem prepared_depth (rs : List (Row slots)) : column (ev fuel) (prepared rs)=column depthSlot rs := by
  rw [prepared,Wide.other_column .copy indexSlot _ (ev fuel) false _ (by decide),prepare1,Wide.copy_destination,
    prepare0,Wide.other_column .copy sourceSlot _ depthSlot false _ (by decide)]

theorem prepared_goal (rs : List (Row slots)) : column (ev target) (prepared rs)=column indexSlot rs := by
  rw [prepared,Wide.copy_destination,prepare1,Wide.other_column .copy depthSlot _ indexSlot false _ (by decide),
    prepare0,Wide.other_column .copy sourceSlot _ indexSlot false _ (by decide)]

def setupDriver : Wide.Driver slots 4 1 where
  entry := 0
  cmd p := if p=0 then ⟨.copy,sourceSlot,ev rowSlot,false⟩
    else if p=1 then ⟨.copy,depthSlot,ev fuel,false⟩ else ⟨.copy,indexSlot,ev target,false⟩
  branch p _ _ _ := .next (p+1) .stay

def setupExit (p : Fin 4) : Bool := p==3

theorem setup_replay {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (rs : List (Row slots)) (hl : t b=marker) (hr : Rows t (b+1) rs)
    (hm : t (b+1+slots*rs.length)=marker) :
    ∃ w u, w.length≤3*(4*(slots*rs.length)+3) ∧
      FirstExit (Wide.drive setupDriver) input (Wide.nodeExit setupExit)
        (Wide.driveStart setupDriver 0 i (b+1) t) w (Wide.driveStart setupDriver 3 i (b+1) u) ∧
      BoundedTrace (Wide.drive setupDriver) input (b+1+slots*rs.length)
        (Wide.driveStart setupDriver 0 i (b+1) t) w ∧
      Rows u (b+1) (prepared rs) ∧
      (∀ p, p≤b ∨ b+slots*rs.length<p → u p=t p) := by
  have h0 : Wide.nextLive setupDriver input ⟨0,i,rs⟩ 0=some ⟨1,i,prepare0 rs⟩ := rfl
  have h1 : Wide.nextLive setupDriver input ⟨1,i,prepare0 rs⟩ 0=some ⟨2,i,prepare1 rs⟩ := rfl
  have h2 : Wide.nextLive setupDriver input ⟨2,i,prepare1 rs⟩ 0=some ⟨3,i,prepared rs⟩ := rfl
  have hu : Wide.Until setupDriver input setupExit ⟨0,i,rs⟩ [0,0,0] ⟨3,i,prepared rs⟩ :=
    .more rfl h0 (.more rfl h1 (.more rfl h2 (.done rfl)))
  obtain ⟨w,u,hl,hs,he,hrows,hbound⟩ := hu.replay b t hl hr hm
  exact ⟨w,u,hl,he,hs,hrows,hbound⟩

def decrementIndex : Wide.Command slots := ⟨.subtract,ev zero,indexSlot,true⟩
def incrementTotal : Wide.Command slots := ⟨.add,ev zero,countSlot,true⟩

theorem index_zero_iff (ws : List (Row slots)) (hz : value (column (ev zero) ws)=0) :
    (decrementIndex.effect ws).1=true ↔ value (column indexSlot ws)=0 :=
  Wide.bank_borrow_iff (ev zero) indexSlot ws hz

theorem index_decrement (ws : List (Row slots)) (hz : value (column (ev zero) ws)=0)
    (hf : (decrementIndex.effect ws).1=false) :
    value (column indexSlot (decrementIndex.effect ws).2)+1=value (column indexSlot ws) := by
  have h := Wide.subtract_value (ev zero) indexSlot true ws
  change (Wide.evaluate .subtract (ev zero) indexSlot true ws).1=false at hf
  rw [hz,hf] at h
  simpa [decrementIndex,Wide.Command.effect,Register.bit] using h

theorem total_increment (ws : List (Row slots)) (hz : value (column (ev zero) ws)=0)
    (hv : value (column countSlot ws)+1<2^ws.length) :
    (incrementTotal.effect ws).1=false ∧
      value (column countSlot (incrementTotal.effect ws).2)=value (column countSlot ws)+1 := by
  have h := Wide.add_value (ev zero) countSlot true ws
  rw [hz] at h
  change (incrementTotal.effect ws).1=false ∧ _
  cases hf : (incrementTotal.effect ws).1 with
  | false =>
    have hf' : (Wide.evaluate .add (ev zero) countSlot true ws).1=false := hf
    rw [hf'] at h
    exact ⟨rfl,by simpa [incrementTotal,Wide.Command.effect,Register.bit] using h⟩
  | true =>
    have hf' : (Wide.evaluate .add (ev zero) countSlot true ws).1=true := hf
    rw [hf'] at h
    simp [Register.bit] at h
    omega


theorem lane_column {D : ℕ} (j : Fin 2) (p : Fin D) (rows : List (Row (2*D))) :
    column p (rows.map (PreservedStride.laneRow j))=column (PreservedStride.laneCol j p) rows := by
  simp [column,List.map_map,PreservedStride.laneRow,Function.comp_def]

/-- The literal setup trace produces the exact eight-column bank
for the next walk and leaves the other eight columns available.
It starts and exits at the same sixteen-column payload origin. -/
theorem setup_prepares_walk {n N : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (rs : List (Row slots)) (source goal : Fin N) (depth : ℕ)
    (hleft : t (2*b)=marker) (hleft' : t (2*b+1)=marker)
    (hrows : Rows t (2*(b+1)) rs) (hright : t (2*(b+1+C*rs.length))=marker)
    (hz : value (column (ev zero) rs)=0) (hN : value (column (ev dim) rs)=N)
    (hs : value (column sourceSlot rs)=source.val) (hg : value (column indexSlot rs)=goal.val)
    (hd : value (column depthSlot rs)=depth) :
    ∃ (w : List (Fin 1)) (u : ℕ → Symbol) (B : BankAt N b rs.length), w.length≤3*(4*(slots*rs.length)+3) ∧
      FirstExit (Wide.drive setupDriver) inp (Wide.nodeExit setupExit)
        (Wide.driveStart setupDriver 0 i (2*(b+1)) t) w
        (Wide.driveStart setupDriver 3 i (2*(b+1)) u) ∧
      BoundedTrace (Wide.drive setupDriver) inp (2*(b+1+C*rs.length))
        (Wide.driveStart setupDriver 0 i (2*(b+1)) t) w ∧
      B.tape=PreservedStride.laneTape 0 u ∧
      value (column rowSlot B.rows)=source.val ∧ value (column target B.rows)=goal.val ∧
      value (column fuel B.rows)=depth ∧
      (∀ p, column (od p) (prepared rs)=column (od p) rs) := by
  have hpos : (2*b+1)+1=2*(b+1) := by omega
  have hend : (2*b+1)+1+slots*rs.length=2*(b+1+C*rs.length) := by
    change (2*b+1)+1+(2*C)*rs.length=2*(b+1+C*rs.length)
    ring
  have he : t ((2*b+1)+1+slots*rs.length)=marker := by rwa [hend]
  obtain ⟨w,u,hcost,hf,hspace,hrows',hoc⟩ := setup_replay inp i (2*b+1) t rs hleft'
    (by rwa [hpos]) he
  rw [hend,hpos] at hspace
  rw [hpos] at hrows' hf
  let vs := (prepared rs).map (PreservedStride.laneRow (0 : Fin 2))
  let v := PreservedStride.laneTape (0 : Fin 2) u
  have hw : vs.length=rs.length := by simp [vs]
  have hl : v b=marker := by
    change u (2*b)=marker
    exact (hoc _ (.inl (by omega))).trans hleft
  have hr : v (b+1+C*vs.length)=marker := by
    rw [hw]
    change u (2*(b+1+C*rs.length))=marker
    exact (hoc _ (.inr (by omega))).trans hright
  have hzero : value (column zero vs)=0 := by
    rw [show column zero vs=column (ev zero) (prepared rs) from lane_column ..,
      prepared_keeps rs _ (by decide) (by decide) (by decide),hz]
  have hdim : value (column dim vs)=N := by
    rw [show column dim vs=column (ev dim) (prepared rs) from lane_column ..,
      prepared_keeps rs _ (by decide) (by decide) (by decide),hN]
  have hsrc : value (column rowSlot vs)=source.val := by
    rw [show column rowSlot vs=column (ev rowSlot) (prepared rs) from lane_column ..,prepared_source,hs]
  let B : BankAt N b rs.length :=
    ⟨v,vs,hw,hl,PreservedStride.split_bank hrows' 0,hr,hzero,hdim,hsrc.symm ▸ source.isLt⟩
  refine ⟨w,u,B,hcost,hf,hspace,rfl,hsrc,?_,?_,prepared_keeps_odd rs⟩
  · change value (column target vs)=goal.val
    rw [show column target vs=column (ev target) (prepared rs) from lane_column ..,prepared_goal,hg]
  · change value (column fuel vs)=depth
    rw [show column fuel vs=column (ev fuel) (prepared rs) from lane_column ..,prepared_depth,hd]

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
