import P11.TwoTrackPreservedStride
import P11.TwoTrackWideBank

/-! The interleaving is an ordinary wider bank on which the caller
can use its existing arithmetic. During a subcall the even lane
acts as the smaller bank and the odd lane is framed out. -/
namespace P11.Complexity.WorkTape.TwoTrack.PreservedStride

open Counter (payload)
open Wide (Rows Row column)

def laneCol {C : ℕ} (lane : Fin 2) (p : Fin C) : Fin (2*C) :=
  ⟨2*p.val+lane.val,by have := p.isLt; have := lane.isLt; omega⟩

def mergeRow {C : ℕ} (x y : Row C) : Row (2*C) := fun p =>
  let q : Fin C := ⟨p.val/2,by have := p.isLt; omega⟩
  if p.val%2=0 then x q else y q

theorem merge_even {C : ℕ} (x y : Row C) (p : Fin C) : mergeRow x y (laneCol 0 p)=x p := by
  simp [mergeRow,laneCol,show 2*p.val%2=0 by omega,show (2*p.val)/2=p.val by omega]

theorem merge_odd {C : ℕ} (x y : Row C) (p : Fin C) : mergeRow x y (laneCol 1 p)=y p := by
  simp [mergeRow,laneCol,show (2*p.val+1)%2≠0 by omega,show (2*p.val+1)/2=p.val by omega]

theorem woven_rows {C : ℕ} {t a : ℕ → Symbol} {j : ℕ} {ws as : List (Row C)}
    (h : Rows t j ws) (ha : Rows a j as) (hl : ws.length=as.length) :
    Rows (weave t a) (2*j) (List.zipWith mergeRow ws as) := by
  induction h generalizing as with
  | nil => exact .nil _
  | @cons j w ws hrow htail ih =>
    cases ha with
    | nil => simp at hl
    | cons ha hrest =>
      rename_i y ys
      have hlen : ws.length=ys.length := by simpa using hl
      refine .cons ?_ (by simpa only [Nat.mul_add] using ih hrest hlen)
      intro p
      let q : Fin C := ⟨p.val/2,by have := p.isLt; omega⟩
      by_cases hp : p.val%2=0
      · have hidx : 2*j+p.val=2*(j+q.val) := by dsimp [q]; omega
        rw [hidx,weave_even,hrow q]
        simp [mergeRow,hp,q]
      · have hidx : 2*j+p.val=2*(j+q.val)+1 := by dsimp [q]; omega
        rw [hidx,weave_odd,ha q]
        simp [mergeRow,hp,q]

def laneTape (lane : Fin 2) (t : ℕ → Symbol) (j : ℕ) : Symbol := t (2*j+lane.val)

def laneRow {C : ℕ} (lane : Fin 2) (r : Row (2*C)) : Row C := fun p => r (laneCol lane p)

theorem split_bank {C : ℕ} {t : ℕ → Symbol} {j : ℕ} {rs : List (Row (2*C))}
    (h : Rows t (2*j) rs) (lane : Fin 2) :
    Rows (laneTape lane t) j (rs.map (laneRow lane)) := by
  generalize hz : 2*j=b at h
  induction h generalizing j with
  | nil => exact .nil _
  | @cons k r rs h₁ h₂ ih =>
    refine .cons ?_ (ih (j:=j+C) (by rw [Nat.mul_add,hz]))
    intro p
    change t (2*(j+p.val)+lane.val)=payload (r (laneCol lane p))
    have hh := h₁ (laneCol lane p)
    change t (k+(2*p.val+lane.val))=_ at hh
    simpa only [←hz,Nat.mul_add,Nat.add_assoc] using hh

theorem reweave (s : ℕ → Symbol) : weave (laneTape 0 s) (laneTape 1 s)=s := by
  funext p
  by_cases hp : p%2=0
  · simp [weave,laneTape,hp,show 2*(p/2)=p by omega]
  · simp [weave,laneTape,hp,show 2*(p/2)+1=p by omega]

theorem odd_column_saved {C : ℕ} (p : Fin C) (ws as : List (Row C)) (hl : ws.length=as.length) :
    column (laneCol 1 p) (List.zipWith mergeRow ws as)=column p as := by
  induction ws generalizing as with
  | nil =>
    have hc : as=[] := by simpa using hl.symm
    subst as
    rfl
  | cons x ws ih =>
    cases as with
    | nil => simp at hl
    | cons y ys =>
      change mergeRow x y (laneCol 1 p)::column (laneCol 1 p) (List.zipWith mergeRow ws ys)=
        y p::column p ys
      rw [merge_odd,ih ys (by simpa using hl)]

end P11.Complexity.WorkTape.TwoTrack.PreservedStride
