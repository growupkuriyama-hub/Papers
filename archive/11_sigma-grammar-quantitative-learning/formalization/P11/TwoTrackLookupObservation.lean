import P11.TwoTrackWideLookup

/-! Reading the original input returns the exact addressed symbol,
including either end marker. This is an actual bounded first exit
rather than an assumed input-bit oracle. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

abbrev lookupSize (C : ℕ) := size C+(2+(2+(size C+4)))

def lookupPC {C : ℕ} (s : InputSymbol) : Fin (lookupSize C) :=
  rightPC (rightPC (rightPC (rightPC (Counter.symbolPC s))))

def lookupExit {C : ℕ} (p : Fin (lookupSize C)) : Bool :=
  decide (p=lookupPC (C:=C) .leftEnd ∨ p=lookupPC (C:=C) (.bit false) ∨
    p=lookupPC (C:=C) (.bit true) ∨ p=lookupPC (C:=C) .rightEnd)

def lookupObserved {C n : ℕ} (s : InputSymbol) (i : Fin (n+2)) (base : ℕ)
    (t : ℕ → Symbol) : Config (lookupSize C) n :=
  some (some (lookupPC s,i,base,t))

theorem lookup_observed_exits {C n : ℕ} (s : InputSymbol) (i : Fin (n+2)) (base : ℕ)
    (t : ℕ → Symbol) : atExit lookupExit (lookupObserved (C:=C) s i base t)=true := by
  cases s with
  | leftEnd => simp [lookupExit,lookupObserved,atExit]
  | rightEnd => simp [lookupExit,lookupObserved,atExit]
  | bit b => cases b <;> simp [lookupExit,lookupObserved,atExit]

private theorem lookup_observed_holds {C n : ℕ} (zero addr scratch : Fin C)
    (input : Fin n → Bool) (s : InputSymbol) (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol)
    (a : Fin 1) :
    step (lookup zero addr scratch) input (lookupObserved s i base t) a=
      lookupObserved s i base t := by
  change step (lookup zero addr scratch) input
    (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed s i base t)))) a=
      mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed s i base t)))
  simp only [lookup,shifted,absolute,link_second_step]
  have h : step (seek zero scratch) input (observed s i base t) a=observed s i base t := by
    simp [step,seek,observed,rightPC,move,moveNat,Counter.put_same]
  rw [h]

private theorem lookup_exit_stable {C n : ℕ} (zero addr scratch : Fin C)
    (input : Fin n → Bool) (p : Config (lookupSize C) n) (a : Fin 1)
    (h : atExit lookupExit p=true) :
    step (lookup zero addr scratch) input p a=p := by
  rcases p with _ | (_ | ⟨s,i,b,t⟩)
  · cases h
  · cases h
  change lookupExit s=true at h
  have hs := of_decide_eq_true h
  rcases hs with rfl | rfl | rfl | rfl
  · exact lookup_observed_holds zero addr scratch input .leftEnd i b t a
  · exact lookup_observed_holds zero addr scratch input (.bit false) i b t a
  · exact lookup_observed_holds zero addr scratch input (.bit true) i b t a
  · exact lookup_observed_holds zero addr scratch input .rightEnd i b t a

theorem lookup_result_at {C n : ℕ} (input : Fin n → Bool) (j : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) :
    lookupResult (C:=C) input j.val base t=lookupObserved (readInput input j) j base t := by
  have hj : 0+j.val<n+2 := by simpa only [Nat.zero_add] using j.isLt
  unfold lookupResult result
  have hz : (0 : Fin (n+2)).val=0 := rfl
  simp only [hz,dif_pos hj]
  have he : (⟨0+j.val,hj⟩ : Fin (n+2))=j := Fin.ext (Nat.zero_add _)
  rw [he]
  rfl

/-- The exact original input observation and its physical
frame. The scratch copy is the only live column allowed to change. -/
theorem lookup_observation_first_exit {C n : ℕ} (zero addr scratch : Fin C)
    (hzs : zero≠scratch) (input : Fin n → Bool) (i j : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (ha : value (column addr ws)=j.val)
    (hz : value (column zero ws)=0) (hl : t base=marker) (hw : Rows t (base+1) ws)
    (hm : t (base+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ys : List (Row C)),
      as.length≤4*(C*ws.length)+i.val+7+(j.val+1)*(4*(C*ws.length)+3) ∧
      FirstExit (lookup zero addr scratch) input lookupExit (lookupStart addr i (base+1) t) as
        (lookupObserved (readInput input j) j base u) ∧
      BoundedTrace (lookup zero addr scratch) input (base+1+C*ws.length) (lookupStart addr i (base+1) t) as ∧
      Rows u (base+1) ys ∧ ys.length=ws.length ∧ (∀ p, p≠scratch → column p ys=column p ws) ∧
      (∀ p, p≤base ∨ base+C*ws.length<p → u p=t p) := by
  obtain ⟨as,u,ys,hcost,hs,hr,hrows,hlen,hframe,hout⟩ :=
    lookup_replay zero addr scratch hzs input i base t ws hz hl hw hm
  rw [ha] at hcost hr
  rw [lookup_result_at] at hr
  have he : atExit lookupExit
      (read (step (lookup zero addr scratch) input) (lookupStart addr i (base+1) t) as)=true := by
    rw [hr]
    exact lookup_observed_exits ..
  obtain ⟨z,hzlen,hz',hzb⟩ := bounded_first_exit_of_completed (lookup zero addr scratch) input
    lookupExit (lookup_exit_stable zero addr scratch input) _ as he hs
  rw [hr] at hz'
  exact ⟨z,u,ys,hzlen.trans hcost,hz',hzb,hrows,hlen,hframe,hout⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
