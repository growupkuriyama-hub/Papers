import P13.PhysicalTableRead.TwoTrackWideLookup

/-! Move from one bank's first payload to the next bank's first
payload. The two banks share one separator marker. All original
registers survive the handoff unchanged. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

def enterNextBank : Source 2 1 where
  initial := 0
  action pc _ x _ :=
    if pc=0 then
      if x.1 then .next 0 x .stay .right
      else if x=marker then .next 1 x .stay .right
      else .reject
    else .next pc x .stay .stay

def nextBankExit (pc : Fin 2) : Bool := decide (pc=1)

def bankCursor {n : ℕ} (pc : Fin 2) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol) : Config 2 n :=
  some (some (pc,i,j,t))

theorem rows_payload {C : ℕ} {t : ℕ→Symbol} {b : ℕ} {w : List (Row C)}
    (H : Rows t b w) (j : ℕ) (h₀ : b≤j) (h₁ : j < b+C*w.length) :
    ∃ v,t j=payload v := by
  induction H with
  | nil => simp at h₁; omega
  | @cons b r w hRow hRows ih =>
    by_cases hj : j < b+C
    · let a : Fin C := ⟨j-b,by omega⟩
      have h : b+a.val=j := by dsimp [a]; omega
      exact ⟨r a,h ▸ hRow a⟩
    · have hLen : b+C*(r::w).length=b+C+C*w.length := by
        rw [List.length_cons,Nat.mul_succ]
        omega
      exact ih (Nat.le_of_not_gt hj) (hLen ▸ h₁)

private theorem payload_step {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol)
    (h : (t j).1=true) :
    TwoTrack.step enterNextBank x (bankCursor 0 i j t) 0=bankCursor 0 i (j+1) t := by
  simp [TwoTrack.step,enterNextBank,bankCursor,move,moveNat,h,Counter.put_same]

private theorem marker_step {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol)
    (h : t j=marker) :
    TwoTrack.step enterNextBank x (bankCursor 0 i j t) 0=bankCursor 1 i (j+1) t := by
  have ha : enterNextBank.action 0 (readInput x i) (t j) 0=.next 1 (t j) .stay .right := by
    rw [h]
    rfl
  simp [TwoTrack.step,bankCursor,ha,move,moveNat,Counter.put_same]

theorem enter_bank_trace {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (s w : ℕ) (t : ℕ→Symbol)
    (hPayload : ∀ j,s≤j → j < s+w → (t j).1=true) (hMarker : t (s+w)=marker) :
    let as := List.replicate (w+1) (0 : Fin 1)
    FirstExit enterNextBank x nextBankExit (bankCursor 0 i s t) as
      (bankCursor 1 i (s+w+1) t) ∧
    BoundedTrace enterNextBank x (s+w+1) (bankCursor 0 i s t) as := by
  induction w generalizing s with
  | zero =>
    have hs := marker_step x i s t (by simpa using hMarker)
    change _ ∧ BoundedTrace _ _ (s+1) _ _
    refine ⟨.more rfl ?_,.cons (by change s≤s+1; omega) ?_⟩
    · rw [hs]
      exact .done rfl
    · rw [hs]
      exact .nil le_rfl
  | succ w ih =>
    have hs := payload_step x i s t (hPayload s le_rfl (by omega))
    have he : (s+1)+w=s+(w+1) := by omega
    obtain ⟨hA,hB⟩ := ih (s+1) (fun j h₁ h₂ => hPayload j (by omega) (by omega))
      (he.symm ▸ hMarker)
    simp only [List.replicate_succ]
    refine ⟨.more rfl ?_,.cons (by change s≤s+(w+1)+1; omega) ?_⟩
    · rw [hs,←he]
      exact hA
    · rw [hs,←he]
      exact hB

private theorem first_bank_read {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {exit : Fin q→Bool} {p u : Config q n} {as : List (Fin c)} (h : FirstExit M x exit p as u) :
    read (TwoTrack.step M x) p as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem compiled_enter_next_bank {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (w : List (Row C)) (hRows : Rows t (b+1) w) (hr : t (b+1+C*w.length)=marker) :
    ∃ (as : List (Fin 1)),as.length=4*(C*w.length+1) ∧
      Within (compile enterNextBank) x (2*(b+1+C*w.length+1)+1) (encode (bankCursor 0 i (b+1) t)) as ∧
      read (unboundedStep (compile enterNextBank) x) (encode (bankCursor 0 i (b+1) t)) as =
        encode (bankCursor 1 i (b+1+C*w.length+1) t) := by
  obtain ⟨hExit,hSp⟩ := enter_bank_trace x i (b+1) (C*w.length) t
    (fun j h₀ h₁ => by obtain ⟨v,hv⟩ := rows_payload hRows j h₀ h₁; rw [hv]; rfl) hr
  refine ⟨expand (List.replicate (C*w.length+1) 0),?_,hSp.expand,?_⟩
  · rw [Counter.expand_length,List.length_replicate]
  · rw [read_expand,first_bank_read hExit]

end P13.Diagnostics.Indexed.PhysicalAdapter
