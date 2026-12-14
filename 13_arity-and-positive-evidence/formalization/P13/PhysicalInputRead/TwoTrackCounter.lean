import P13.PhysicalInputRead.TwoTrackCounterScan

/-! Completing the macro restores the work head to the left delimiter,
keeps the input head unchanged, and returns the carry/borrow flag in
finite control. -/
namespace P11.Complexity.WorkTape.TwoTrack.Counter

open P11.FixedTyping.LabelledGraph

private theorem return_left (carry wrapped : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (hj : 0<j) {b : Bool} (ht : t j=payload b) :
    step (program carry) input (live (returnPC wrapped) i j t) 0=
      live (returnPC wrapped) i (j-1) t := by
  have ha : action carry (returnPC wrapped) (t j)=
      .next (returnPC wrapped) (t j) .stay .left := by
    cases wrapped <;> simp [ht,action,returnPC,scanPC,payload,marker]
  rw [localNext carry input i (p:=j-1) ha (by simp [moveNat,ne_of_gt hj]),put_same]

private theorem return_finish (carry wrapped : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (ht : t j=marker) :
    step (program carry) input (live (returnPC wrapped) i j t) 0=
      live (donePC wrapped) i j t := by
  have ha : action carry (returnPC wrapped) (t j)=.next (donePC wrapped) (t j) .stay .stay := by
    cases wrapped <;> simp [ht,action,returnPC,scanPC,donePC]
  rw [localNext carry input i (p:=j) ha rfl,put_same]

theorem return_correct_for (carry wrapped : Bool) (m : Source 5 1)
    (agree : ∀ x a, m.action (returnPC wrapped) x a 0 = action carry (returnPC wrapped) a)
    {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (b r : ℕ) (ht : t b=marker)
    (hs : ∀ k, b<k → k≤b+r → ∃ x, t k=payload x) :
    read (step m input) (live (returnPC wrapped) i (b+r) t)
      (List.replicate (r+1) 0) = live (donePC wrapped) i b t := by
  have hstep (j : ℕ) :
      step m input (live (returnPC wrapped) i j t) 0 =
        step (program carry) input (live (returnPC wrapped) i j t) 0 := by
    simp only [step,live,program,agree]
  induction r with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,read_cons,read_nil,hstep]
    exact return_finish carry wrapped input i t b ht
  | succ r ih =>
    obtain ⟨x,hx⟩ := hs (b+(r+1)) (by omega) le_rfl
    rw [List.replicate_succ,read_cons,hstep,return_left carry wrapped input i t _ (by omega) hx]
    have he : b+(r+1)-1=b+r := by omega
    rw [he]
    exact ih (fun k hk hu => hs k hk (by omega))

theorem return_correct (carry wrapped : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (b r : ℕ) (ht : t b=marker)
    (hs : ∀ k, b<k → k≤b+r → ∃ x, t k=payload x) :
    read (step (program carry) input) (live (returnPC wrapped) i (b+r) t)
      (List.replicate (r+1) 0) = live (donePC wrapped) i b t :=
  return_correct_for carry wrapped (program carry) (fun _ _ => rfl) input i t b r ht hs

theorem source_counter (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (b : ℕ) (w : List Bool)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ fuel u, fuel≤2*w.length+2 ∧
      read (step (program carry) input) (live scanPC i (b+1) t) (List.replicate fuel 0) =
        live (donePC (ripple carry w).1) i b u ∧
      Bits u (b+1) (ripple carry w).2 ∧ (∀ k, k≤b ∨ b+w.length<k → u k=t k) := by
  obtain ⟨f,p,u,hf,hlo,hhi,hread,hu,hout⟩ :=
    scan_correct carry input i t (b+1) w (by omega) hw hr
  let r := p-b
  have hr_eq : b+r=p := by dsimp [r]; omega
  have hru : r≤w.length := by dsimp [r]; omega
  have hleft : u b=marker := (hout b (Or.inl (by omega))).trans hl
  have hbits (k : ℕ) (hk : b<k) (hk' : k≤b+r) : ∃ x, u k=payload x :=
    hu.payload_at k (by omega) (by rw [length_ripple]; omega)
  have hreturn := return_correct carry (ripple carry w).1 input i u b r hleft hbits
  rw [hr_eq] at hreturn
  refine ⟨f+(r+1),u,by omega,?_,hu,?_⟩
  · rw [List.replicate_add,read_append,hread,hreturn]
  · intro k hk; exact hout k (by omega)

theorem expand_length {A : Type*} (as : List A) : (expand as).length=4*as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [expand,List.length_cons,ih]; omega

/-- Physical execution over binary cells. With the source input head
at i, the final compiled configuration has the same input position
and its work head is again at bit 2*b. -/
theorem compiled_counter (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (b : ℕ) (w : List Bool)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ (choices : List (Fin 1)) (u : ℕ → Symbol), choices.length≤8*w.length+8 ∧
      read (unboundedStep (compile (program carry)) input) (encode (live scanPC i (b+1) t)) choices =
        encode (live (donePC (ripple carry w).1) i b u) ∧
      Bits u (b+1) (ripple carry w).2 ∧ (∀ k, k≤b ∨ b+w.length<k → u k=t k) := by
  obtain ⟨f,u,hf,he,hu,hout⟩ := source_counter carry input i t b w hl hw hr
  refine ⟨expand (List.replicate f 0),u,?_,?_,hu,hout⟩
  · rw [expand_length,List.length_replicate]
    omega
  · rw [read_expand,he]

end P11.Complexity.WorkTape.TwoTrack.Counter
