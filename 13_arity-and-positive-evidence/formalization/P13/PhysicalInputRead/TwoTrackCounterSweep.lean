import P13.PhysicalInputRead.TwoTrackCounter

/-! The same delimited registers support zero testing (read only) and
reset. Both implementations restore the head to the left delimiter. -/
namespace P11.Complexity.WorkTape.TwoTrack.Counter

open P11.FixedTyping.LabelledGraph

def swept (clear : Bool) (w : List Bool) : List Bool :=
  if clear then w.map (fun _ => false) else w

def nonzero (clear : Bool) (w : List Bool) : Bool := (!clear) && w.any id

@[simp] theorem length_swept (clear : Bool) (w : List Bool) :
    (swept clear w).length=w.length := by cases clear <;> simp [swept]

theorem reset_value (w : List Bool) : value (swept true w)=0 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [swept,value] at ih ⊢; simp [ih]

theorem zero_flag (w : List Bool) : nonzero false w=false ↔ value w=0 := by
  induction w with
  | nil => simp [nonzero,value]
  | cons b w ih =>
    cases b with
    | false => simpa [nonzero,value] using ih
    | true => simp [nonzero,value]

def sweepAction (clear : Bool) (pc : Fin 5) (x : Symbol) : Op 5 :=
  if pc=scanPC then
    if x.1 then
      if clear || !x.2 then .next scanPC (payload false) .stay .right
      else .next (returnPC true) x .stay .stay
    else if x=marker then .next (returnPC false) x .stay .left else .reject
  else action true pc x

def sweep (clear : Bool) : Source 5 1 where
  initial := scanPC
  action pc _ x _ := sweepAction clear pc x

private theorem sweepNext (clear : Bool) {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    {u : Fin 5} {t : ℕ → Symbol} {j p : ℕ} {b : Symbol} {d : Direction}
    (hc : sweepAction clear scanPC (t j)=.next u b .stay d) (hm : moveNat d j=some p) :
    step (sweep clear) input (live scanPC i j t) 0=live u i p (put t j b) := by
  simp only [live,step,sweep,hc,move,hm]

private theorem sweep_empty (clear : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (hj : 0<j) (ht : t j=marker) :
    step (sweep clear) input (live scanPC i j t) 0=live (returnPC false) i (j-1) t := by
  have h : sweepAction clear scanPC (t j)=.next (returnPC false) (t j) .stay .left := by
    simp [ht,sweepAction,marker]
  rw [sweepNext clear input i (p:=j-1) h (by simp [moveNat,ne_of_gt hj]),put_same]

private theorem sweep_scan (clear : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (w : List Bool)
    (hj : 0<j) (hw : Bits t j w) (hm : t (j+w.length)=marker) :
    ∃ fuel p u, fuel≤w.length+1 ∧ j-1≤p ∧ p<j+w.length ∧
      read (step (sweep clear) input) (live scanPC i j t) (List.replicate fuel 0) =
        live (returnPC (nonzero clear w)) i p u ∧ Bits u j (swept clear w) ∧
      (∀ k, k<j ∨ j+w.length≤k → u k=t k) ∧ (clear=false → u=t) := by
  induction w generalizing j t with
  | nil =>
    have he : t j=marker := by simpa using hm
    refine ⟨1,j-1,t,by simp,le_rfl,by simp; omega,?_,?_,fun _ _ => rfl,fun _ => rfl⟩
    · simpa [nonzero,read_cons,read_nil] using sweep_empty clear input i t j hj he
    · cases clear <;> exact .nil _
  | cons b w ih =>
    cases hw with
    | cons ht hs =>
      by_cases hb : (clear || !b)=true
      · let t' := put t j (payload false)
        have hn : ∀ k, j<k → t' k=t k := by intro k hk; simp [t',put,show k≠j by omega]
        have hw' : Bits t' (j+1) w := hs.congr (fun k hk _ => hn k (by omega))
        have hm' : t' (j+1+w.length)=marker := by
          rw [hn _ (by omega)]
          simpa only [List.length_cons,Nat.add_right_comm j 1 w.length] using hm
        obtain ⟨f,p,u,hf,hp,hq,hread,hbits,houtside,hunchanged⟩ :=
          ih t' (j+1) (by omega) hw' hm'
        have hstep := sweepNext clear input i (d:=.right) (p:=j+1)
          (show sweepAction clear scanPC (t j)=.next scanPC (payload false) .stay .right by
            simp [sweepAction,ht,payload,hb]) rfl
        have hflag : nonzero clear (b::w)=nonzero clear w := by
          cases clear <;> cases b <;> simp_all [nonzero]
        have hout : swept clear (b::w)=false::swept clear w := by
          cases clear <;> cases b <;> simp_all [swept]
        refine ⟨f+1,p,u,by simp only [List.length_cons]; omega,by omega,?_,?_,?_,?_,?_⟩
        · simp only [List.length_cons]; omega
        · rw [List.replicate_succ,read_cons,hstep,hflag]
          exact hread
        · rw [hout]
          refine .cons ?_ hbits
          rw [houtside j (.inl (by omega))]
          simp [t',put]
        · intro k hk
          have hk0 : k≠j := by simp only [List.length_cons] at hk; omega
          rw [houtside k (by simp only [List.length_cons] at hk; omega)]
          simp [t',put,hk0]
        · intro hc
          have hd : b=false := by simp [hc] at hb; exact hb
          subst b
          rw [hunchanged hc]
          have hh : t' = put t j (t j) := by unfold t'; rw [ht]
          rw [hh,put_same]
      · have hc : clear=false ∧ b=true := by
          cases clear <;> cases b <;> simp_all
        obtain ⟨rfl,rfl⟩ := hc
        have hstep := sweepNext false input i (d:=.stay) (p:=j)
          (show sweepAction false scanPC (t j)=.next (returnPC true) (t j) .stay .stay by
            simp [sweepAction,ht,payload]) rfl
        refine ⟨1,j,t,by simp,by omega,by simp,?_,.cons ht hs,fun _ _ => rfl,fun _ => rfl⟩
        simpa [nonzero,read_cons,read_nil,put_same] using hstep

/-- The two tape macros have a literal physical binary execution with
the same bound as increment/decrement, and the zero-test case preserves
the entire tape, not just its numerical contents. -/
theorem compiled_sweep (clear : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (b : ℕ) (w : List Bool)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ (choices : List (Fin 1)) (u : ℕ → Symbol), choices.length≤8*w.length+8 ∧
      read (unboundedStep (compile (sweep clear)) input) (encode (live scanPC i (b+1) t)) choices =
        encode (live (donePC (nonzero clear w)) i b u) ∧ Bits u (b+1) (swept clear w) ∧
      (∀ k, k≤b ∨ b+w.length<k → u k=t k) ∧ (clear=false → u=t) := by
  obtain ⟨f,p,u,hf,hlo,hhi,hread,hu,hout,hunchanged⟩ :=
    sweep_scan clear input i t (b+1) w (by omega) hw hr
  let r := p-b
  have hr_eq : b+r=p := by dsimp [r]; omega
  have hru : r≤w.length := by dsimp [r]; omega
  have hleft : u b=marker := (hout b (Or.inl (by omega))).trans hl
  have hbits (k : ℕ) (hk : b<k) (hk' : k≤b+r) : ∃ x, u k=payload x :=
    hu.payload_at k (by omega) (by rw [length_swept]; omega)
  have agree (x : InputSymbol) (a : Symbol) :
      (sweep clear).action (returnPC (nonzero clear w)) x a 0 =
        action true (returnPC (nonzero clear w)) a := by
    unfold sweep sweepAction
    cases (nonzero clear w) <;> simp [returnPC,scanPC]
  have hreturn := return_correct_for true (nonzero clear w) (sweep clear)
    agree input i u b r hleft hbits
  rw [hr_eq] at hreturn
  refine ⟨expand (List.replicate (f+(r+1)) 0),u,?_,?_,hu,?_,hunchanged⟩
  · rw [expand_length,List.length_replicate]; omega
  · rw [read_expand,List.replicate_add,read_append,hread,hreturn]
  · intro k hk; exact hout k (by omega)

end P11.Complexity.WorkTape.TwoTrack.Counter
