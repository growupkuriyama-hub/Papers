import P13.PhysicalTableRead.TwoTrackWideSeek

/-! Compose input-head rewind with the bank cursor. The address now
means an absolute index, independent of where the previous command
left the input head. The combined proof retains all-prefix space. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value rewindInput rewindExit rewindConfig)

def absolute {C : ℕ} (zero addr : Fin C) : Source (2+(size C+4)) 1 :=
  link rewindInput (seek zero addr) rewindExit (fun _ => (seek zero addr).initial)

def absoluteStart {C n : ℕ} (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (2+(size C+4)) n := mapConfig leftPC (rewindConfig 0 i j t)

private theorem rewind_head {n : ℕ} (input : Fin n → Bool) (p : Config 2 n) (a : Fin 1) :
    head (step rewindInput input p a)≤head p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · exact le_rfl
  · exact le_rfl
  change head (step rewindInput input (some (some (s,i,j,t))) a)≤j
  by_cases hs : s=0
  · cases hx : readInput input i with
    | leftEnd => simp [step,rewindInput,hs,hx,move,moveNat,head]
    | rightEnd =>
      cases hm : move .left i <;> simp only [step,rewindInput,if_pos hs,hx,hm,moveNat,head,Nat.zero_le,le_refl]
    | bit b =>
      cases hm : move .left i <;> simp only [step,rewindInput,if_pos hs,hx,hm,moveNat,head,Nat.zero_le,le_refl]
  · simp [step,rewindInput,hs,move,moveNat,head]

theorem rewind_bound {n k : ℕ} (input : Fin n → Bool) (p : Config 2 n)
    (h : head p≤k) (w : List (Fin 1)) : BoundedTrace rewindInput input k p w := by
  induction w generalizing p with
  | nil => exact .nil h
  | cons a w ih => exact .cons h (ih _ ((rewind_head input p a).trans h))

/-- Source trace for linking the absolute lookup to earlier commands. -/
theorem absolute_bank_replay {C n : ℕ} (zero addr : Fin C) (hne : zero≠addr)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) :
    let v := value (column addr ws)
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ws' : List (Row C)),
      as.length≤ i.val+2+(v+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (absolute zero addr) input (b+1+C*ws.length)
        (absoluteStart (C:=C) i (b+1) t) as ∧
      read (step (absolute zero addr) input)
        (absoluteStart (C:=C) i (b+1) t) as=
          mapConfig rightPC (result (C:=C) input 0 v b u) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ (∀ p, p≠addr → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let k := b+1+C*ws.length
  obtain ⟨w,u,ws',hf,hs,hr,hu,hlen,hc,ho⟩ :=
    bank_seek_replay zero addr hne input _ 0 b t ws rfl hz hl hw hm
  let p := rewindConfig 0 i (b+1) t
  let q := rewindConfig 1 (0 : Fin (n+2)) (b+1) t
  let a : List (Fin 1) := List.replicate (i.val+1) 0
  have he : FirstExit rewindInput input rewindExit p a q :=
    Counter.rewind_first_exit input i (b+1) t
  have h₀ : BoundedTrace rewindInput input k p a := rewind_bound input p (by change b+1≤k; dsimp [k]; omega) a
  let M := absolute zero addr
  let resume := fun (_ : Fin 2) => (seek zero addr).initial
  have hpre := he.before.link_trace rewindInput (seek zero addr) rewindExit resume input h₀
  have hread := link_first_replay rewindInput (seek zero addr) rewindExit resume input he
  have hstep := link_switch rewindInput (seek zero addr) rewindExit resume input q 0 he.at_end
  have hresume : resumeConfig resume q=seekStart zero 0 (b+1) t := rfl
  rw [hresume] at hstep
  have hb : BoundedTrace M input k (mapConfig leftPC q) (0::w) := by
    apply BoundedTrace.cons (by change b+1≤k; dsimp [k]; omega)
    rw [show M=link rewindInput (seek zero addr) rewindExit resume from rfl,hstep]
    exact (link_second_trace_iff rewindInput (seek zero addr) rewindExit resume input _ _).mpr hs
  have hb' : BoundedTrace M input k (absoluteStart (C:=C) i (b+1) t) (a++0::w) :=
    hpre.append (hread.symm ▸ hb)
  refine ⟨a++0::w,u,ws',?_,hb',?_,hu,hlen,hc,ho⟩
  · rw [List.length_append,List.length_cons]
    have ha : a.length=i.val+1 := List.length_replicate ..
    omega
  · change read (step M input) (mapConfig leftPC p) (a++0::w)=_
    rw [read_append,show M=link rewindInput (seek zero addr) rewindExit resume from rfl,
      hread,read_cons,hstep,link_second_replay,hr]

/-- One physical macro returns the symbol at the absolute index held
in the address column, or rejects exactly when it is out of range.
Every other column is preserved. -/
theorem compiled_absolute_bank_seek {C n : ℕ} (zero addr : Fin C) (hne : zero≠addr)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) :
    let v := value (column addr ws)
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ws' : List (Row C)),
      as.length≤4*(i.val+2+(v+1)*(4*(C*ws.length)+3)) ∧
      Within (compile (absolute zero addr)) input (2*(b+1+C*ws.length)+1)
        (encode (absoluteStart (C:=C) i (b+1) t)) as ∧
      read (unboundedStep (compile (absolute zero addr)) input)
        (encode (absoluteStart (C:=C) i (b+1) t)) as=
          encode (mapConfig rightPC (result (C:=C) input 0 v b u)) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ (∀ p, p≠addr → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨as,u,ws',hf,hs,hr,hu,hlen,hc,ho⟩ :=
    absolute_bank_replay zero addr hne input i b t ws hz hl hw hm
  refine ⟨expand as,u,ws',?_,hs.expand,?_,hu,hlen,hc,ho⟩
  · rw [Counter.expand_length]; exact Nat.mul_le_mul_left _ hf
  · rw [read_expand,hr]

end P11.Complexity.WorkTape.TwoTrack.Wide
