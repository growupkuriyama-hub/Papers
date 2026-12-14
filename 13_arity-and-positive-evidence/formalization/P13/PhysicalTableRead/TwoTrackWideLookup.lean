import P13.PhysicalTableRead.TwoTrackWideAbsolute

/-! A nondestructive indexed input query. The machine copies a live
column to a designated scratch column, then seeks using the copy.
The original index and all other payload columns are preserved. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

theorem FirstExit.chain_bounded {q r c n k : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    {p u : Config q n} {as bs : List (Fin c)} (a : Fin c)
    (h : FirstExit M input exit p as u)
    (hs : BoundedTrace M input k p as)
    (ht : BoundedTrace N input k (resumeConfig resume u) bs) :
    BoundedTrace (link M N exit resume) input k (mapConfig leftPC p) (as++a::bs) ∧
      read (step (link M N exit resume) input) (mapConfig leftPC p) (as++a::bs) =
        mapConfig rightPC (read (step N input) (resumeConfig resume u) bs) := by
  have hp := h.before.link_trace M N exit resume input hs
  refine ⟨hp.append ?_,?_⟩
  · rw [link_first_replay M N exit resume input h]
    apply BoundedTrace.cons (by simpa [resumeConfig] using ht.initial_head_le)
    rw [link_switch M N exit resume input u a h.at_end]
    exact (link_second_trace_iff M N exit resume input _ _).mpr ht
  · rw [read_append,link_first_replay M N exit resume input h,read_cons,
      link_switch M N exit resume input u a h.at_end,link_second_replay]

namespace Wide

open Counter (marker value)

/-- Move from the left bank marker to the first payload (or the
right marker of a width-zero bank). -/
def advanceEntry : Source 2 1 where
  initial := 0
  action p _ x _ :=
    if p=0 then (if x=marker then .next 1 x .stay .right else .reject)
    else .next p x .stay .stay

def entryExit (p : Fin 2) : Bool := decide (p=1)

def entryState {n : ℕ} (p : Fin 2) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config 2 n :=
  some (some (p,i,j,t))

private theorem entry_step {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (h : t b=marker) :
    step advanceEntry input (entryState 0 i b t) 0=entryState 1 i (b+1) t := by
  simp [step,advanceEntry,entryState,h,move,moveNat,Counter.put_same]
  rw [←h,Counter.put_same]

private theorem entry_trace {n k : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (h : t b=marker) (hk : b+1≤k) :
    FirstExit advanceEntry input entryExit (entryState 0 i b t) [0] (entryState 1 i (b+1) t) ∧
      BoundedTrace advanceEntry input k (entryState 0 i b t) [0] := by
  have hs := entry_step input i b t h
  refine ⟨.more rfl ?_,.cons (show b≤k by omega) ?_⟩
  · rw [hs]; exact .done rfl
  · rw [hs]; exact .nil hk

def shifted {C : ℕ} (zero scratch : Fin C) : Source (2+(2+(size C+4))) 1 :=
  link advanceEntry (absolute zero scratch) entryExit (fun _ => (absolute zero scratch).initial)

def lookup {C : ℕ} (zero addr scratch : Fin C) : Source (size C+(2+(2+(size C+4)))) 1 :=
  link (program .copy addr scratch false) (shifted zero scratch) (exit (C:=C))
    (fun _ => (shifted zero scratch).initial)

def lookupStart {C n : ℕ} (addr : Fin C) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (size C+(2+(2+(size C+4)))) n := mapConfig leftPC (active (ready addr false) i j t)

def lookupResult {C n : ℕ} (input : Fin n → Bool) (v b : ℕ) (t : ℕ → Symbol) :
    Config (size C+(2+(2+(size C+4)))) n :=
  mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (result (C:=C) input 0 v b t)))

/-- A bounded source execution of the complete nondestructive lookup,
including the two handoffs and the movement out of the left marker. -/
theorem lookup_replay {C n : ℕ} (zero addr scratch : Fin C) (hzs : zero≠scratch)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) :
    let v := value (column addr ws)
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ws' : List (Row C)),
      as.length≤4*(C*ws.length)+i.val+7+(v+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (lookup zero addr scratch) input (b+1+C*ws.length) (lookupStart addr i (b+1) t) as ∧
      read (step (lookup zero addr scratch) input) (lookupStart addr i (b+1) t) as =
        lookupResult (C:=C) input v b u ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ (∀ p, p≠scratch → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let q := evaluate .copy addr scratch false ws
  let k := b+1+C*ws.length
  obtain ⟨as,t',ha,hfirst,hspace,hrows,hout⟩ :=
    bank_first_exit .copy addr scratch false (0 : Fin 1) input i b t ws hl hw hm
  have hlen : q.2.length=ws.length := eval_length ..
  have hleft := (hout b (.inl le_rfl)).trans hl
  have hright : t' (b+1+C*q.2.length)=marker := by rw [hlen,hout _ (.inr (by omega)),hm]
  have hzero : value (column zero q.2)=0 := by rw [other_column .copy addr scratch zero false ws hzs,hz]
  have hvalue := copy_destination addr scratch false ws
  obtain ⟨bs,u,ws',hb,hbs,hrb,hw',hlen',hc,ho⟩ :=
    absolute_bank_replay zero scratch hzs input i b t' q.2 hzero hleft hrows hright
  rw [hvalue] at hb hrb
  rw [hlen] at hb
  rw [hlen] at hbs hlen'
  obtain ⟨he,hbspace⟩ := entry_trace input i b t' hleft (k:=k) (by dsimp [k]; omega)
  let resume₂ := fun (_ : Fin 2) => (absolute zero scratch).initial
  have hs₂ : resumeConfig resume₂ (entryState 1 i (b+1) t')=absoluteStart (C:=C) i (b+1) t' := rfl
  obtain ⟨hs,hread⟩ := he.chain_bounded advanceEntry (absolute zero scratch) entryExit resume₂ input
    (0 : Fin 1) hbspace (hs₂.symm ▸ hbs)
  rw [hs₂,hrb] at hread
  change read (step (shifted zero scratch) input) (mapConfig leftPC (entryState 0 i b t')) ([0]++0::bs)=_ at hread
  let resume₁ := fun (_ : Fin (size C)) => (shifted zero scratch).initial
  have hs₁ : resumeConfig resume₁ (active (done q.1) i b t')=mapConfig leftPC (entryState 0 i b t') := rfl
  have hs' : BoundedTrace (shifted zero scratch) input k
      (resumeConfig resume₁ (active (done q.1) i b t')) ([0]++0::bs) := hs₁.symm ▸ hs
  obtain ⟨ht,hr⟩ := hfirst.chain_bounded (program .copy addr scratch false) (shifted zero scratch)
    (exit (C:=C)) resume₁ input (0 : Fin 1) hspace hs'
  rw [show resumeConfig resume₁ (active (done (evaluate .copy addr scratch false ws).1) i b t') =
      mapConfig leftPC (entryState 0 i b t') from hs₁,hread] at hr
  refine ⟨as++0::([0]++0::bs),u,ws',?_,ht,hr,hw',hlen',?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · intro p hp
    exact (hc p hp).trans (other_column .copy addr scratch p false ws hp)
  · intro p hp
    exact (ho p (by simpa only [hlen] using hp)).trans (hout p hp)

/-- Literal physical work-tape lookup, consuming only the scratch
copy of the address. The address column may itself be that scratch
column, in which case preservation is promised only for the others. -/
theorem compiled_lookup {C n : ℕ} (zero addr scratch : Fin C) (hzs : zero≠scratch)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) :
    let v := value (column addr ws)
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ws' : List (Row C)),
      as.length≤4*(4*(C*ws.length)+i.val+7+(v+1)*(4*(C*ws.length)+3)) ∧
      Within (compile (lookup zero addr scratch)) input (2*(b+1+C*ws.length)+1)
        (encode (lookupStart addr i (b+1) t)) as ∧
      read (unboundedStep (compile (lookup zero addr scratch)) input)
        (encode (lookupStart addr i (b+1) t)) as=encode (lookupResult (C:=C) input v b u) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ (∀ p, p≠scratch → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨as,u,ws',hf,hb,hr,hw',hlen',hc,ho⟩ :=
    lookup_replay zero addr scratch hzs input i b t ws hz hl hw hm
  refine ⟨expand as,u,ws',?_,hb.expand,?_,hw',hlen',hc,ho⟩
  · rw [Counter.expand_length]; exact Nat.mul_le_mul_left _ hf
  · rw [read_expand,hr]

end Wide
end P11.Complexity.WorkTape.TwoTrack
