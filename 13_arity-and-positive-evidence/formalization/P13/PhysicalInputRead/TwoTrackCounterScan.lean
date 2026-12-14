import P13.PhysicalInputRead.TwoTrackAcceptance
import P13.PhysicalInputRead.TwoTrackCounterValue

/-! Fixed control for modular increment and decrement, using wide-cell
symbols only as a source language for the verified binary compiler.
Both delimiters and all symbols outside the payload are preserved. -/
namespace P11.Complexity.WorkTape.TwoTrack.Counter

open P11.FixedTyping.LabelledGraph

def marker : Symbol := (false,true)
def payload (b : Bool) : Symbol := (true,b)

def scanPC : Fin 5 := 0
def returnPC (wrapped : Bool) : Fin 5 := if wrapped then 2 else 1
def donePC (wrapped : Bool) : Fin 5 := if wrapped then 4 else 3

def action (carry : Bool) (pc : Fin 5) (x : Symbol) : Op 5 :=
  if pc=scanPC then
    if x.1 then
      if x.2=carry then .next scanPC (payload (!carry)) .stay .right
      else .next (returnPC false) (payload carry) .stay .stay
    else if x=marker then .next (returnPC true) x .stay .left else .reject
  else if pc=returnPC false then
    if x=marker then .next (donePC false) x .stay .stay
    else if x.1 then .next pc x .stay .left else .reject
  else if pc=returnPC true then
    if x=marker then .next (donePC true) x .stay .stay
    else if x.1 then .next pc x .stay .left else .reject
  else .next pc x .stay .stay

def program (carry : Bool) : Source 5 1 where
  initial := scanPC
  action pc _ x _ := action carry pc x

def live {n : ℕ} (pc : Fin 5) (inputPos : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config 5 n := some (some (pc,inputPos,j,t))

@[simp] theorem put_same (t : ℕ → Symbol) (j : ℕ) : put t j (t j)=t := by
  funext p
  by_cases h : p=j <;> simp [put,h]

theorem localNext (carry : Bool) {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    {s u : Fin 5} {t : ℕ → Symbol} {j p : ℕ} {b : Symbol} {d : Direction}
    (hc : action carry s (t j)=.next u b .stay d) (hm : moveNat d j=some p) :
    step (program carry) input (live s i j t) 0=live u i p (put t j b) := by
  simp only [live,step,program,hc,move,hm]

inductive Bits (t : ℕ → Symbol) : ℕ → List Bool → Prop
  | nil (j) : Bits t j []
  | cons {j b w} : t j=payload b → Bits t (j+1) w → Bits t j (b::w)

theorem Bits.congr {t u : ℕ → Symbol} {j : ℕ} {w : List Bool} (h : Bits t j w)
    (eq : ∀ p, j≤p → p<j+w.length → u p=t p) : Bits u j w := by
  induction h with
  | nil => exact .nil _
  | @cons j b w h hw ih =>
    refine .cons ((eq j (by omega) (by simp)).trans h) (ih ?_)
    intro p hp hq
    simp only [List.length_cons] at *
    exact eq p (by omega) (by omega)

theorem Bits.payload_at {t : ℕ → Symbol} {j : ℕ} {w : List Bool} (h : Bits t j w)
    (p : ℕ) (hp : j≤p) (hq : p<j+w.length) : ∃ b, t p=payload b := by
  induction h with
  | nil => simp at hq; omega
  | @cons j b w hb hw ih =>
    by_cases e : p=j
    · subst p; exact ⟨b,hb⟩
    · simp only [List.length_cons] at hq
      exact ih (by omega) (by omega)

private theorem scan_empty (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (hj : 0<j) (ht : t j=marker) :
    step (program carry) input (live scanPC i j t) 0=live (returnPC true) i (j-1) t := by
  have h : action carry scanPC (t j)=.next (returnPC true) (t j) .stay .left := by
    simp [ht,action,marker]
  rw [localNext carry input i (p:=j-1) h (by simp [moveNat,ne_of_gt hj]),put_same]

private theorem scan_carry (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (ht : t j=payload carry) :
    step (program carry) input (live scanPC i j t) 0=
      live scanPC i (j+1) (put t j (payload (!carry))) :=
  localNext carry input i (d:=.right) (p:=j+1) (by simp [ht,action,payload]) rfl

private theorem scan_stop (carry b : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (ht : t j=payload b) (hb : b≠carry) :
    step (program carry) input (live scanPC i j t) 0=
      live (returnPC false) i j (put t j (payload carry)) :=
  localNext carry input i (d:=.stay) (p:=j) (by simp [ht,action,payload,hb]) rfl

/-- Forward ripple scanning: a concrete finite execution ends in the
return state, implements the functional bit-list operation, and writes
nowhere beyond the supplied payload. -/
theorem scan_correct (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (t : ℕ → Symbol) (j : ℕ) (w : List Bool)
    (hj : 0<j) (hw : Bits t j w) (hm : t (j+w.length)=marker) :
    ∃ fuel p u, fuel≤w.length+1 ∧ j-1≤p ∧ p<j+w.length ∧
      read (step (program carry) input) (live scanPC i j t) (List.replicate fuel 0) =
        live (returnPC (ripple carry w).1) i p u ∧
      Bits u j (ripple carry w).2 ∧ (∀ k, k<j ∨ j+w.length≤k → u k=t k) := by
  induction w generalizing j t with
  | nil =>
    have he : t j=marker := by simpa using hm
    refine ⟨1,j-1,t,by simp,le_rfl,by simp; omega,?_,.nil _,fun _ _ => rfl⟩
    simpa [ripple,read_cons,read_nil] using scan_empty carry input i t j hj he
  | cons b w ih =>
    cases hw with
    | cons ht hs =>
      by_cases hb : b=carry
      · subst b
        let t' := put t j (payload (!carry))
        have hn : ∀ k, j<k → t' k=t k := by intro k hk; simp [t',put,show k≠j by omega]
        have hw' : Bits t' (j+1) w := hs.congr (fun k hk _ => hn k (by omega))
        have hm' : t' (j+1+w.length)=marker := by
          rw [hn _ (by omega)]
          simpa only [List.length_cons,Nat.add_right_comm j 1 w.length] using hm
        obtain ⟨f,p,u,hf,hp,hq,hread,hbits,houtside⟩ := ih t' (j+1) (by omega) hw' hm'
        simp only [ripple,if_pos rfl]
        refine ⟨f+1,p,u,by simp only [List.length_cons]; omega,by omega,?_,?_,?_,?_⟩
        · simp only [List.length_cons]; omega
        · rw [List.replicate_succ,read_cons,scan_carry carry input i t j ht]
          exact hread
        · refine .cons ?_ hbits
          rw [houtside j (.inl (by omega))]
          simp [t',put]
        · intro k hk
          have hk0 : k≠j := by simp only [List.length_cons] at hk; omega
          rw [houtside k (by simp only [List.length_cons] at hk; omega)]
          simp [t',put,hk0]
      · let u := put t j (payload carry)
        simp only [ripple,if_neg hb]
        refine ⟨1,j,u,by simp,by omega,by simp,?_,?_,?_⟩
        · simpa [read_cons,read_nil,u] using scan_stop carry b input i t j ht hb
        · refine .cons (by simp [u,put]) (hs.congr ?_)
          intro k hk _
          simp [u,put,show k≠j by omega]
        · intro k hk
          have hne : k≠j := by simp only [List.length_cons] at hk; omega
          simp [u,put,hne]

end P11.Complexity.WorkTape.TwoTrack.Counter
