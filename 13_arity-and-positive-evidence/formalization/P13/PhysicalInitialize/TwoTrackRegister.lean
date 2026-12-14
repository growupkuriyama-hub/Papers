import P13.PhysicalInputRead.TwoTrackCounter
import P13.PhysicalTableRead.TwoTrackRegisterValue
import P13.PhysicalInputRead.TwoTrackSpace

/-! The work tape stores two columns of equal width in row order
(left bit, right bit), delimited at either end. A fixed controller
copies, compares, adds or subtracts by moving strictly right, then
rewinds. No logical register is addressed by a Lean-level index in a
transition. All intermediate physical head positions are bounded. -/
namespace P11.Complexity.WorkTape.TwoTrack.Register

open P11.FixedTyping.LabelledGraph
open Counter (marker payload)

def scanPC (f : Bool) : Fin 10 := if f then 1 else 0
def secondPC (f a : Bool) : Fin 10 := if f then (if a then 5 else 4) else (if a then 3 else 2)
def backPC (f : Bool) : Fin 10 := if f then 7 else 6
def donePC (f : Bool) : Fin 10 := if f then 9 else 8

def action (mode : Mode) (s : Fin 10) (x : Symbol) : Op 10 :=
  if s.val<2 then
    let f := s.val==1
    if x.1 then .next (secondPC f x.2) x .stay .right
    else if x=marker then .next (backPC f) x .stay .left else .reject
  else if s.val<6 then
    if x.1 then
      let y := cell mode (s.val≥4) (s.val%2==1) x.2
      .next (scanPC y.1) (payload y.2) .stay .right
    else .reject
  else if s.val<8 then
    if x.1 then .next s x .stay .left
    else if x=marker then .next (donePC (s.val==7)) x .stay .stay else .reject
  else .next s x .stay .stay

def program (mode : Mode) (f : Bool) : Source 10 1 where
  initial := scanPC f
  action s _ x _ := action mode s x

def live {n : ℕ} (s : Fin 10) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config 10 n := some (some (s,i,j,t))

inductive Rows (t : ℕ → Symbol) : ℕ → List Row → Prop
  | nil (j) : Rows t j []
  | cons {j a b w} : t j=payload a → t (j+1)=payload b →
      Rows t (j+2) w → Rows t j ((a,b)::w)

theorem Rows.congr {t u : ℕ → Symbol} {j : ℕ} {w : List Row} (h : Rows t j w)
    (eq : ∀ p, j≤p → p<j+2*w.length → u p=t p) : Rows u j w := by
  induction h with
  | nil => exact .nil _
  | cons ha hb _ ih =>
    refine .cons ((eq _ le_rfl (by simp)).trans ha)
      ((eq _ (by omega) (by simp only [List.length_cons]; omega)).trans hb) (ih ?_)
    intro p hp hq
    simp only [List.length_cons] at eq
    exact eq p (by omega) (by omega)

theorem Rows.payload_at {t : ℕ → Symbol} {j : ℕ} {w : List Row} (h : Rows t j w)
    (p : ℕ) (hj : j≤p) (hp : p<j+2*w.length) : ∃ x, t p=payload x := by
  induction h with
  | nil => simp at hp; omega
  | @cons j a b w ha hb _ ih =>
    by_cases ha' : p=j
    · exact ⟨a,ha' ▸ ha⟩
    by_cases hb' : p=j+1
    · exact ⟨b,hb' ▸ hb⟩
    simp only [List.length_cons] at hp
    exact ih (by omega) (by omega)

private theorem next_step (mode : Mode) (f₀ : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) {j k : ℕ} {s u : Fin 10} {t : ℕ → Symbol} {b : Symbol} {d : Direction}
    (ha : action mode s (t j)=.next u b .stay d) (hm : moveNat d j=some k) :
    step (program mode f₀) input (live s i j t) 0=live u i k (put t j b) := by
  simp only [step,live,program,ha,move,hm]

private theorem scan_first (mode : Mode) (f₀ f a : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (ha : t j=payload a) :
    step (program mode f₀) input (live (scanPC f) i j t) 0 =
      live (secondPC f a) i (j+1) t := by
  have h : action mode (scanPC f) (t j)=.next (secondPC f a) (t j) .stay .right := by
    cases f <;> simp [ha,action,scanPC,payload]
  rw [next_step mode f₀ input i h (show moveNat .right j=some (j+1) from rfl),
    Counter.put_same]

private theorem scan_second (mode : Mode) (f₀ f a b : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (hb : t j=payload b) :
    step (program mode f₀) input (live (secondPC f a) i j t) 0 =
      live (scanPC (cell mode f a b).1) i (j+1) (put t j (payload (cell mode f a b).2)) := by
  apply next_step mode f₀ input i (d:=.right) ?_ rfl
  cases f <;> cases a <;> simp [hb,action,secondPC,payload] <;> rfl

private theorem scan_end (mode : Mode) (f₀ f : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (hr : t j=marker) (hj : 0<j) :
    step (program mode f₀) input (live (scanPC f) i j t) 0 =
      live (backPC f) i (j-1) t := by
  have h : action mode (scanPC f) (t j)=.next (backPC f) (t j) .stay .left := by
    cases f <;> simp [hr,action,scanPC,marker]
  rw [next_step mode f₀ input i h (show moveNat .left j=some (j-1) by
    simp [moveNat,ne_of_gt hj]),Counter.put_same]

private theorem back_bit (mode : Mode) (f₀ f : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (hj : 0<j) {a : Bool} (ha : t j=payload a) :
    step (program mode f₀) input (live (backPC f) i j t) 0 =
      live (backPC f) i (j-1) t := by
  have h : action mode (backPC f) (t j)=.next (backPC f) (t j) .stay .left := by
    cases f <;> simp [ha,action,backPC,payload] <;> rfl
  rw [next_step mode f₀ input i h (show moveNat .left j=some (j-1) by
    simp [moveNat,ne_of_gt hj]),Counter.put_same]

private theorem back_end (mode : Mode) (f₀ f : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (hl : t j=marker) :
    step (program mode f₀) input (live (backPC f) i j t) 0 =
      live (donePC f) i j t := by
  have h : action mode (backPC f) (t j)=.next (donePC f) (t j) .stay .stay := by
    cases f <;> simp [hl,action,backPC,marker] <;> rfl
  rw [next_step mode f₀ input i h (show moveNat .stay j=some j from rfl),Counter.put_same]

private structure Replay {n : ℕ} (m : Source 10 1) (input : Fin n → Bool)
    (k fuel : ℕ) (start finish : Config 10 n) : Prop where
  exec : read (step m input) start (List.replicate fuel 0)=finish
  space : BoundedTrace m input k start (List.replicate fuel 0)

private theorem Replay.push {n k fuel : ℕ} {m : Source 10 1} {input : Fin n → Bool}
    {s t u : Config 10 n} (head_le : head s≤k) (hs : step m input s 0=t)
    (hr : Replay m input k fuel t u) : Replay m input k (fuel+1) s u := by
  constructor
  · rw [List.replicate_succ,read_cons,hs,hr.exec]
  · rw [List.replicate_succ]
    exact .cons head_le (hs ▸ hr.space)

private theorem Replay.finish {n k : ℕ} {m : Source 10 1} {input : Fin n → Bool}
    {s : Config 10 n} (hs : head s≤k) : Replay m input k 0 s s := by
  exact ⟨rfl,.nil hs⟩

private theorem append_trace {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    {s : Config q n} {u v : List (Fin c)} (hu : BoundedTrace m input k s u)
    (hv : BoundedTrace m input k (read (step m input) s u) v) :
    BoundedTrace m input k s (u++v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => exact .cons h (ih hv)

private theorem Replay.join {n k a b : ℕ} {m : Source 10 1} {input : Fin n → Bool}
    {s t u : Config 10 n} (ha : Replay m input k a s t) (hb : Replay m input k b t u) :
    Replay m input k (a+b) s u := by
  constructor
  · rw [List.replicate_add,read_append,ha.exec,hb.exec]
  · rw [List.replicate_add]
    exact append_trace ha.space (ha.exec.symm ▸ hb.space)

private theorem forward (mode : Mode) (f₀ f : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (j k : ℕ) (t : ℕ → Symbol) (w : List Row)
    (hj : 0<j) (hk : j+2*w.length≤k) (hw : Rows t j w) (hm : t (j+2*w.length)=marker) :
    ∃ u, Replay (program mode f₀) input k (2*w.length+1) (live (scanPC f) i j t)
        (live (backPC (run mode f w).1) i (j+2*w.length-1) u) ∧
      Rows u j (run mode f w).2 ∧
      (∀ p, p<j ∨ j+2*w.length≤p → u p=t p) := by
  induction w generalizing j f t with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hk hm ⊢
    refine ⟨t,?_,.nil _,fun _ _ => rfl⟩
    apply Replay.push (t:=live (backPC f) i (j-1) t)
    · change j≤k; exact hk
    · exact scan_end mode f₀ f input i j t hm hj
    · apply Replay.finish
      change j-1≤k; omega
  | cons ab w ih =>
    rcases ab with ⟨a,b⟩
    cases hw with
    | cons ha hb hw =>
      let q := cell mode f a b
      let v := put t (j+1) (payload q.2)
      have hn (p : ℕ) (hp : p≠j+1) : v p=t p := by simp [v,put,hp]
      have hpos : j+2+2*w.length=j+2*(w.length+1) := by omega
      have hm' : v (j+2+2*w.length)=marker := by
        rw [hn _ (by omega),hpos]
        exact hm
      obtain ⟨u,hr,hu,hout⟩ := ih q.1 (j+2) v (by omega)
        (by simp only [List.length_cons] at hk; omega)
        (hw.congr (fun p hp _ => hn p (by omega))) hm'
      simp only [List.length_cons] at hk ⊢
      rw [←hpos]
      change ∃ u, Replay _ _ k _ _ (live (backPC (run mode q.1 w).1) i _ u) ∧
        Rows u j ((a,q.2)::(run mode q.1 w).2) ∧ _
      refine ⟨u,?_,.cons ?_ ?_ hu,?_⟩
      · rw [show 2*(w.length+1)+1=(2*w.length+1)+1+1 by omega]
        apply Replay.push (t:=live (secondPC f a) i (j+1) t)
        · change j≤k; omega
        · exact scan_first mode f₀ f a input i j t ha
        · apply Replay.push (t:=live (scanPC q.1) i (j+2) v)
          · change j+1≤k; omega
          · simpa only [Nat.add_assoc] using scan_second mode f₀ f a b input i (j+1) t hb
          · exact hr
      · rw [hout _ (.inl (by omega)),hn _ (by omega),ha]
      · rw [hout _ (.inl (by omega))]
        simp [v,put]
      · intro p hp
        rw [hout _ (by omega),hn _ (by omega)]

private theorem backward (mode : Mode) (f₀ f : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (b r k : ℕ) (t : ℕ → Symbol) (hl : t b=marker) (hk : b+r≤k)
    (hw : ∀ p, b<p → p≤b+r → ∃ x, t p=payload x) :
    Replay (program mode f₀) input k (r+1) (live (backPC f) i (b+r) t)
      (live (donePC f) i b t) := by
  induction r with
  | zero =>
    apply Replay.push hk (back_end mode f₀ f input i b t hl)
    apply Replay.finish
    exact hk
  | succ r ih =>
    obtain ⟨x,hx⟩ := hw (b+(r+1)) (by omega) le_rfl
    apply Replay.push hk (back_bit mode f₀ f input i _ t (by omega) hx)
    rw [show b+(r+1)-1=b+r by omega]
    exact ih (by omega) (fun p h₁ h₂ => hw p h₁ (by omega))

/-- Both the exact virtual time and the physical all-prefix space
bound include the right delimiter and the final rewind. -/
theorem compiled_register (mode : Mode) (f : Bool) {n : ℕ} (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (w : List Row)
    (hl : t b=marker) (hw : Rows t (b+1) w) (hm : t (b+1+2*w.length)=marker) :
    ∃ (choices : List (Fin 1)) (u : ℕ → Symbol),
      choices.length=16*w.length+8 ∧
      Within (compile (program mode f)) input (2*(b+1+2*w.length)+1)
        (encode (live (scanPC f) i (b+1) t)) choices ∧
      read (unboundedStep (compile (program mode f)) input)
        (encode (live (scanPC f) i (b+1) t)) choices =
          encode (live (donePC (run mode f w).1) i b u) ∧
      Rows u (b+1) (run mode f w).2 ∧ (∀ p, p≤b ∨ b+2*w.length<p → u p=t p) := by
  let k := b+1+2*w.length
  obtain ⟨u,hf,hu,ho⟩ := forward mode f f input i (b+1) k t w (by omega) le_rfl hw hm
  have hl' : u b=marker := (ho b (.inl (by omega))).trans hl
  have hb := backward mode f (run mode f w).1 input i b (2*w.length) k u hl'
    (by dsimp [k]; omega) (fun p hp hq =>
      hu.payload_at p (by omega) (by rw [run_length]; omega))
  rw [show b+1+2*w.length-1=b+2*w.length by omega] at hf
  have h := hf.join hb
  refine ⟨expand (List.replicate _ 0),u,?_,h.space.expand,?_,hu,
    fun p hp => ho p (by omega)⟩
  · rw [Counter.expand_length,List.length_replicate]
    omega
  · rw [read_expand,h.exec]

end P11.Complexity.WorkTape.TwoTrack.Register
