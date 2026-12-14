import P13.PhysicalInputRead.TwoTrackCounter
import P13.PhysicalInitialize.TwoTrackLengthValue
import P13.PhysicalInputRead.TwoTrackSpace

/-! A fixed head-motion table initializes a growing binary counter on
a blank work tape and increments it once per input data bit. The
input length is not supplied to the table. -/
namespace P11.Complexity.WorkTape.TwoTrack.Length

open P11.FixedTyping.LabelledGraph
open Counter (Bits marker payload value)

def action (s : Fin 7) (x : InputSymbol) (d : Symbol) : Op 7 :=
  match s.val with
  | 0 => if x=.leftEnd ∧ d=blank then .next 1 marker .stay .right else .reject
  | 1 => if d=blank then .next 2 marker .right .left else .reject
  | 2 => if d=marker then
      match x with
      | .leftEnd => .reject
      | .rightEnd => .next 6 d .stay .stay
      | .bit _ => .next 3 d .right .right
    else .reject
  | 3 => if d.1 then
      if d.2 then .next 3 (payload false) .stay .right
      else .next 5 (payload true) .stay .stay
    else if d=marker then .next 4 (payload true) .stay .right else .reject
  | 4 => if d=blank then .next 5 marker .stay .left else .reject
  | 5 => if d.1 then .next 5 d .stay .left
      else if d=marker then .next 2 d .stay .stay else .reject
  | _ => .next s d .stay .stay

def program : Source 7 1 where
  initial := 0
  action s x d _ := action s x d

def live {n : ℕ} (s : Fin 7) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config 7 n := some (some (s,i,j,t))

theorem next_step {n : ℕ} (input : Fin n → Bool)
    {i i' : Fin (n+2)} {s u : Fin 7} {t : ℕ → Symbol} {j p : ℕ}
    {b : Symbol} {di dj : Direction}
    (hc : action s (readInput input i) (t j)=.next u b di dj)
    (hi : move di i=some i') (hm : moveNat dj j=some p) :
    step program input (live s i j t) 0 = live u i' p (put t j b) := by
  simp only [live,step,program,hc,hi,hm]

/-- Length and all-prefix physical space are transported together
through the virtual proof. -/
structure Replay {n : ℕ} (input : Fin n → Bool) (k fuel : ℕ)
    (s t : Config 7 n) : Prop where
  exec : read (step program input) s (List.replicate fuel 0)=t
  space : BoundedTrace program input k s (List.replicate fuel 0)

theorem Replay.push {n k fuel : ℕ} {input : Fin n → Bool}
    {s t u : Config 7 n} (hs : head s≤k) (h : step program input s 0=t)
    (hr : Replay input k fuel t u) : Replay input k (fuel+1) s u := by
  constructor
  · rw [List.replicate_succ,read_cons,h,hr.exec]
  · rw [List.replicate_succ]
    exact .cons hs (h ▸ hr.space)

theorem Replay.finish {n k : ℕ} {input : Fin n → Bool}
    {s : Config 7 n} (h : head s≤k) : Replay input k 0 s s :=
  ⟨rfl,.nil h⟩

private theorem append_trace {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    {s : Config q n} {u v : List (Fin c)} (hu : BoundedTrace m input k s u)
    (hv : BoundedTrace m input k (read (step m input) s u) v) :
    BoundedTrace m input k s (u++v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => exact .cons h (ih hv)

theorem Replay.join {n k a b : ℕ} {input : Fin n → Bool}
    {s t u : Config 7 n} (ha : Replay input k a s t) (hb : Replay input k b t u) :
    Replay input k (a+b) s u := by
  constructor
  · rw [List.replicate_add,read_append,ha.exec,hb.exec]
  · rw [List.replicate_add]
    exact append_trace ha.space (ha.exec.symm ▸ hb.space)

/-- The segment starting at j contains the little-endian bits, then
a delimiter, and everything to its right is still blank. -/
structure EndFrame (t : ℕ → Symbol) (j : ℕ) (w : List Bool) : Prop where
  bits : Bits t j w
  delimiter : t (j+w.length)=marker
  fresh : ∀ p, j+w.length<p → t p=blank

private theorem scan_true {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) (h : t j=payload true) :
    step program input (live 3 i j t) 0 = live 3 i (j+1) (put t j (payload false)) := by
  apply next_step input (di:=.stay) (dj:=.right) ?_ rfl rfl
  rw [h]; rfl

private theorem scan_false {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) (h : t j=payload false) :
    step program input (live 3 i j t) 0 = live 5 i j (put t j (payload true)) := by
  apply next_step input (di:=.stay) (dj:=.stay) ?_ rfl rfl
  rw [h]; rfl

private theorem scan_expand {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) (h : t j=marker) :
    step program input (live 3 i j t) 0 = live 4 i (j+1) (put t j (payload true)) := by
  apply next_step input (di:=.stay) (dj:=.right) ?_ rfl rfl
  rw [h]; rfl

private theorem seal_step {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) (h : t (j+1)=blank) :
    step program input (live 4 i (j+1) t) 0 = live 5 i j (put t (j+1) marker) := by
  apply next_step input (di:=.stay) (dj:=.left) ?_ rfl (by simp [moveNat])
  rw [h]; rfl

private theorem back_bit {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) {x : Bool} (h : t (j+1)=payload x) :
    step program input (live 5 i (j+1) t) 0 = live 5 i j t := by
  have hh : action 5 (readInput input i) (t (j+1))=.next 5 (t (j+1)) .stay .left := by rw [h]; rfl
  rw [next_step input hh rfl (show moveNat .left (j+1)=some j by simp [moveNat]),Counter.put_same]

private theorem back_end {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (h : t b=marker) :
    step program input (live 5 i b t) 0 = live 2 i b t := by
  have hh : action 5 (readInput input i) (t b)=.next 2 (t b) .stay .stay := by rw [h]; rfl
  rw [next_step input hh rfl rfl,Counter.put_same]

/-- Replay a ripple from the current segment. If it overflows, the
former delimiter becomes the high bit and a new delimiter is
written into the next blank cell. -/
theorem forward {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (k j : ℕ) (t : ℕ → Symbol) (w : List Bool) (h : EndFrame t j w)
    (hk : j+(bump w).length≤k) :
    ∃ f p u, f≤w.length+2 ∧ j≤p ∧ p<j+(bump w).length ∧
      Replay input k f (live 3 i j t) (live 5 i p u) ∧ EndFrame u j (bump w) ∧
      (∀ x, x<j → u x=t x) := by
  induction w generalizing j t with
  | nil =>
    have hr : t j=marker := by simpa using h.delimiter
    let v := put t j (payload true)
    have hblank : v (j+1)=blank := by
      have hh := h.fresh (j+1) (by simp)
      simp [v,put,hh]
    let u := put v (j+1) marker
    have h₀ : j+1≤k := hk
    refine ⟨2,j,u,by simp,le_rfl,by simp [bump],?_,⟨?_,?_,?_⟩,?_⟩
    · exact Replay.push (show j≤k by omega) (scan_expand input i j t hr)
        (Replay.push h₀ (seal_step input i j v hblank) (Replay.finish (show j≤k by omega)))
    · exact .cons (by simp [u,v,put]) (.nil _)
    · simp [u,put,bump]
    · intro p hp
      have h₁ : j+1<p := hp
      simp [u,v,put,show p≠j+1 by omega,show p≠j by omega,h.fresh p (by simp; omega)]
    · intro p hp
      simp [u,v,put,show p≠j+1 by omega,show p≠j by omega]
  | cons a w ih =>
    cases h with
    | mk hb hm hf =>
      cases hb with
      | cons ha hw =>
        cases a with
        | false =>
          let u := put t j (payload true)
          have hsame (p : ℕ) (hp : j<p) : u p=t p :=
            by simp [u,put,ne_of_gt hp]
          have h₀ : j≤k := by simp only [bump,List.length_cons] at hk; omega
          refine ⟨1,j,u,by simp,le_rfl,by simp [bump],?_,
            ⟨.cons (by simp [u,put]) (hw.congr ?_),?_,?_⟩,?_⟩
          · exact Replay.push h₀ (scan_false input i j t ha) (Replay.finish h₀)
          · intro p hp _; exact hsame p (by omega)
          · simp only [bump,List.length_cons] at hm ⊢
            rw [hsame _ (by omega),hm]
          · intro p hp
            simp only [bump,List.length_cons] at hp
            rw [hsame _ (by omega),hf p (by simpa using hp)]
          · intro p hp; simp [u,put,ne_of_lt hp]
        | true =>
          let v := put t j (payload false)
          have hv (p : ℕ) (hp : p≠j) : v p=t p := by simp [v,put,hp]
          have hpos : j+1+w.length=j+(w.length+1) := by omega
          have hs : EndFrame v (j+1) w :=
            ⟨hw.congr (fun p hp _ => hv p (by omega)),by rw [hv _ (by omega),hpos]; exact hm,
              fun p hp => (hv p (by omega)).trans (hf p (by simpa only [List.length_cons,←hpos] using hp))⟩
          simp only [bump,List.length_cons] at hk ⊢
          obtain ⟨f,p,u,hle,hp,hp',hr,hh,ho⟩ := ih (j+1) v hs (by omega)
          refine ⟨f+1,p,u,by omega,by omega,by omega,
            Replay.push (show j≤k by omega) (scan_true input i j t ha) hr,⟨?_,?_,?_⟩,?_⟩
          · exact .cons (by rw [ho _ (by omega)]; simp [v,put]) hh.bits
          · simpa only [Nat.add_right_comm j 1 (bump w).length] using hh.delimiter
          · intro x hx
            exact hh.fresh x (by simp only [List.length_cons] at hx; omega)
          · intro x hx
            rw [ho _ (by omega),hv _ (by omega)]

private theorem backward {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (b r k : ℕ) (t : ℕ → Symbol) (hl : t b=marker) (hk : b+r≤k)
    (hp : ∀ p, b<p → p≤b+r → ∃ x, t p=payload x) :
    Replay input k (r+1) (live 5 i (b+r) t) (live 2 i b t) := by
  induction r with
  | zero => exact Replay.push hk (back_end input i b t hl) (Replay.finish hk)
  | succ r ih =>
    obtain ⟨x,hx⟩ := hp (b+(r+1)) (by omega) le_rfl
    exact Replay.push hk (back_bit input i (b+r) t (by simpa [Nat.add_assoc] using hx))
      (ih (by omega) (fun p h₁ h₂ => hp p h₁ (by omega)))

theorem grow_replay {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (k b : ℕ) (t : ℕ → Symbol) (w : List Bool) (h : EndFrame t (b+1) w)
    (hl : t b=marker) (hk : b+1+(bump w).length≤k) :
    ∃ f u, f≤w.length+(bump w).length+3 ∧
      Replay input k f (live 3 i (b+1) t) (live 2 i b u) ∧
      EndFrame u (b+1) (bump w) ∧ (∀ p, p≤b → u p=t p) := by
  obtain ⟨f,p,u,hf,hp,hp',hr,hn,ho⟩ := forward input i k (b+1) t w h hk
  let r := p-b
  have he : b+r=p := by dsimp [r]; omega
  have h₀ := backward input i b r k u ((ho b (by omega)).trans hl)
    (by rw [he]; omega) (fun j hj hj' => hn.bits.payload_at j (by omega) (by omega))
  rw [he] at h₀
  refine ⟨f+(r+1),u,?_,hr.join h₀,hn,fun j hj => ho j (by omega)⟩
  dsimp [r]
  omega

end P11.Complexity.WorkTape.TwoTrack.Length
