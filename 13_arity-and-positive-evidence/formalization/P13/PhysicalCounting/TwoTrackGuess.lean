import P13.PhysicalTableRead.TwoTrackWideExit

/-! The vertex guess writes exactly one freely chosen bit per row.
The other bits of the choice stream have no effect. No tape address,
width, or candidate value is stored in finite control. -/
namespace P11.Complexity.WorkTape.TwoTrack.Guess

open P11.FixedTyping.LabelledGraph
open Counter (marker payload)
open Wide (Row RowBits Rows writeCol)
abbrev Stage (C : ℕ) := Fin C ⊕ Bool
def codec (C : ℕ) : Fin (C+2) ≃ Stage C :=
  finSumFinEquiv.symm.trans ((Equiv.refl (Fin C)).sumCongr finTwoEquiv)

def ready {C : ℕ} (dst : Fin C) : Stage C := .inl (Wide.first dst)
def rewind {C : ℕ} : Stage C := .inr false
def done {C : ℕ} : Stage C := .inr true

def bit (a : Fin 2) : Bool := a.val == 1

def action {C : ℕ} (dst : Fin C) (s : Stage C) (x : Symbol) (a : Fin 2) :
    Option (Stage C × Symbol × Direction) :=
  match s with
  | .inl p =>
    if x.1 then
      let y := if p=dst then payload (bit a) else x
      if h : p.val+1<C then some (.inl ⟨p.val+1,h⟩,y,.right)
      else some (ready dst,y,.right)
    else if x=marker ∧ p.val=0 then some (rewind,x,.left)
    else none
  | .inr false =>
    if x.1 then some (rewind,x,.left)
    else if x=marker then some (done,x,.stay)
    else none
  | .inr true => some (done,x,.stay)

def program {C : ℕ} (dst : Fin C) : Source (C+2) 2 where
  initial := (codec C).symm (ready dst)
  action p _ x a :=
    match action dst (codec C p) x a with
    | some (q,out,d) => .next ((codec C).symm q) out .stay d
    | none => .reject

def active {C n : ℕ} (s : Stage C) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (C+2) n := some (some ((codec C).symm s,i,j,t))

def exit {C : ℕ} (p : Fin (C+2)) : Bool :=
  match codec C p with
  | .inl _ => false
  | .inr b => b

@[simp] theorem at_scan {C n : ℕ} (p : Fin C) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    atExit (exit (C:=C)) (active (.inl p) i j t)=false := by simp [atExit,active,exit]

@[simp] theorem at_rewind {C n : ℕ} (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    atExit (exit (C:=C)) (active rewind i j t)=false := by simp [atExit,active,exit,rewind]

@[simp] theorem at_done {C n : ℕ} (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    atExit (exit (C:=C)) (active done i j t)=true := by simp [atExit,active,exit,done]

private theorem local_step {C n : ℕ} (dst : Fin C) (input : Fin n → Bool)
    (i : Fin (n+2)) (a : Fin 2)
    {s u : Stage C} {t : ℕ → Symbol} {j p : ℕ} {b : Symbol} {d : Direction}
    (h : action dst s (t j) a=some (u,b,d)) (hm : moveNat d j=some p) :
    step (program dst) input (active s i j t) a=active u i p (put t j b) := by
  simp only [step,active,program,Equiv.apply_symm_apply,h,hm,move]

private theorem local_same {C n : ℕ} (dst : Fin C) (input : Fin n → Bool)
    (i : Fin (n+2)) (a : Fin 2)
    {s u : Stage C} {t : ℕ → Symbol} {j p : ℕ} {d : Direction}
    (h : action dst s (t j) a=some (u,t j,d)) (hm : moveNat d j=some p) :
    step (program dst) input (active s i j t) a=active u i p t := by
  rw [local_step dst input i a h hm,Counter.put_same]

def script (a : ℕ → Fin 2) (s : ℕ) : ℕ → List (Fin 2)
  | 0 => []
  | r+1 => a s :: script a (s+1) r

@[simp] theorem script_length (a : ℕ → Fin 2) (s l : ℕ) : (script a s l).length=l := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih => simp [script,ih]

theorem script_add (a : ℕ → Fin 2) (s l r : ℕ) :
    script a s (l+r)=script a s l ++ script a (s+l) r := by
  induction l generalizing s with
  | zero => simp [script]
  | succ l ih =>
    rw [show l+1+r=(l+r)+1 by omega,script,script,ih,List.cons_append]
    rw [show s+1+l=s+(l+1) by omega]

private abbrev Run {C n : ℕ} (dst : Fin C) (input : Fin n → Bool) (k : ℕ)
    (p : Config (C+2) n) (w : List (Fin 2)) (u : Config (C+2) n) :=
  BeforeExit (program dst) input (exit (C:=C)) p w u ∧ BoundedTrace (program dst) input k p w

private theorem push {C n k : ℕ} {dst : Fin C} {input : Fin n → Bool}
    {p q u : Config (C+2) n} {a : Fin 2} {w : List (Fin 2)}
    (hp : head p≤k) (he : atExit (exit (C:=C)) p=false) (h : step (program dst) input p a=q)
    (hrest : Run dst input k q w u) : Run dst input k p (a::w) u :=
  ⟨.cons he (h ▸ hrest.1),.cons hp (h ▸ hrest.2)⟩

private theorem join {C n k : ℕ} {dst : Fin C} {input : Fin n → Bool}
    {p q u : Config (C+2) n} {w z : List (Fin 2)}
    (h : Run dst input k p w q) (h' : Run dst input k q z u) :
    Run dst input k p (w++z) u := by
  have hb := h.1
  have hb' := h'.1
  refine ⟨?_,h.2.append (h.1.replay.symm ▸ h'.2)⟩
  clear h h'
  induction hb with
  | nil => exact hb'
  | cons he _ ih => exact .cons he (ih hb')

private def partialTape {C : ℕ} (dst : Fin C) (j : ℕ) (z : Bool)
    (t : ℕ → Symbol) (p : ℕ) : ℕ → Symbol :=
  if dst.val<p then put t (j+dst.val) (payload z) else t

private theorem partial_read {C : ℕ} (dst p : Fin C) (j : ℕ) (z : Bool) (t : ℕ → Symbol) :
    partialTape dst j z t p.val (j+p.val)=t (j+p.val) := by
  by_cases h : dst.val<p.val
  · simp [partialTape,h,put,show p.val≠dst.val by omega]
  · simp [partialTape,h]

private theorem partial_write {C : ℕ} (dst p : Fin C) (j : ℕ) (z : Bool) (t : ℕ → Symbol) :
    put (partialTape dst j z t p.val) (j+p.val) (if p=dst then payload z else t (j+p.val)) =
      partialTape dst j z t (p.val+1) := by
  by_cases h : p=dst
  · subst p; simp [partialTape]
  · rw [if_neg h,←partial_read dst p j z t,Counter.put_same]
    have hm : dst.val≠p.val := fun h' => h (Fin.ext h'.symm)
    by_cases hx : dst.val<p.val
    · simp [partialTape,hx,show dst.val<p.val+1 by omega]
    · simp [partialTape,hx,show ¬ dst.val<p.val+1 by omega]

private theorem row_from {C n : ℕ} (dst : Fin C) (input : Fin n → Bool)
    (i : Fin (n+2)) (k j s : ℕ) (t : ℕ → Symbol) (w : Row C)
    (h : RowBits t j w) (hk : j+C≤k) (a : ℕ → Fin 2) (p : Fin C)
    (r : ℕ) (hp : p.val+r+1=C) :
    let z := bit (a (s+dst.val))
    Run dst input k (active (.inl p) i (j+p.val) (partialTape dst j z t p.val))
      (script a (s+p.val) (r+1)) (active (ready dst) i (j+C) (put t (j+dst.val) (payload z))) := by
  let z := bit (a (s+dst.val))
  change Run dst input k _ _ _
  induction r generalizing p with
  | zero =>
    have hs : j+p.val≤k := by omega
    have hact : action dst (.inl p) (partialTape dst j z t p.val (j+p.val)) (a (s+p.val)) =
        some (ready dst,(if p=dst then payload z else t (j+p.val)),.right) := by
      rw [partial_read]
      simp only [h p,action,payload,if_true,dif_neg (show ¬ p.val+1<C by omega)]
      by_cases hpd : p=dst
      · subst p; rfl
      · simp only [if_neg hpd]
    have hstep := local_step dst input i (a (s+p.val)) hact
      (show moveNat .right (j+p.val)=some (j+C) by simp [moveNat]; omega)
    rw [partial_write,show p.val+1=C by omega,show partialTape dst j z t C=_ from if_pos dst.isLt] at hstep
    exact push (show head (active (.inl p) i (j+p.val) (partialTape dst j z t p.val))≤k from hs)
      (at_scan p i _ _) hstep ⟨.nil _,.nil hk⟩
  | succ r ih =>
    have hs : j+p.val≤k := by omega
    have hn : p.val+1<C := by omega
    let pn : Fin C := ⟨p.val+1,hn⟩
    have hact : action dst (.inl p) (partialTape dst j z t p.val (j+p.val)) (a (s+p.val)) =
        some (.inl pn,(if p=dst then payload z else t (j+p.val)),.right) := by
      rw [partial_read]
      simp only [h p,action,payload,if_true,dif_pos hn,pn]
      by_cases hpd : p=dst
      · subst p; rfl
      · simp only [if_neg hpd]
    have hstep := local_step dst input i (a (s+p.val)) hact
      (show moveNat .right (j+p.val)=some (j+pn.val) by simp [moveNat,pn,Nat.add_assoc])
    rw [partial_write] at hstep
    have htail := ih pn (by dsimp [pn]; omega)
    rw [show s+pn.val=(s+p.val)+1 by dsimp [pn]; omega] at htail
    exact push (show head (active (.inl p) i (j+p.val) (partialTape dst j z t p.val))≤k from hs)
      (at_scan p i _ _) hstep htail

def fill {C : ℕ} (dst : Fin C) (a : ℕ → Fin 2) (s : ℕ) : List (Row C) → List (Row C)
  | [] => []
  | w::ws => writeCol dst (bit (a (s+dst.val))) w :: fill dst a (s+C) ws

@[simp] theorem fill_length {C : ℕ} (dst : Fin C) (a : ℕ → Fin 2) (s : ℕ)
    (ws : List (Row C)) : (fill dst a s ws).length=ws.length := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => simp [fill,ih]

private theorem forward {C n : ℕ} (dst : Fin C) (input : Fin n → Bool)
    (i : Fin (n+2)) (k j s : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (h : Rows t j ws) (hk : j+C*ws.length≤k) (a : ℕ → Fin 2) :
    ∃ u, Run dst input k (active (ready dst) i j t) (script a s (C*ws.length))
        (active (ready dst) i (j+C*ws.length) u) ∧
      Rows u j (fill dst a s ws) ∧ (∀ p, p<j ∨ j+C*ws.length≤p → u p=t p) := by
  induction ws generalizing j s t with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hk ⊢
    exact ⟨t,⟨.nil _,.nil hk⟩,.nil _,fun _ _ => rfl⟩
  | cons w ws ih =>
    cases h with
    | cons hw ht =>
      simp only [List.length_cons,Nat.mul_succ] at hk ⊢
      have hC : 0<C := Nat.zero_lt_of_lt dst.isLt
      let x := bit (a (s+dst.val))
      let v := put t (j+dst.val) (payload x)
      have hv (p : ℕ) (hp : p≠j+dst.val) : v p=t p := by simp [v,put,hp]
      have hr := row_from dst input i k j s t w hw (by omega) a (Wide.first dst) (C-1)
        (by dsimp [Wide.first]; omega)
      have hrow : Run dst input k (active (ready dst) i j t) (script a s C)
          (active (ready dst) i (j+C) v) := by
        simpa [ready,Wide.first,partialTape,show C-1+1=C by omega,v,x] using hr
      have hd := dst.isLt
      have htail := ht.congr (u:=v) fun p hh _ => hv p (by omega)
      obtain ⟨u,hu,huRows,hout⟩ := ih (j+C) (s+C) v htail (by omega)
      rw [show j+C+C*ws.length=j+(C*ws.length+C) by omega] at hu
      refine ⟨u,?_,.cons ?_ huRows,?_⟩
      · rw [show script a s (C*ws.length+C)=script a s C++script a (s+C) (C*ws.length) by
          rw [Nat.add_comm (C*ws.length),script_add]]
        exact join hrow hu
      · intro p
        rw [hout _ (.inl (by have := p.isLt; omega))]
        exact (hw.write dst x) p
      · intro p hp
        rw [hout _ (by omega),hv _ (by omega)]


private theorem rewind_run {C n : ℕ} (dst : Fin C) (input : Fin n → Bool) (i : Fin (n+2))
    (k b r s : ℕ) (t : ℕ → Symbol) (hl : t b=marker) (hk : b+r≤k)
    (hp : ∀ p, b<p → p≤b+r → ∃ x, t p=payload x) (a : ℕ → Fin 2) :
    Run dst input k (active rewind i (b+r) t) (script a s (r+1)) (active done i b t) := by
  induction r generalizing s with
  | zero =>
    have h := local_same dst input i (a s) (d:=.stay) (s:=rewind) (u:=done)
      (t:=t) (j:=b) (by simp [hl,action,rewind,marker]) rfl
    exact push hk (at_rewind i _ _) h ⟨.nil _,.nil hk⟩
  | succ r ih =>
    obtain ⟨x,hx⟩ := hp (b+r+1) (by omega) (by omega)
    have hn : b+(r+1)=b+r+1 := by omega
    have h := local_same dst input i (a s) (d:=.left) (s:=rewind) (u:=rewind) (p:=b+r)
      (t:=t) (j:=b+r+1) (by simp [hx,action,rewind,payload]) (by simp [moveNat])
    rw [hn]
    exact push (show head (active (C:=C) rewind i (b+r+1) t)≤k from by rw [←hn]; exact hk)
      (at_rewind i _ _) h (ih (s+1) (by omega) fun p h₁ h₂ => hp p h₁ (by omega))

private theorem finish {C n : ℕ} {dst : Fin C} {input : Fin n → Bool}
    {p u : Config (C+2) n} {w : List (Fin 2)}
    (h : BeforeExit (program dst) input (exit (C:=C)) p w u)
    (he : atExit (exit (C:=C)) u=true) :
    FirstExit (program dst) input (exit (C:=C)) p w u := by
  induction h with
  | nil => exact .done he
  | cons h _ ih => exact .more h (ih he)

/-- Every choice stream returns after exactly the same number of
virtual steps. The selected bits are at the visits to the destination
column, not in the control state. -/
theorem first_exit_for_stream {C n : ℕ} (dst : Fin C) (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) (a : ℕ → Fin 2) :
    let w := script a 0 (2*(C*ws.length)+2)
    ∃ u, FirstExit (program dst) input (exit (C:=C))
        (active (ready dst) i (b+1) t) w (active done i b u) ∧
      BoundedTrace (program dst) input (b+1+C*ws.length) (active (ready dst) i (b+1) t) w ∧
      Rows u (b+1) (fill dst a 0 ws) ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let r := C*ws.length
  let k := b+1+r
  obtain ⟨u,hu,hrows,hout⟩ := forward dst input i k (b+1) 0 t ws hw le_rfl a
  have hl' := (hout b (.inl (by omega))).trans hl
  have hm' := (hout k (.inr le_rfl)).trans hm
  have hpos : k=b+r+1 := by dsimp [k]; omega
  have hturn := local_same dst input i (a r) (s:=ready dst) (u:=rewind)
    (t:=u) (j:=k) (p:=b+r) (d:=.left)
    (by simp [hm',ready,action,Wide.first,marker]) (by rw [hpos]; simp [moveNat])
  have hr := rewind_run dst input i k b r (0+r+1) u hl' (by dsimp [k]; omega)
    (fun p hp hq => hrows.payload_at p (by omega) (by rw [fill_length]; dsimp [r] at hq; omega)) a
  have ht : Run dst input k (active (ready dst) i k u) (script a r (r+2))
      (active done i b u) := by
    change Run dst input k _ (a r :: script a (r+1) (r+1)) _
    exact push (show k≤k from le_rfl) (at_scan (Wide.first dst) i _ _) hturn (by simpa only [Nat.zero_add] using hr)
  have h := join hu ht
  change ∃ u, _ ∧ _ ∧ Rows u _ _ ∧ _
  rw [show 2*(C*ws.length)+2=r+(r+2) by dsimp [r]; omega,script_add,Nat.zero_add]
  exact ⟨u,finish h.1 (at_done i _ _),h.2,hrows,fun p hp => hout p (by omega)⟩

theorem compiled_for_stream {C n : ℕ} (dst : Fin C) (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) (a : ℕ → Fin 2) :
    let w := expand (script a 0 (2*(C*ws.length)+2))
    ∃ u, w.length=8*(C*ws.length)+8 ∧
      Within (compile (program dst)) input (2*(b+1+C*ws.length)+1)
        (encode (active (ready dst) i (b+1) t)) w ∧
      read (unboundedStep (compile (program dst)) input)
        (encode (active (ready dst) i (b+1) t)) w=encode (active done i b u) ∧
      Rows u (b+1) (fill dst a 0 ws) ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨u,h,hs,hu,ho⟩ := first_exit_for_stream dst input i b t ws hl hw hm a
  exact ⟨u,by rw [Counter.expand_length,script_length]; omega,hs.expand,
    by rw [read_expand,h.before.replay],hu,ho⟩


theorem preserves_column {C : ℕ} (dst col : Fin C) (hn : col≠dst)
    (a : ℕ → Fin 2) (s : ℕ) (ws : List (Row C)) :
    Wide.column col (fill dst a s ws)=Wide.column col ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change writeCol dst _ w col :: Wide.column col (fill dst a (s+C) ws)=_
    rw [ih]
    simp [writeCol,hn,Wide.column]

private theorem fill_get {C : ℕ} (dst : Fin C) (a : ℕ → Fin 2) (s : ℕ) (ws : List (Row C))
    (j : ℕ) (hj : j<ws.length) :
    (Wide.column dst (fill dst a s ws))[j]'(by simp [Wide.column]; exact hj) =
      bit (a (s+C*j+dst.val)) := by
  induction ws generalizing s j with
  | nil => simp at hj
  | cons w ws ih =>
    cases j with
    | zero => simp [fill,Wide.column,writeCol]
    | succ j =>
      have h := ih (s+C) j (by simpa using hj)
      simpa [fill,Wide.column,show s+C+C*j+dst.val=s+C*(j+1)+dst.val by rw [Nat.mul_succ]; omega] using h

def binary (v : ℕ) : ℕ → List Bool
  | 0 => []
  | w+1 => v.testBit 0 :: binary (v/2) w

@[simp] theorem binary_length (v w : ℕ) : (binary v w).length=w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [binary,ih]

theorem binary_get (v w j : ℕ) (h : j<w) :
    (binary v w)[j]'(by simpa using h)=v.testBit j := by
  induction w generalizing v j with
  | zero => omega
  | succ w ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.testBit_succ]
      exact ih (v/2) j (by omega)

theorem binary_value (v w : ℕ) (hv : v<2^w) : Counter.value (binary v w)=v := by
  induction w generalizing v with
  | zero => simp at hv; simp [binary,Counter.value,show v=0 by omega]
  | succ w ih =>
    have hh : v/2<2^w := by rw [pow_succ] at hv; omega
    have hbit : (if v.testBit 0 then 1 else 0) = v%2 := by
      simp only [Nat.testBit_zero,decide_eq_true_eq]
      split <;> omega
    simp only [binary,Counter.value,ih _ hh,hbit]
    omega

def chooseValue {C : ℕ} (dst : Fin C) (v : ℕ) (j : ℕ) : Fin 2 :=
  if v.testBit ((j-dst.val)/C) then 1 else 0

theorem filled_value {C : ℕ} (dst : Fin C) (ws : List (Row C)) (v : ℕ) (hv : v<2^ws.length) :
    Counter.value (Wide.column dst (fill dst (chooseValue dst v) 0 ws))=v := by
  have he : Wide.column dst (fill dst (chooseValue dst v) 0 ws)=binary v ws.length := by
    apply List.ext_getElem
    · simp [Wide.column]
    · intro j hj hk
      have h : j<ws.length := by simpa [Wide.column] using hj
      have hC : 0<C := Nat.zero_lt_of_lt dst.isLt
      rw [fill_get dst (chooseValue dst v) 0 ws j h,binary_get v ws.length j h]
      simp only [chooseValue,Nat.zero_add,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hC]
      cases v.testBit j <;> decide
  rw [he,binary_value v ws.length hv]

/-- The first exit realizes any number fitting the register. The
boundedness assumption on the number is needed only for completeness;
every arbitrary stream is already certified by first_exit_for_stream. -/
theorem realizes_value {C n : ℕ} (dst : Fin C) (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) (v : ℕ) (hv : v<2^ws.length) :
    ∃ u us w, FirstExit (program dst) input (exit (C:=C)) (active (ready dst) i (b+1) t) w
        (active done i b u) ∧
      BoundedTrace (program dst) input (b+1+C*ws.length) (active (ready dst) i (b+1) t) w ∧
      w.length=2*(C*ws.length)+2 ∧ Rows u (b+1) us ∧
      Counter.value (Wide.column dst us)=v ∧
      (∀ col, col≠dst → Wide.column col us=Wide.column col ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨u,h,hs,hu,ho⟩ := first_exit_for_stream dst input i b t ws hl hw hm (chooseValue dst v)
  exact ⟨u,_,_,h,hs,script_length ..,hu,filled_value dst ws v hv,
    fun col hc => preserves_column dst col hc ..,ho⟩


theorem script_get (a : ℕ → Fin 2) (s l j : ℕ) (h : j<l) :
    (script a s l)[j]'(by simpa using h)=a (s+j) := by
  induction l generalizing s j with
  | zero => omega
  | succ l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have he : s+1+j=s+(j+1) := by omega
      simpa only [script,List.getElem_cons_succ,he] using ih (s+1) j (by omega)

private theorem agree {q c n : ℕ} {M : Source q c} {input : Fin n → Bool} {e : Fin q → Bool}
    {p u v : Config q n} {w z : List (Fin c)}
    (h : FirstExit M input e p w u) (hz : FirstExit M input e p z v)
    (ha : ∀ j, ∀ hj : j<w.length, ∀ hk : j<z.length, w[j]'hj=z[j]'hk) : w=z ∧ u=v := by
  induction h generalizing z v with
  | done he =>
    cases hz with
    | done => exact ⟨rfl,rfl⟩
    | more hf _ => rw [he] at hf; contradiction
  | @more p a w u he h ih =>
    cases hz with
    | done hf => rw [he] at hf; contradiction
    | more hf hz =>
      rename_i v b z
      have hh : a=b := ha 0 (by simp) (by simp)
      subst b
      obtain ⟨rfl,rfl⟩ := ih hz (fun j hj hk => ha (j+1) (by simp; omega) (by simp; omega))
      exact ⟨rfl,rfl⟩

/-- No other first exit can be obtained by supplying a finite choice
word. Filling unused choices with zero is only a proof device: it
does not add steps to a branch that reaches the first exit. -/
theorem exact_first_exit {C n : ℕ} (dst : Fin C) (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    {z : List (Fin 2)} {v : Config (C+2) n}
    (h : FirstExit (program dst) input (exit (C:=C)) (active (ready dst) i (b+1) t) z v) :
    let a := fun (j : ℕ) => z[j]?.getD 0
    ∃ u, z.length=2*(C*ws.length)+2 ∧ v=active done i b u ∧
      Rows u (b+1) (fill dst a 0 ws) ∧
      (∀ col, col≠dst → Wide.column col (fill dst a 0 ws)=Wide.column col ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let a := fun (j : ℕ) => z[j]?.getD 0
  obtain ⟨u,hu,_,hr,ho⟩ := first_exit_for_stream dst input i b t ws hl hw hm a
  have hs := agree h hu (by
    intro j hj hk
    rw [script_get _ _ _ _ (by simpa using hk)]
    simp [a,List.getElem?_eq_getElem hj])
  exact ⟨u,by rw [hs.1,script_length],hs.2,hr,
    fun col hcol => preserves_column dst col hcol a 0 ws,ho⟩

private theorem step_nonaccept {C n : ℕ} (dst : Fin C) (input : Fin n → Bool)
    (p : Config (C+2) n) (a : Fin 2) (hp : p≠none) : step (program dst) input p a≠none := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · contradiction
  · simp [step]
  · simp only [step,program]
    cases action dst (codec C s) (t j) a with
    | none => simp
    | some val =>
      rcases val with ⟨u,y,d⟩
      cases hj : moveNat d j <;> simp [move,hj]

theorem never_accepts {C n : ℕ} (dst : Fin C) (input : Fin n → Bool)
    (p : Config (C+2) n) (hp : p≠none) (w : List (Fin 2)) : read (step (program dst) input) p w≠none := by
  induction w generalizing p with
  | nil => exact hp
  | cons a w ih => exact ih _ (step_nonaccept dst input p a hp)

end P11.Complexity.WorkTape.TwoTrack.Guess
