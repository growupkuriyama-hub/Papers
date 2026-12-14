import P13.PhysicalTableRead.TwoTrackWideRow
import P13.PhysicalInputRead.TwoTrackCounter

/-! The row operation is iterated to the right delimiter. A rewind
restores the work head to the left delimiter without touching input
or tape. The proof carries an all-prefix trace bound. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker payload)

inductive Rows {C : ℕ} (t : ℕ → Symbol) : ℕ → List (Row C) → Prop
  | nil (j : ℕ) : Rows t j []
  | cons {j w ws} : RowBits t j w → Rows t (j+C) ws → Rows t j (w::ws)

theorem Rows.congr {C : ℕ} {t u : ℕ → Symbol} {j : ℕ} {ws : List (Row C)}
    (h : Rows t j ws) (he : ∀ p, j≤p → p<j+C*ws.length → u p=t p) : Rows u j ws := by
  induction h with
  | nil => exact .nil _
  | @cons j w ws hw hs ih =>
    simp only [List.length_cons,Nat.mul_succ] at he
    refine .cons (fun p => (he _ (by omega) (by have := p.isLt; omega)).trans (hw p)) (ih ?_)
    intro p h₁ h₂
    exact he p (by omega) (by omega)

theorem Rows.payload_at {C : ℕ} {t : ℕ → Symbol} {j : ℕ} {ws : List (Row C)}
    (h : Rows t j ws) (p : ℕ) (h₁ : j≤p) (h₂ : p<j+C*ws.length) : ∃ x, t p=payload x := by
  induction h with
  | nil => simp at h₂; omega
  | @cons j w ws hw hs ih =>
    simp only [List.length_cons,Nat.mul_succ] at h₂
    by_cases h : p<j+C
    · let col : Fin C := ⟨p-j,by omega⟩
      refine ⟨w col,?_⟩
      have hh := hw col
      rw [show j+col.val=p by dsimp [col]; omega] at hh
      exact hh
    · exact ih (by omega) (by omega)

private theorem forward {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (initialFlag f : Bool) (a : Fin c)
    (input : Fin n → Bool) (i : Fin (n+2)) (k j : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (h : Rows t j ws) (hk : j+C*ws.length≤k) :
    let q := evaluate mode src dst f ws
    ∃ fuel u, fuel≤3*C*ws.length ∧
      Replay (program mode src dst initialFlag) input k a fuel
        (active (ready src f) i j t) (active (ready src q.1) i (j+C*ws.length) u) ∧
      Rows u j q.2 ∧ (∀ p, p<j ∨ j+C*ws.length≤p → u p=t p) := by
  induction ws generalizing j t f with
  | nil =>
    simp only [evaluate,List.length_nil,Nat.mul_zero,Nat.add_zero] at hk ⊢
    exact ⟨0,t,le_rfl,Replay.stop hk,.nil _,fun _ _ => rfl⟩
  | cons w ws ih =>
    cases h with
    | cons hw hs =>
      let cell := Register.cell mode f (w src) (w dst)
      let v := put t (j+dst.val) (payload cell.2)
      have hv (p : ℕ) (hp : p≠j+dst.val) : v p=t p := by simp [v,put,hp]
      have hd := dst.isLt
      simp only [List.length_cons,Nat.mul_succ] at hk ⊢
      obtain ⟨f₁,hf₁,hr₁⟩ := row_replay mode src dst initialFlag f a input i k j t w hw (by omega)
      have htail := hs.congr (u:=v) (fun p hp _ => hv p (by omega))
      obtain ⟨f₂,u,hf₂,hr₂,hu,hout⟩ := ih cell.1 (j+C) v htail (by omega)
      rw [show j+C+C*ws.length=j+(C*ws.length+C) by omega] at hr₂
      change ∃ fuel u, _ ∧ Replay _ _ _ _ fuel _ (active (ready src (evaluate mode src dst cell.1 ws).1)
        i (j+(C*ws.length+C)) u) ∧
          Rows u j (writeCol dst cell.2 w::(evaluate mode src dst cell.1 ws).2) ∧ _
      refine ⟨f₁+f₂,u,by omega,hr₁.join hr₂,.cons ?_ hu,?_⟩
      · intro p
        rw [hout _ (.inl (by have := p.isLt; omega))]
        exact (hw.write dst cell.2) p
      · intro p hp
        rw [hout _ (by omega),hv _ (by omega)]

private theorem turn {C c n : ℕ} (mode : Register.Mode) (src dst : Fin C) (f g : Bool)
    (a : Fin c) (input : Fin n → Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol)
    (h : t (j+1)=marker) :
    step (program mode src dst f) input (active (ready src g) i (j+1) t) a =
      active (rewind g) i j t := by
  apply local_same mode src dst f input i a (d:=.left)
  · simp [h,action,ready,gather,first,marker]
  · simp [moveNat]

private theorem rewind_bit {C c n : ℕ} (mode : Register.Mode) (src dst : Fin C) (f g : Bool)
    (a : Fin c) (input : Fin n → Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol)
    {x : Bool} (h : t (j+1)=payload x) :
    step (program mode src dst f) input (active (rewind g) i (j+1) t) a = active (rewind g) i j t := by
  apply local_same mode src dst f input i a (d:=.left)
  · simp [h,action,rewind,payload]
  · simp [moveNat]

private theorem rewind_marker {C c n : ℕ} (mode : Register.Mode) (src dst : Fin C) (f g : Bool)
    (a : Fin c) (input : Fin n → Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol)
    (h : t j=marker) :
    step (program mode src dst f) input (active (rewind g) i j t) a = active (done g) i j t := by
  apply local_same mode src dst f input i a (d:=.stay) ?_ rfl
  simp [h,action,rewind,marker]

private theorem rewind_to {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (f g : Bool) (a : Fin c) (input : Fin n → Bool)
    (i : Fin (n+2)) (k b r : ℕ) (t : ℕ → Symbol) (hl : t b=marker) (hk : b+r≤k)
    (hp : ∀ p, b<p → p≤b+r → ∃ x, t p=payload x) :
    Replay (program mode src dst f) input k a (r+1)
      (active (rewind g) i (b+r) t) (active (done g) i b t) := by
  induction r with
  | zero => exact Replay.push hk (rewind_marker mode src dst f g a input i b t hl) (Replay.stop hk)
  | succ r ih =>
    obtain ⟨x,hx⟩ := hp (b+(r+1)) (by omega) le_rfl
    exact Replay.push hk (rewind_bit mode src dst f g a input i (b+r) t
      (by simpa only [Nat.add_assoc] using hx)) (ih (by omega) (fun p h₁ h₂ => hp p h₁ (by omega)))

theorem bank_replay {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (f : Bool) (a : Fin c) (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    let q := evaluate mode src dst f ws
    ∃ fuel u, fuel≤4*(C*ws.length)+2 ∧
      Replay (program mode src dst f) input (b+1+C*ws.length) a fuel
        (active (ready src f) i (b+1) t) (active (done q.1) i b u) ∧
      Rows u (b+1) q.2 ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let q := evaluate mode src dst f ws
  let k := b+1+C*ws.length
  obtain ⟨f₁,u,hf₁,hr,hu,hout⟩ := forward mode src dst f f a input i k (b+1) t ws hw le_rfl
  have hl' := (hout b (.inl (by omega))).trans hl
  have hm' := (hout k (.inr le_rfl)).trans hm
  have hb := rewind_to mode src dst f q.1 a input i k b (C*ws.length) u hl' (by dsimp [k]; omega)
    (fun p hp hq => hu.payload_at p (by omega) (by rw [eval_length]; omega))
  have he : k=(b+C*ws.length)+1 := by dsimp [k]; omega
  have hturn := turn mode src dst f q.1 a input i (b+C*ws.length) u (he ▸ hm')
  rw [←he] at hturn
  refine ⟨f₁+((C*ws.length+1)+1),u,?_,hr.join (Replay.push (show k≤k from le_rfl) hturn hb),
    hu,fun p hp => hout p (by omega)⟩
  rw [Nat.mul_assoc] at hf₁
  omega

/-- Full arithmetic over arbitrary columns, executed as literal
physical binary work-tape steps. No other column or cell outside
the bank is written, and no prefix exceeds the right delimiter's
two-bit encoding. -/
theorem compiled_bank_op {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (f : Bool) (a : Fin c) (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    let q := evaluate mode src dst f ws
    ∃ (choices : List (Fin c)) (u : ℕ → Symbol), choices.length≤16*(C*ws.length)+8 ∧
      Within (compile (program mode src dst f)) input (2*(b+1+C*ws.length)+1)
        (encode (active (ready src f) i (b+1) t)) choices ∧
      read (unboundedStep (compile (program mode src dst f)) input)
        (encode (active (ready src f) i (b+1) t)) choices =
          encode (active (done q.1) i b u) ∧
      Rows u (b+1) q.2 ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨fuel,u,hf,hr,hu,ho⟩ := bank_replay mode src dst f a input i b t ws hl hw hm
  refine ⟨expand (List.replicate fuel a),u,?_,hr.space.expand,?_,hu,ho⟩
  · rw [Counter.expand_length,List.length_replicate]; omega
  · rw [read_expand,hr.exec]

end P11.Complexity.WorkTape.TwoTrack.Wide
