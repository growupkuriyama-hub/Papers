import P13.PhysicalInputRead.TwoTrackAcceptance

/-! Space accounting at every physical prefix, including unaligned phases.
With k+1 virtual cells the binary program needs at most 2*(k+1) cells. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def head {q n : ℕ} : Config q n → ℕ
  | some (some (_,_,j,_)) => j
  | _ => 0

theorem head_encode {q n : ℕ} (p : Config q n) : workHead (encode p)=2*head p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> rfl

theorem head_after_two {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (p : Config q n) (a b : Fin c) :
    workHead (read (unboundedStep (compile m) input) (encode p) [a,b]) ≤ 2*head p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  change workHead (read (unboundedStep (compile m) input) (active (aligned s) i (2*j) (pack t))
      [a,b]) ≤ 2*j
  rw [read_cons,micro_step]
  simp only [codeAction,aligned,move,moveNat,write_same_value]
  change workHead (read (unboundedStep (compile m) input)
    (active (reading s ((pack t) (2*j))) i (2*j+1) (pack t)) [b]) ≤ 2*j
  rw [read_cons,micro_step]
  simp only [codeAction,reading,pack_first,pack_second,read_nil]
  rw [show ((t j).1,(t j).2)=t j from Prod.eta _]
  cases m.action s (readInput input i) (t j) b with
  | accept => exact Nat.zero_le _
  | reject => exact Nat.zero_le _
  | next s' data di dj =>
    have hl : moveNat .left (2*j+1)=some (2*j) := by
      have hn : 2*j+1≠0 := by omega
      simp [moveNat,hn]
    cases hi : move di i <;> simp [hi,hl,workHead]

inductive BoundedTrace {q c n : ℕ} (m : Source q c) (input : Fin n → Bool) (k : ℕ) :
    Config q n → List (Fin c) → Prop
  | nil {p} : head p≤k → BoundedTrace m input k p []
  | cons {p a w} : head p≤k → BoundedTrace m input k (step m input p a) w →
      BoundedTrace m input k p (a::w)

theorem BoundedTrace.expand {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    {p : Config q n} {w : List (Fin c)} (trace : BoundedTrace m input k p w) :
    Within (compile m) input (2*k+1) (encode p) (TwoTrack.expand w) := by
  induction trace with
  | @nil p hp =>
    apply Within.nil
    rw [inside_iff_head,head_encode]
    omega
  | @cons p a w hp _ ih =>
    let u := unboundedStep (compile m) input
    have h0 : workHead (encode p)≤2*k := by rw [head_encode]; omega
    have h1 : workHead (u (encode p) a)≤2*k+1 :=
      (workHead_step_le (compile m) input (encode p) a).trans (by omega)
    have h2 : workHead (u (u (encode p) a) a)≤2*k :=
      (head_after_two m input p a a).trans (by omega)
    have h3 : workHead (u (u (u (encode p) a) a) a)≤2*k+1 :=
      (workHead_step_le (compile m) input _ a).trans (by omega)
    have h4 : u (u (u (u (encode p) a) a) a) a = encode (step m input p a) :=
      four_steps m input p a a a a
    have hs : Within (compile m) input (2*k+1) (u (u (u (u (encode p) a) a) a) a)
        (TwoTrack.expand w) := by rw [h4]; exact ih
    change Within (compile m) input (2*k+1) (encode p) (a::a::a::a::TwoTrack.expand w)
    refine .cons ((inside_iff_head ..).mpr (h0.trans (Nat.le_succ _))) ?_
    change Within (compile m) input (2*k+1) (u (encode p) a) _
    refine .cons ((inside_iff_head ..).mpr h1) ?_
    change Within (compile m) input (2*k+1) (u (u (encode p) a) a) _
    exact .cons ((inside_iff_head ..).mpr (h2.trans (Nat.le_succ _)))
      (.cons ((inside_iff_head ..).mpr h3) hs)

private theorem within_after_accept {q c n k : ℕ} {M : Program q c} {input : Fin n → Bool}
    (w : List (Fin c)) : Within M input k none w := by
  induction w with
  | nil => exact .nil trivial
  | cons a w ih => exact .cons trivial ih

private theorem within_append {q c n k : ℕ} {M : Program q c} {input : Fin n → Bool}
    {p : UnboundedState q n} {u v : List (Fin c)} (h : Within M input k p u)
    (j : Within M input k (read (unboundedStep M input) p u) v) :
    Within M input k p (u++v) := by
  induction h with
  | nil => exact j
  | cons hp _ ih => exact .cons hp (ih j)

private theorem bounded_packets {q c n k : ℕ} (m : Source q c) (input : Fin n → Bool)
    (p : Config q n) (b : ℕ) (w : List (Fin c)) (hl : w.length=4*b)
    (hw : Within (compile m) input (2*k+1) (encode p) w) :
    ∃ v, BoundedTrace m input k p v ∧
      read (unboundedStep (compile m) input) (encode p) w =
        encode (read (step m input) p v) := by
  induction b generalizing w p with
  | zero =>
    have he : w=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst w
    cases hw with
    | nil hp =>
      rw [inside_iff_head,head_encode] at hp
      exact ⟨[],.nil (by omega),rfl⟩
  | succ b ih =>
    match w with
    | a₀::a::a₂::a₃::w =>
      have hb : w.length=4*b := by simp at hl; omega
      cases hw with
      | cons hp j =>
        rw [inside_iff_head,head_encode] at hp
        cases j with
        | cons _ j =>
          cases j with
          | cons _ j =>
            cases j with
            | cons _ j =>
              have he : read (unboundedStep (compile m) input) (encode p) [a₀,a,a₂,a₃] =
                  encode (step m input p a) := four_steps m input p a₀ a a₂ a₃
              change Within (compile m) input (2*k+1)
                (read (unboundedStep (compile m) input) (encode p) [a₀,a,a₂,a₃]) w at j
              rw [he] at j
              obtain ⟨v,hv,h⟩ := ih _ _ hb j
              refine ⟨a::v,.cons (by omega) hv,?_⟩
              change read (unboundedStep (compile m) input) (encode p) ([a₀,a,a₂,a₃]++w) = _
              rw [read_append,he,h]
              rfl
    | [] => simp at hl
    | [_] => simp at hl; omega
    | [_,_] => simp at hl; omega
    | [_,_,_] => simp at hl; omega

/-- Packet extraction is valid from any aligned configuration, not
only from the blank initial tape. Success on a partial final packet
is padded in the absorbing accept state. -/
theorem bounded_compile_from_iff {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (k : ℕ) (p : Config q n) :
    (∃ w, Within (compile m) input (2*k+1) (encode p) w ∧
      read (unboundedStep (compile m) input) (encode p) w=none) ↔
    (∃ w, BoundedTrace m input k p w ∧ read (step m input) p w=none) := by
  constructor
  · rintro ⟨w,hs,hr⟩
    cases w with
    | nil =>
      have hp := (encode_accept p).mp hr
      subst p
      exact ⟨[],.nil (Nat.zero_le _),rfl⟩
    | cons a w =>
      let z := a::w
      let pad := List.replicate (4-z.length%4) a
      have hl : (z++pad).length=4*(z.length/4+1) := by
        simp only [pad,List.length_append,List.length_replicate]; omega
      have hb := within_append hs (show Within (compile m) input (2*k+1)
          (read (unboundedStep (compile m) input) (encode p) z) pad from
        (show read (unboundedStep (compile m) input) (encode p) z=none from hr).symm ▸
          within_after_accept pad)
      obtain ⟨v,hv,he⟩ := bounded_packets m input _ _ _ hl hb
      refine ⟨v,hv,(encode_accept _).mp ?_⟩
      rw [←he,read_append]
      rw [show read (unboundedStep (compile m) input) (encode p) z=none from hr]
      exact accept_absorbs m input _
  · rintro ⟨w,hs,hr⟩
    exact ⟨expand w,hs.expand,by rw [read_expand,hr]; rfl⟩

theorem bounded_compile_accepts_iff {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (k : ℕ) :
    Accepts (compile m) input (2*k+1) ↔
      ∃ w, BoundedTrace m input k (initial m) w ∧ read (step m input) (initial m) w=none := by
  rw [accepts_iff_unbounded_within,←encode_initial]
  exact bounded_compile_from_iff m input k (initial m)

end P11.Complexity.WorkTape.TwoTrack
