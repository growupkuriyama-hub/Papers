import P11.TwoTrackUnaryParameter
import P11.TwoTrackSequence

/-! Parse a compile-time list of unary fields into designated bank
columns. The values and field lengths are available only on input,
not in the fixed finite program. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

inductive FieldSequence {C n : ℕ} (input : Fin n → Bool) :
    Fin (n+2) → List (Fin C × ℕ) → Fin (n+2) → Prop
  | nil (i) : FieldSequence input i [] i
  | cons {i j k f fs} : UnaryField input i j f.2 → FieldSequence input j fs k →
      FieldSequence input i (f::fs) k

def headerSize {C : ℕ} : List (Fin C) → ℕ
  | [] => 1
  | _::cols => 3*size C+headerSize cols

def headerProgram {C : ℕ} (zero : Fin C) : (cols : List (Fin C)) → Source (headerSize cols) 1
  | [] => ⟨(0 : Fin 1),fun p _ x _ => .next p x .stay .stay⟩
  | d::cols =>
    link (drive (unaryParameter zero d)) (headerProgram zero cols)
      (nodeExit unaryDone) (fun _ => (headerProgram zero cols).initial)

def headerExit {C : ℕ} : (cols : List (Fin C)) → Fin (headerSize cols) → Bool
  | [] => fun _ => true
  | _::cols => finalExit (headerExit cols)

def headerDone {C : ℕ} : (cols : List (Fin C)) → Fin (headerSize cols)
  | [] => (0 : Fin 1)
  | _::cols => rightPC (headerDone cols)

def headerStart {C n : ℕ} (zero : Fin C) (cols : List (Fin C)) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ → Symbol) : Config (headerSize cols) n :=
  some (some ((headerProgram zero cols).initial,i,j,t))

def headerResult {C n : ℕ} (cols : List (Fin C)) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ → Symbol) : Config (headerSize cols) n := some (some (headerDone cols,i,j,t))

def headerSum {C : ℕ} (p : Fin C) : List (Fin C×ℕ) → ℕ
  | [] => 0
  | f::fs => (if p=f.1 then f.2 else 0)+headerSum p fs

def headerSteps {C : ℕ} (width : ℕ) : List (Fin C×ℕ) → ℕ
  | [] => 0
  | f::fs => (2*f.2+1)*(4*(C*width)+3)+1+headerSteps width fs

theorem header_first_exit {C n : ℕ} (zero : Fin C) (input : Fin n → Bool)
    {i stop : Fin (n+2)} {fields : List (Fin C×ℕ)} (h : FieldSequence input i fields stop)
    (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0)
    (hfields : ∀ f ∈ fields, zero≠f.1)
    (hcap : ∀ p, value (column p ws)+headerSum p fields<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker) :
    let cols := fields.map Prod.fst
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)), as.length≤headerSteps ws.length fields ∧
      BoundedTrace (headerProgram zero cols) input (b+1+C*ws.length) (headerStart zero cols i (b+1) tape) as ∧
      FirstExit (headerProgram zero cols) input (headerExit cols) (headerStart zero cols i (b+1) tape) as
        (headerResult cols stop (b+1) u) ∧
      Rows u (b+1) w' ∧ w'.length=ws.length ∧
      (∀ p, value (column p w')=value (column p ws)+headerSum p fields) ∧
      (∀ x, x≤b ∨ b+C*ws.length<x → u x=tape x) := by
  induction h generalizing tape ws with
  | nil i =>
    refine ⟨[],tape,ws,le_rfl,.nil ?_,.done rfl,hw,rfl,?_,fun _ _ => rfl⟩
    · change b+1≤b+1+C*ws.length
      omega
    · intro p; simp [headerSum]
  | @cons i j k f fs hfirst htail ih =>
    let dst := f.1
    let cols := fs.map Prod.fst
    have hzd : zero≠dst := hfields f (.head _)
    have hfit : value (column dst ws)+f.2<2^ws.length := by
      have hp := hcap dst
      simp only [headerSum,if_pos (show dst=f.1 from rfl)] at hp
      omega
    obtain ⟨as,t,w,ha,hs,he,htw,hlen,hval,hpres,hout⟩ :=
      unary_parameter_first_exit zero dst hzd input i j b tape ws f.2 hfirst hz hfit hl hw hm
    have hu (p : Fin C) : value (column p w)=value (column p ws)+(if p=dst then f.2 else 0) := by
      by_cases hp : p=dst
      · subst p; simpa only [if_pos rfl] using hval
      · simp [if_neg hp,hpres p hp]
    have hz' : value (column zero w)=0 := by rw [hpres zero hzd,hz]
    have hfit' (p : Fin C) : value (column p w)+headerSum p fs<2^w.length := by
      rw [hu p,hlen,Nat.add_assoc]
      exact hcap p
    have hl' := (hout b (.inl le_rfl)).trans hl
    have hm' : t (b+1+C*w.length)=marker := by rw [hlen,hout _ (.inr (by omega)),hm]
    obtain ⟨bs,u,w',hb,hbs,hr,hu',hlen',hres,hframe⟩ :=
      ih t w hz' (fun p hp => hfields p (.tail _ hp)) hfit' hl' htw hm'
    rw [hlen] at hb hbs hlen'
    let R := headerProgram zero cols
    let resume := fun (_ : Fin (3*size C)) => R.initial
    have hresume : resumeConfig resume (driveStart (unaryParameter zero dst) 2 j (b+1) t)=
        headerStart zero cols j (b+1) t := rfl
    obtain ⟨hseq,hseqspace⟩ := he.sequential (drive (unaryParameter zero dst)) R
      (nodeExit unaryDone) (headerExit cols) resume input (0 : Fin 1) (hresume.symm ▸ hr)
      hs (hresume.symm ▸ hbs)
    refine ⟨as++0::bs,u,w',?_,hseqspace,hseq,hu',hlen',?_,?_⟩
    · simp only [headerSteps,List.length_append,List.length_cons]; omega
    · intro p
      rw [hres p,hu p,Nat.add_assoc]
      rfl
    · intro x hx
      exact (hframe x (by simpa only [hlen] using hx)).trans (hout x hx)

/-- A fixed list of fields is decoded by actual input reads on one
binary machine. All intermediate head visits share one bound. -/
theorem compiled_header {C n : ℕ} (zero : Fin C) (input : Fin n → Bool)
    {i stop : Fin (n+2)} {fields : List (Fin C×ℕ)} (h : FieldSequence input i fields stop)
    (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0)
    (hfields : ∀ f ∈ fields, zero≠f.1)
    (hcap : ∀ p, value (column p ws)+headerSum p fields<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker) :
    let cols := fields.map Prod.fst
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)), as.length≤4*headerSteps ws.length fields ∧
      Within (compile (headerProgram zero cols)) input (2*(b+1+C*ws.length)+1)
        (encode (headerStart zero cols i (b+1) tape)) as ∧
      read (unboundedStep (compile (headerProgram zero cols)) input)
        (encode (headerStart zero cols i (b+1) tape)) as=
          encode (headerResult cols stop (b+1) u) ∧
      Rows u (b+1) w' ∧ w'.length=ws.length ∧
      (∀ p, value (column p w')=value (column p ws)+headerSum p fields) ∧
      (∀ x, x≤b ∨ b+C*ws.length<x → u x=tape x) := by
  obtain ⟨as,u,w',ht,hs,he,hu,hlen,hv,ho⟩ := header_first_exit zero input h b tape ws hz hfields hcap hl hw hm
  refine ⟨expand as,u,w',?_,hs.expand,?_,hu,hlen,hv,ho⟩
  · rw [Counter.expand_length]; exact Nat.mul_le_mul_left _ ht
  · rw [read_expand,he.before.replay]

end P11.Complexity.WorkTape.TwoTrack.Wide
