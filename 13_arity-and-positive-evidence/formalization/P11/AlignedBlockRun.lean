import P11.CFGTransducerProduct

/-! Operational semantics of the aligned block transducer. The only
choice is the transition from an empty buffer to suffix deletion.
No empty-input moves are needed, including for width one or an empty
fixed prefix or suffix. -/

namespace P11.FixedTyping.AlignedBlocks

open LetterTransducer

abbrev Block (A : Type*) (D : ℕ) := {w : List A // w.length = D}

def expand {A : Type*} {D : ℕ} (bs : List (Block A D)) : List A :=
  bs.flatMap Subtype.val

@[simp] theorem expand_nil {A : Type*} {D : ℕ} : expand ([] : List (Block A D)) = [] := rfl

@[simp] theorem expand_cons {A : Type*} {D : ℕ} (b : Block A D) (bs : List (Block A D)) :
    expand (b::bs) = b.val ++ expand bs := rfl

@[simp] theorem expand_append {A : Type*} {D : ℕ} (bs cs : List (Block A D)) :
    expand (bs ++ cs) = expand bs ++ expand cs := by
  simp [expand]

theorem expand_length {A : Type*} {D : ℕ} (bs : List (Block A D)) :
    (expand bs).length = bs.length * D := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [ih,b.property,Nat.add_mul,Nat.add_comm]

private theorem take_append_at {A : Type*} (xs ys : List A) {i : ℕ}
    (hi : xs.length = i) : (xs++ys).take i = xs := by rw [← hi,List.take_left]

theorem expand_injective {A : Type*} {D : ℕ} (hD : 0 < D) :
    Function.Injective (expand (A:=A) (D:=D)) := by
  intro bs cs h
  induction bs generalizing cs with
  | nil =>
    have hc := congrArg List.length h
    simp only [expand_length,List.length_nil,Nat.zero_mul] at hc
    have hc' : cs.length = 0 :=
      (Nat.mul_eq_zero.mp hc.symm).resolve_right hD.ne'
    exact (List.length_eq_zero_iff.mp hc').symm
  | cons b bs ih =>
    cases cs with
    | nil =>
      have hc := congrArg List.length h
      simp only [expand_length,List.length_nil,Nat.zero_mul,Nat.mul_eq_zero,
        List.length_cons,Nat.succ_ne_zero,hD.ne',or_self] at hc
    | cons c cs =>
      change b.val ++ expand bs = c.val ++ expand cs at h
      have hh := congrArg (List.take D) h
      rw [take_append_at _ _ b.property,take_append_at _ _ c.property] at hh
      have he : b=c := Subtype.ext hh
      subst c
      exact congrArg (List.cons b) (ih (List.append_cancel_left h))

inductive Phase (A : Type*) where
  | prefix : List A → Phase A
  | body : List A → Phase A
  | suffix : List A → Phase A
  deriving DecidableEq

inductive Step {A : Type*} (D : ℕ) (tail : List A) :
    Phase A → A → Option (Block A D) → Phase A → Prop
  | prefixMore (a b : A) (rem : List A) :
      Step D tail (.prefix (a::b::rem)) a none (.prefix (b::rem))
  | prefixLast (a : A) : Step D tail (.prefix [a]) a none (.body [])
  | load (b : List A) (a : A) (h : (b++[a]).length<D) :
      Step D tail (.body b) a none (.body (b++[a]))
  | complete (b : List A) (a : A) (h : (b++[a]).length=D) :
      Step D tail (.body b) a (some ⟨b++[a],h⟩) (.body [])
  | switch (a : A) (rem : List A) : tail=a::rem →
      Step D tail (.body []) a none (.suffix rem)
  | erase (a : A) (rem : List A) :
      Step D tail (.suffix (a::rem)) a none (.suffix rem)

def start {A : Type*} (pre : List A) : Phase A :=
  match pre with
  | [] => .body []
  | a::as => .prefix (a::as)

def stop {A : Type*} (tail : List A) : Phase A :=
  match tail with
  | [] => .body []
  | _::_ => .suffix []

def loose {A : Type*} (D : ℕ) (pre tail : List A) :
    LetterTransducer (Phase A) A (Block A D) where
  step := Step D tail
  initial := {start pre}
  final := {stop tail}

variable {A : Type*} {D : ℕ} {pre tail : List A}

abbrev Runs (pre tail : List A) (D : ℕ) :=
  (loose D pre tail).Run

theorem suffix_run {r s : List A} {q : Phase A} {bs : List (Block A D)}
    (h : Runs pre tail D (.suffix r) s bs q) :
    bs=[] ∧ ∃ rem, q = .suffix rem ∧ r = s++rem := by
  generalize he : Phase.suffix r = entry at h
  induction h generalizing r with
  | nil => exact ⟨rfl,r,he.symm,rfl⟩
  | cons step _ ih =>
    change Step D tail _ _ _ _ at step
    rw [← he] at step
    cases step with
    | erase a rem =>
      obtain ⟨rfl,x,rfl,hx⟩ := ih (r:=rem) rfl
      exact ⟨rfl,x,rfl,congrArg (List.cons _) hx⟩

theorem make_suffix_run (w r : List A) :
    Runs pre tail D (.suffix (w++r)) w [] (.suffix r) := by
  induction w with
  | nil => exact .nil _
  | cons a w ih => exact .cons (Step.erase a _) ih

/-- Body-to-body runs preserve the exact decomposition of the input
including both buffers, regardless of the parse-tree cuts. -/
theorem body_run_eq {b c w : List A} {bs : List (Block A D)}
    (h : Runs pre tail D (.body b) w bs (.body c)) :
    b++w = expand bs++c := by
  generalize he : Phase.body b = entry at h
  generalize hf : Phase.body c = exit at h
  induction h generalizing b with
  | nil =>
    rw [← he] at hf
    injection hf with hh
    simp [hh]
  | cons step run ih =>
    change Step D tail _ _ _ _ at step
    rw [← he] at step
    cases step with
    | load b a hb => simpa [emit,List.append_assoc] using ih rfl hf
    | complete b a hb =>
      have h' := ih (b:=[]) rfl hf
      simp only [List.nil_append] at h'
      simp [emit,← h',List.append_assoc]
    | switch a rem _ =>
      obtain ⟨_,x,hx,_⟩ := suffix_run run
      rw [← hf] at hx
      cases hx

/-- Conversely, any exact decomposition into full blocks and the final
short buffer gives a run. The first completed block is forced even
when the input starts in the middle of a block. -/
theorem make_body_run (hD : 0<D) (w b c : List A) (bs : List (Block A D))
    (hb : b.length < D) (hc : c.length < D)
    (h : b++w = expand bs++c) :
    Runs pre tail D (.body b) w bs (.body c) := by
  induction w generalizing b bs with
  | nil =>
    simp only [List.append_nil] at h
    cases bs with
    | nil => simp at h; subst b; exact .nil _
    | cons f fs =>
      have hl := congrArg List.length h
      simp only [expand_cons,List.length_append,f.property] at hl
      omega
  | cons a w ih =>
    let next := b++[a]
    have he : next++w = expand bs++c := by simpa [next,List.append_assoc] using h
    by_cases hn : next.length<D
    · exact .cons (Step.load b a hn) (ih next bs hn he)
    · have hlen : next.length=D := by
        simp only [next,List.length_append,List.length_singleton] at hn ⊢
        omega
      cases bs with
      | nil =>
        have hl := congrArg List.length he
        simp only [List.length_append,expand_nil,List.nil_append,hlen] at hl
        omega
      | cons f fs =>
        have he' : next++w = f.val ++ (expand fs++c) := by
          simpa only [expand_cons,List.append_assoc] using he
        have hsame := congrArg (List.take D) he'
        rw [take_append_at _ _ hlen,take_append_at _ _ f.property] at hsame
        have hw : w = expand fs ++ c :=
          List.append_cancel_left (hsame ▸ he')
        have hs : (⟨b++[a],hlen⟩ : Block A D) = f := Subtype.ext hsame
        have hh := Run.cons (F:=loose D pre tail) (Step.complete (tail:=tail) b a hlen)
          (ih [] fs (by simpa using hD) (by simpa using hw))
        change Runs pre tail D (.body b) (a::w) (⟨b++[a],hlen⟩ :: fs) (.body c) at hh
        rwa [hs] at hh

theorem body_run_iff (hD : 0<D) {w b c : List A} {bs : List (Block A D)}
    (hb : b.length<D) (hc : c.length<D) :
    Runs pre tail D (.body b) w bs (.body c) ↔ b++w = expand bs++c :=
  ⟨body_run_eq,make_body_run hD w b c bs hb hc⟩

end P11.FixedTyping.AlignedBlocks
