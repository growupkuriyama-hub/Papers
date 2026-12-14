import P13.PhysicalInitHandoff

/-! A dimension encoding for the standard input tape. The raw
transition-table bits are the prefix, untouched. Read three
unary fields from the physical right end and stop at their
third zero, without interpreting any payload bits as metadata. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape

structure TableFooter where
  states : ℕ
  alphabet : ℕ
  bits : ℕ
  payload : List Bool
  deriving DecidableEq, Repr

def unaryFromRight (k : ℕ) (rest : List Bool) : List Bool :=
  List.replicate k true ++ false::rest

def peelUnary : List Bool→Option (ℕ×List Bool)
  | [] => none
  | false::r => some (0,r)
  | true::r => (peelUnary r).map (fun (k,r') => (k+1,r'))

@[simp] theorem peel_unary_exact (k : ℕ) (r : List Bool) :
    peelUnary (unaryFromRight k r)=some (k,r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unaryFromRight,List.replicate_succ,List.cons_append] at ih ⊢
    simp [peelUnary,ih]

theorem peel_unary_decompose {w r : List Bool} {k : ℕ} (h : peelUnary w=some (k,r)) :
    w=unaryFromRight k r := by
  induction w generalizing k r with
  | nil => cases h
  | cons a w ih =>
    cases a
    · simp only [peelUnary,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · cases he : peelUnary w with
      | none => simp [peelUnary,he] at h
      | some p =>
        obtain ⟨j,z⟩ := p
        simp only [peelUnary,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih he]
        rfl

def encodeTableFooter (d : TableFooter) : List Bool :=
  (unaryFromRight d.bits (unaryFromRight d.alphabet (unaryFromRight d.states d.payload.reverse))).reverse

def parseTableFooter (x : List Bool) : Option TableFooter := do
  let (w,r) ← peelUnary x.reverse
  let (m,s) ← peelUnary r
  let (n,t) ← peelUnary s
  return ⟨n,m,w,t.reverse⟩

theorem parse_table_footer (d : TableFooter) : parseTableFooter (encodeTableFooter d)=some d := by
  cases d
  simp [parseTableFooter,encodeTableFooter]

theorem encode_table_footer_prefix (d : TableFooter) :
    encodeTableFooter d=d.payload++(false::List.replicate d.states true)++
      (false::List.replicate d.alphabet true)++(false::List.replicate d.bits true) := by
  simp [encodeTableFooter,unaryFromRight,List.reverse_append,List.reverse_cons,List.append_assoc]

theorem parse_table_footer_canonical {x : List Bool} {d : TableFooter}
    (h : parseTableFooter x=some d) : encodeTableFooter d=x := by
  unfold parseTableFooter at h
  cases h1 : peelUnary x.reverse with
  | none => simp [h1] at h
  | some a =>
    obtain ⟨w,r⟩ := a
    cases h2 : peelUnary r with
    | none => simp [h1,h2] at h
    | some b =>
      obtain ⟨m,s⟩ := b
      cases h3 : peelUnary s with
      | none => simp [h1,h2,h3] at h
      | some c =>
        obtain ⟨n,t⟩ := c
        simp [h1,h2,h3] at h
        subst d
        change (unaryFromRight w (unaryFromRight m (unaryFromRight n t.reverse.reverse))).reverse=x
        rw [List.reverse_reverse,←peel_unary_decompose h3,←peel_unary_decompose h2,
          ←peel_unary_decompose h1,List.reverse_reverse]

def ValidFooter (d : TableFooter) : Prop :=
  0<d.states ∧ 0<d.alphabet ∧ 0<d.bits ∧
    d.payload.length=d.states*(d.alphabet*d.bits) ∧
    TwoTrack.Length.width (d.states-1)≤d.bits ∧
    d.bits≤TwoTrack.Length.width d.payload.length+1

instance (d : TableFooter) : Decidable (ValidFooter d) := by
  unfold ValidFooter
  infer_instance

def decodeTableFooter (x : List Bool) : Option TableFooter :=
  match parseTableFooter x with
  | none => none
  | some d => if ValidFooter d then some d else none

theorem decode_table_footer_iff (x : List Bool) (d : TableFooter) :
    decodeTableFooter x=some d ↔ encodeTableFooter d=x ∧ ValidFooter d := by
  constructor
  · intro h
    unfold decodeTableFooter at h
    cases hp : parseTableFooter x with
    | none => simp [hp] at h
    | some y =>
      simp only [hp] at h
      split at h
      · rename_i hv
        have := Option.some.inj h
        subst y
        exact ⟨parse_table_footer_canonical hp,hv⟩
      · contradiction
  · rintro ⟨rfl,h⟩
    simp [decodeTableFooter,parse_table_footer,h]

theorem valid_footer_fits {d : TableFooter} (h : ValidFooter d) :
    d.states≤2^d.bits := by
  have ht := (TwoTrack.Length.fits_width (d.states-1)).trans_le
    (Nat.pow_le_pow_right (by decide) h.2.2.2.2.1)
  have h0 := h.1
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
