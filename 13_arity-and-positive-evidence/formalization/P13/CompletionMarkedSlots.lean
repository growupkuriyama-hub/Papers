import P13.CompletionRunPieces
import P13.MCFGRecordCore

/-! The observer tests still refer to their original slots after
refinement. Slot boundaries are retained, and marked-prefix and
marked-suffix pieces never leave their parent slot. -/
namespace P13.Completion

open P11.FixedTyping
open P13.MCFG.Record

variable {A S T : Type*} [Semigroup S] [Semigroup T]

inductive MarkedSegment (A T : Type*) where
  | literal (a : A)
  | slot (test : Set T) (parts : List (MarkedPiece A))

def MarkedSegment.atom : MarkedSegment A T → Atom A T
  | .literal a => .letter a
  | .slot B _ => .slot B

def MarkedSegment.word : MarkedSegment A T → Word A
  | .literal a => FreeMonoid.of a
  | .slot _ ps => runWords ps

def MarkedSegment.marks : MarkedSegment A T → ℕ
  | .literal _ => 1
  | .slot _ ps => markedCount ps

def MarkedSegment.OK (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) :
    MarkedSegment A T → Prop
  | .literal _ => True
  | .slot B ps => passes t B (runWords ps) ∧ ∀ p∈ps, p.OK s t D

def markedWord (xs : List (MarkedSegment A T)) : Word A := (xs.map MarkedSegment.word).prod

def totalMarks (xs : List (MarkedSegment A T)) : ℕ := (xs.map MarkedSegment.marks).sum

theorem marked_realizes (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ)
    (xs : List (MarkedSegment A T)) (h : ∀ z∈xs, z.OK s t D) :
    Realizes t (xs.map MarkedSegment.atom) (markedWord xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have htail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    cases x with
    | literal a => exact .letter a htail
    | slot B ps =>
      obtain ⟨v,hv,hB⟩ := (h (.slot B ps) List.mem_cons_self).1
      change Realizes t (.slot B :: xs.map MarkedSegment.atom) (runWords ps * markedWord xs)
      rw [←hv]
      exact .slot B v hB htail

section Normalization
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

private theorem normal_typed (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (x : PosWord A) :
    t (normalResidue s t x)=t x := by
  have h := (Collect.normalize_sound (joint s t) x.val).type_eq
  change extendTyping (joint s t) x.val=extendTyping (joint s t) (normalResidue s t x).val at h
  rw [extendTyping_pos,extendTyping_pos] at h
  exact congrArg Prod.snd (WithOne.coe_inj.mp h).symm

/-- Normalize every positive slot with the joint typing and then
refine it into marked pieces. The whole original word is mirrored:
length and every surrounding membership test are unchanged. -/
theorem marked_normalization {L : Set (Word A)} (s : PosWord A →ₙ* S)
    (t : PosWord A →ₙ* T) (hL : SubTwo L s) {ρ : ℕ} (hρ : 0<ρ)
    (hs : Uniform s ρ) (ht : Uniform t ρ) {p : List (Atom A T)} {w : Word A}
    (h : Realizes t p w) :
    let c := blockLength A (S×T)
    let b := 3*Fintype.card A^c+1
    ∃ xs : List (MarkedSegment A T), xs.map MarkedSegment.atom=p ∧
      Mirrors L w (markedWord xs) ∧ totalMarks xs≤p.length*(1+6*b*(c*ρ)) ∧
      ∀ x∈xs, x.OK s t (c*ρ) := by
  let c := blockLength A (S×T)
  let b := 3*Fintype.card A^c+1
  induction h with
  | nil =>
    exact ⟨[],rfl,Mirrors.refl L _,Nat.zero_le _,by simp⟩
  | @letter a p r h ih =>
    obtain ⟨xs,hp,hm,hb,ho⟩ := ih
    change totalMarks xs≤p.length*(1+6*b*(c*ρ)) at hb
    refine ⟨.literal a::xs,by simp only [List.map_cons,MarkedSegment.atom,hp],
      (Mirrors.refl L (FreeMonoid.of a)).mul hm,?_,?_⟩
    · change 1+totalMarks xs≤(p.length+1)*(1+6*b*(c*ρ))
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact ho x hx
  | @slot B v p r hB h ih =>
    obtain ⟨xs,hp,hm,hb,ho⟩ := ih
    change totalMarks xs≤p.length*(1+6*b*(c*ρ)) at hb
    let vn := normalResidue s t v
    have hShape : BoundedShape c b vn.val := Collect.normalize_shape (joint s t) v.val
    obtain ⟨ps,hw,hMarks,hOK⟩ := refine_shape s t hρ hs ht hShape
    have hMirror := normalResidue_mirror s t hL v
    have hSlot : MarkedSegment.OK s t (c*ρ) (.slot B ps) :=
      ⟨⟨vn,hw.symm,(normal_typed s t v).symm ▸ hB⟩,hOK⟩
    refine ⟨.slot B ps::xs,by simp only [List.map_cons,MarkedSegment.atom,hp],?_,?_,?_⟩
    · change Mirrors L (v.val*r) (runWords ps*markedWord xs)
      rw [hw]
      exact hMirror.mul hm
    · change markedCount ps+totalMarks xs≤(p.length+1)*(1+6*b*(c*ρ))
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hSlot
      · exact ho x hx
/-- The refined word is still shortest in the same pattern; no
membership or test premise on the later reset stages follows
from this claim or is needed here. -/
theorem marked_shortest {L : Set (Word A)} (s : PosWord A →ₙ* S)
    (t : PosWord A →ₙ* T) (hL : SubTwo L s) {ρ : ℕ} (hρ : 0<ρ)
    (hs : Uniform s ρ) (ht : Uniform t ρ) {p : List (Atom A T)} {w : Word A}
    (h : Shortest t L p w) :
    let c := blockLength A (S×T)
    let b := 3*Fintype.card A^c+1
    ∃ xs : List (MarkedSegment A T), xs.map MarkedSegment.atom=p ∧
      Shortest t L p (markedWord xs) ∧ (markedWord xs).length=w.length ∧
      totalMarks xs≤p.length*(1+6*b*(c*ρ)) ∧ (∀ x∈xs, x.OK s t (c*ρ)) := by
  obtain ⟨xs,hp,hm,hb,ho⟩ := marked_normalization s t hL hρ hs ht h.2.2.1
  have he := marked_realizes s t _ xs ho
  rw [hp] at he
  have hn : markedWord xs≠1 := by
    intro hn
    exact h.1 (FreeMonoid.length_eq_zero.mp (by
      simpa only [hn,FreeMonoid.length_one] using hm.length_eq))
  exact ⟨xs,hp,⟨hn,hm.membership.mp h.2.1,he,fun u hn hu hp =>
    hm.length_eq.symm.le.trans (h.2.2.2 u hn hu hp)⟩,hm.length_eq.symm,hb,ho⟩

end Normalization


/-- Retain the enclosing slot on expansion: this list is flattened
only when passing to absolute coordinates in the whole word. -/
def MarkedSegment.pieces : MarkedSegment A T → List (Bool × Word A)
  | .literal a => [(true,FreeMonoid.of a)]
  | .slot _ ps => ps.flatMap MarkedPiece.pieces

omit [Semigroup T] in
theorem MarkedSegment.pieces_word (p : MarkedSegment A T) :
    expandedWord p.pieces=p.word := by
  cases p with
  | literal a => simp [MarkedSegment.pieces,expandedWord,MarkedSegment.word]
  | slot B ps => exact expand_pieces_word ps

omit [Semigroup T] in
theorem MarkedSegment.pieces_marks (p : MarkedSegment A T) :
    expandedMarks p.pieces=p.marks := by
  cases p with
  | literal a => simp [MarkedSegment.pieces,expandedMarks,MarkedSegment.marks]
  | slot B ps => exact expand_pieces_marks ps

omit [Semigroup T] in
theorem expand_marked_word (ps : List (MarkedSegment A T)) :
    expandedWord (ps.flatMap MarkedSegment.pieces)=markedWord ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,expandedWord_append,ih,p.pieces_word]
    rfl

omit [Semigroup T] in
theorem expand_marked_count (ps : List (MarkedSegment A T)) :
    expandedMarks (ps.flatMap MarkedSegment.pieces)=totalMarks ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,expandedMarks_append,ih,p.pieces_marks]
    rfl

end P13.Completion
