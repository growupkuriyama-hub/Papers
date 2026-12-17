import P10.ConjunctionCertificate

namespace P10.ThreeLower

abbrev A := Fin 3

def toA (n : Nat) : A := ⟨n % 3,Nat.mod_lt _ (by decide)⟩

/-- Table numbering uses the Python corpus's lexicographic ordering. -/
def table (code : Nat) (x y : A) : A :=
  toA (code / 3^(8-(3*x.val+y.val)))

def mask (bits : Nat) : Finset A :=
  Finset.univ.filter fun x => bits.testBit x.val

/-- Trace digits 1–3 are left translations, 4–6 right translations.
The outermost instruction is the least significant base-seven digit. -/
def decodeProgram : Nat → Nat → TranslationProgram A
  | 0, _ => .hole
  | fuel+1, code =>
    let digit := code % 7
    if digit = 0 then .hole
    else
      let c := decodeProgram fuel (code/7)
      if digit ≤ 3 then .left (toA (digit-1)) c
      else .right c (toA (digit-4))

abbrev tableCode (row : Nat) := row % 32768
abbrev supportCode (row : Nat) := (row / 32768) % 8
abbrev rareCode (row : Nat) := (row / 262144) % 8
abbrev leftCode (row : Nat) := (row / 2097152) % 16384
abbrev rightCode (row : Nat) := (row / 34359738368) % 16384
abbrev outCode (row : Nat) := (row / 562949953421312) % 16384

def elements : List A := [0,1,2]

theorem mem_elements (x : A) : x ∈ elements := (by decide : ∀ x : A, x ∈ elements) x

@[simp] theorem mem_mask {x : A} {bits : Nat} : x ∈ mask bits ↔ bits.testBit x.val = true := by
  simp [mask]

def fastConjunction (f : A → A → A) (P R : Nat) : Bool :=
  elements.any (fun x => R.testBit x.val) &&
  elements.all (fun x => !R.testBit x.val || P.testBit x.val) &&
  elements.any (fun x => P.testBit x.val && !R.testBit x.val) &&
  elements.all (fun x => elements.all (fun y =>
    if P.testBit x.val && P.testBit y.val then
      let z := f x y
      P.testBit z.val && (R.testBit z.val == (R.testBit x.val && R.testBit y.val))
    else true))

theorem fastConjunction_sound (f : A → A → A) (P R : Nat)
    (h : fastConjunction f P R = true) :
    RelativeConjunction f (fun x => x ∈ mask P) (fun x => x ∈ mask R) := by
  simp only [fastConjunction,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨x,_,hx⟩ := h.1.1.1
  obtain ⟨y,_,hy,hy'⟩ := h.1.2
  have hs (x : A) (hx : x ∈ mask R) : x ∈ mask P := by
    have ht := h.1.1.2 x (mem_elements x)
    simp [mem_mask.mp hx] at ht
    exact mem_mask.mpr ht
  have hab (x y : A) (hx : x ∈ mask P) (hy : y ∈ mask P) :
      (f x y) ∈ mask P ∧ (f x y ∈ mask R ↔ x ∈ mask R ∧ y ∈ mask R) := by
    have ht := h.2 x (mem_elements x) y (mem_elements y)
    simp only [mem_mask.mp hx,mem_mask.mp hy,Bool.and_true,if_true,Bool.and_eq_true,true_and,
      beq_iff_eq] at ht
    exact ⟨mem_mask.mpr ht.1,by simp only [mem_mask,ht.2,Bool.and_eq_true]⟩
  refine ⟨⟨x,mem_mask.mpr hx⟩,hs,⟨y,mem_mask.mpr hy,?_⟩,
    fun x y hx hy => (hab x y hx hy).1,fun x y hx hy => (hab x y hx hy).2⟩
  intro hh
  simp [mem_mask.mp hh] at hy'

def accepts (row : Nat) : Bool :=
  decide (tableCode row < 19683) &&
  fastConjunction
    (conjugatedBinary (table (tableCode row))
      (decodeProgram 5 (leftCode row)) (decodeProgram 5 (rightCode row))
      (decodeProgram 5 (outCode row)))
    (supportCode row) (rareCode row)

theorem accepts_sound {row : Nat} (h : accepts row = true) :
    HasConjunctiveContext (namedBinaryObserver (table (tableCode row))) := by
  unfold accepts at h
  rw [Bool.and_eq_true] at h
  exact conjunctionProgram_sound _ _ _ _ _ _ (fastConjunction_sound _ _ _ h.2)

theorem batch_sound (xs : List Nat) (h : xs.all accepts = true) :
    ∀ row ∈ xs, HasConjunctiveContext (namedBinaryObserver (table (tableCode row))) := by
  intro row hr
  exact accepts_sound (List.all_eq_true.mp h row hr)

def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (tableCode x < tableCode y) && increasing (y::xs)

theorem increasing_sorted (xs : List Nat) (h : increasing xs = true) :
    (xs.map tableCode).Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      change (decide (tableCode x < tableCode y) && increasing (y::ys)) = true at h
      rw [Bool.and_eq_true] at h
      have hy := ih h.2
      apply List.Pairwise.cons ?_ hy
      intro a ha
      simp only [List.map_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact of_decide_eq_true h.1
      · exact (of_decide_eq_true h.1).trans ((List.pairwise_cons.mp hy).1 _ ha)

def certifiedBatch (xs : List Nat) (lo hi absolute relative : Nat) : Bool :=
  increasing xs &&
  xs.all (fun r => accepts r && decide (lo ≤ tableCode r ∧ tableCode r < hi) &&
    decide (supportCode r = 7 ∨ supportCode r = 3 ∨ supportCode r = 5 ∨ supportCode r = 6)) &&
  decide ((xs.filter (fun r => supportCode r = 7)).length = absolute) &&
  decide ((xs.filter (fun r => supportCode r ≠ 7)).length = relative)

structure Batch where
  lo : Nat
  hi : Nat
  absolute : Nat
  relative : Nat
  rows : List Nat
  checked : certifiedBatch rows lo hi absolute relative = true

theorem Batch.sound (b : Batch) (r : Nat) (hr : r ∈ b.rows) :
    HasConjunctiveContext (namedBinaryObserver (table (tableCode r))) ∧
      b.lo ≤ tableCode r ∧ tableCode r < b.hi ∧
      (supportCode r = 7 ∨ supportCode r = 3 ∨ supportCode r = 5 ∨ supportCode r = 6) := by
  have hc := b.checked
  simp only [certifiedBatch,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh := List.all_eq_true.mp hc.1.1.2 r hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨accepts_sound hh.1.1,hh.1.2.1,hh.1.2.2,hh.2⟩

theorem Batch.sorted (b : Batch) : (b.rows.map tableCode).Pairwise (· < ·) := by
  have hc := b.checked
  simp only [certifiedBatch,Bool.and_eq_true] at hc
  exact increasing_sorted _ hc.1.1.1

theorem Batch.counts (b : Batch) :
    (b.rows.filter (fun r => supportCode r=7)).length = b.absolute ∧
    (b.rows.filter (fun r => supportCode r≠7)).length = b.relative := by
  have hc := b.checked
  simp only [certifiedBatch,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1.2,hc.2⟩

end P10.ThreeLower
