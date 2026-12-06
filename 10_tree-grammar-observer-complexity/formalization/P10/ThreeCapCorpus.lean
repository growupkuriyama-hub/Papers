import P10.ThreeAbsoluteExclusion

namespace P10.ThreeLower

def rangeTest (f : A → A → A) (x : A) : Bool :=
  elements.any fun p => elements.any fun q => f p q == x

theorem rangeTest_iff (f : A → A → A) (x : A) :
    rangeTest f x=true ↔ ∃ p q, f p q=x := by
  simp only [rangeTest,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨p,_,q,_,h⟩
    exact ⟨p,q,h⟩
  · rintro ⟨p,q,h⟩
    exact ⟨p,mem_elements p,q,mem_elements q,h⟩

abbrev capDigits (row : Nat) := row / 32768
def capBound (digits : Nat) (x : A) (L : Finset A) : Nat :=
  (digits / 3^(8*x.val+setCode L)) % 3

def active (digits : Nat) (p : A × Nat) : Bool :=
  p.2 == 0 || decide (0 < capBound digits p.1 (mask p.2))

def capStates (digits : Nat) : List (A × Nat) :=
  (elements.product (List.range 8)).filter (active digits)

theorem capStates_of_allowed (digits : Nat) (x : A) (s : Finset A)
    (h : s=∅ ∨ 0 < capBound digits x s) : (x,setCode s) ∈ capStates digits := by
  have hc : ∀ s : Finset A, setCode s < 8 := by decide
  apply List.mem_filter.mpr
  refine ⟨List.mem_product.mpr ⟨mem_elements x,List.mem_range.mpr (hc s)⟩,?_⟩
  rcases h with rfl | h
  · simp [active,setCode]
  · have hp : decide (0 < capBound digits x s)=true := decide_eq_true h
    simp [active,mask_setCode,hp]

def checkCap (f : A → A → A) (digits : Nat) : Bool :=
  elements.all (fun x => elements.all (fun y =>
    if rangeTest f x && rangeTest f y && decide (x≠y) then
      decide (1 ≤ capBound digits x {y})
    else true)) &&
  (capStates digits).all (fun s => (capStates digits).all (fun t =>
    let r := BinarySwitch.combine f s.1 t.1 (mask s.2) (mask t.2)
    decide (f s.1 t.1 ∉ r →
      min 3 (capBound digits s.1 (mask s.2)+capBound digits t.1 (mask t.2)) ≤
        capBound digits (f s.1 t.1) r)))

def getCapCertificate (f : A → A → A) (digits : Nat) (h : checkCap f digits = true) :
    BinarySwitch.CappedCertificate f
      (fun x y => rangeTest f x=true ∧ rangeTest f y=true) 3 where
  bound := capBound digits
  leaf := by
    intro x y hxy hn
    simp only [checkCap,Bool.and_eq_true,List.all_eq_true] at h
    have hc := h.1 x (mem_elements x) y (mem_elements y)
    simpa [hxy.1,hxy.2,hn] using hc
  step := by
    intro x y L R hx hy hn
    simp only [checkCap,Bool.and_eq_true,List.all_eq_true] at h
    have hh := h.2 (x,setCode L) (capStates_of_allowed digits x L hx)
      (y,setCode R) (capStates_of_allowed digits y R hy)
    simp only [decide_eq_true_eq,mask_setCode] at hh
    exact hh hn
  below := fun x L _ => Nat.mod_lt _ (by decide)

def capAccepts (row : Nat) : Bool :=
  decide (tableCode row < 19683) && checkCap (table (tableCode row)) (capDigits row)

theorem capAccepts_sound (row : Nat) (h : capAccepts row=true) :
    CancellationBound (namedBinaryObserver (table (tableCode row))) 3 := by
  simp only [capAccepts,Bool.and_eq_true] at h
  let f := table (tableCode row)
  let c := getCapCertificate f (capDigits row) h.2
  have hsame : binaryEval (namedBinaryObserver f) = f := rfl
  rw [← hsame] at c
  apply c.cancellationBound _ _ _
  intro x y hx hy
  exact ⟨(rangeTest_iff f x).mpr ((namedBinaryObserver_nonleaf f x).mp hx),
    (rangeTest_iff f y).mpr ((namedBinaryObserver_nonleaf f y).mp hy)⟩

structure CapBatch where
  rows : List Nat
  checked : rows.all capAccepts = true

end P10.ThreeLower
