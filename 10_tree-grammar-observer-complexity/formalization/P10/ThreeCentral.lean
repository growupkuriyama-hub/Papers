import P10.CentralCertificates

namespace P10.ThreeLower

def matrices : List (TermMatrix A) := elements.flatMap fun a =>
  elements.flatMap fun b => elements.flatMap fun c => elements.map fun d => ⟨a,b,c,d⟩

theorem mem_matrices (w : TermMatrix A) : w ∈ matrices := by
  rcases w with ⟨a,b,c,d⟩
  exact List.mem_flatMap.mpr ⟨a,mem_elements a,List.mem_flatMap.mpr ⟨b,mem_elements b,
    List.mem_flatMap.mpr ⟨c,mem_elements c,List.mem_map.mpr ⟨d,mem_elements d,rfl⟩⟩⟩⟩

def matrixCode (w : TermMatrix A) : Nat := w.a.val+3*w.b.val+9*w.c.val+27*w.d.val

def checkCentral (m : A → A → A) (below above : A → A → Bool) (bits : Nat) : Bool :=
  let used (w : TermMatrix A) := bits.testBit (matrixCode w)
  let selected := matrices.filter used
  elements.all (fun x => used ⟨x,x,x,x⟩ &&
    elements.all (fun y =>
      if above x y then used ⟨x,x,y,y⟩ && used ⟨x,y,x,y⟩ else true)) &&
  selected.all (fun w => (!below w.a w.b || below w.c w.d) &&
    selected.all (fun v => used (w.op m v)))

def getCentral (m : A → A → A) (below above : A → A → Bool) (bits : Nat)
    (h : checkCentral m below above bits=true) :
    CentralCertificate m (fun x y => below x y=true) (fun x y => above x y=true) where
  seen := fun w => bits.testBit (matrixCode w)=true
  row := by
    intro x y hy
    simp only [checkCentral,Bool.and_eq_true,List.all_eq_true] at h
    have hh := (h.1 x (mem_elements x)).2 y (mem_elements y)
    simpa only [hy,if_true,Bool.and_eq_true] using (show
      bits.testBit (matrixCode ⟨x,x,y,y⟩)=true ∧ bits.testBit (matrixCode ⟨x,y,x,y⟩)=true from
      by simpa only [hy,if_true,Bool.and_eq_true] using hh).1
  col := by
    intro x y hy
    simp only [checkCentral,Bool.and_eq_true,List.all_eq_true] at h
    have hh := (h.1 x (mem_elements x)).2 y (mem_elements y)
    exact (show bits.testBit (matrixCode ⟨x,x,y,y⟩)=true ∧
      bits.testBit (matrixCode ⟨x,y,x,y⟩)=true from by
        simpa only [hy,if_true,Bool.and_eq_true] using hh).2
  diagonal := by
    intro x
    simp only [checkCentral,Bool.and_eq_true,List.all_eq_true] at h
    exact (h.1 x (mem_elements x)).1
  step := by
    intro x y hx hy
    simp only [checkCentral,Bool.and_eq_true,List.all_eq_true] at h
    exact (h.2 x (List.mem_filter.mpr ⟨mem_matrices x,hx⟩)).2 y
      (List.mem_filter.mpr ⟨mem_matrices y,hy⟩)
  central := by
    intro x hx hbx
    simp only [checkCentral,Bool.and_eq_true,List.all_eq_true] at h
    have hh := (h.2 x (List.mem_filter.mpr ⟨mem_matrices x,hx⟩)).1
    simpa [hbx] using hh

def eqFlag (x y : A) : Bool := x == y
def blockFlag (bits : Nat) (x y : A) : Bool :=
  bits.testBit x.val == bits.testBit y.val

def blockSetoid (bits : Nat) : Setoid A where
  r := fun x y => blockFlag bits x y=true
  iseqv := ⟨fun _ => by simp [blockFlag],fun h => by simp only [blockFlag,beq_iff_eq] at *; exact h.symm,
    fun h k => by simp only [blockFlag,beq_iff_eq] at *; exact h.trans k⟩

def checkBlock (m : A → A → A) (bits : Nat) : Bool :=
  elements.all (fun p => elements.all fun x => elements.all fun y =>
    if blockFlag bits x y then blockFlag bits (m p x) (m p y) && blockFlag bits (m x p) (m y p)
    else true)

def blockCongruence (m : A → A → A) (bits : Nat) (h : checkBlock m bits=true) :
    ObserverCongruence (namedBinaryObserver m) :=
  binaryObserverCongruence _ (blockSetoid bits)
    (fun p x y hxy => by
      simp only [checkBlock,List.all_eq_true] at h
      have hh := h p (mem_elements p) x (mem_elements x) y (mem_elements y)
      change blockFlag bits x y=true at hxy
      rw [if_pos hxy,Bool.and_eq_true] at hh
      exact hh.1)
    (fun p x y hxy => by
      simp only [checkBlock,List.all_eq_true] at h
      have hh := h p (mem_elements p) x (mem_elements x) y (mem_elements y)
      change blockFlag bits x y=true at hxy
      rw [if_pos hxy,Bool.and_eq_true] at hh
      exact hh.2)

theorem central_one_tower (m : A → A → A) (matrix : Nat)
    (h : checkCentral m eqFlag (fun _ _ => true) matrix=true) :
    SequentialTower (semigroupSignature A) 3 A (namedBinaryObserver m) 1 := by
  let e := ObserverCongruence.total (namedBinaryObserver m)
  have hcentral := getCentral m eqFlag (fun _ _ => true) matrix h
  have he : CentralCertificate m Eq e.eqv.r := by
    simpa [eqFlag,beq_iff_eq] using hcentral
  refine .layer e (he.linearAbelian e).sequential (fun p => ?_) (.top ⟨?_⟩)
  · have h := Finite.card_le_of_injective (fun (x : {q : A // e.eqv.r p q}) => x.val)
      (fun _ _ h => Subtype.ext h)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h
  · intro x y
    obtain ⟨x,rfl⟩ := e.toQuot_surjective x
    obtain ⟨y,rfl⟩ := e.toQuot_surjective y
    exact e.toQuot_eq.mpr trivial

theorem central_two_tower (m : A → A → A) (part inner outer : Nat)
    (h : checkBlock m part=true)
    (hi : checkCentral m eqFlag (blockFlag part) inner=true)
    (ho : checkCentral m (blockFlag part) (fun _ _ => true) outer=true) :
    SequentialTower (semigroupSignature A) 3 A (namedBinaryObserver m) 2 := by
  let e := blockCongruence m part h
  have hc : CentralCertificate m Eq e.eqv.r := by
    simpa only [eqFlag,beq_iff_eq] using getCentral m eqFlag (blockFlag part) inner hi
  have hc' : CentralCertificate m e.eqv.r (fun _ _ => True) := by
    simpa using getCentral m (blockFlag part) (fun _ _ => true) outer ho
  let d := ObserverCongruence.total e.quotAlg
  have hdc : d.LinearAbelian := hc'.quotient_total_linearAbelian e
  have hcard : Nat.card (Quotient e.eqv) ≤ 3 := by
    have he := Finite.card_le_of_surjective e.toQuot e.toQuot_surjective
    simpa only [Nat.card_eq_fintype_card (α := A),Fintype.card_fin] using he
  refine .layer e (hc.linearAbelian e).sequential (fun p => ?_)
    (.layer d hdc.sequential (fun p => ?_) (.top ⟨?_⟩))
  · have he := Finite.card_le_of_injective (fun (x : {q : A // e.eqv.r p q}) => x.val)
      (fun _ _ h => Subtype.ext h)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using he
  · letI : Finite (Quotient e.eqv) := Finite.of_surjective e.toQuot e.toQuot_surjective
    exact (Finite.card_le_of_injective (fun (x : {q : Quotient e.eqv // d.eqv.r p q}) => x.val)
      (fun _ _ h => Subtype.ext h)).trans hcard
  · intro x y
    obtain ⟨x,rfl⟩ := d.toQuot_surjective x
    obtain ⟨y,rfl⟩ := d.toQuot_surjective y
    exact d.toQuot_eq.mpr trivial

end P10.ThreeLower

namespace P10.ThreeLower

structure CentralRow where
  code : Nat
  part : Nat
  inner : Nat
  outer : Nat

def CentralRow.accepts (r : CentralRow) : Bool :=
  let f := table r.code
  decide (r.code<19683) &&
  (if r.part=0 then checkCentral f eqFlag (fun _ _ => true) r.outer
   else checkBlock f r.part && checkCentral f eqFlag (blockFlag r.part) r.inner &&
    checkCentral f (blockFlag r.part) (fun _ _ => true) r.outer)

theorem CentralRow.tower (r : CentralRow) (h : r.accepts=true) :
    ∃ n, SequentialTower (semigroupSignature A) 3 A (namedBinaryObserver (table r.code)) n := by
  simp only [CentralRow.accepts,Bool.and_eq_true] at h
  by_cases ht : r.part=0
  · exact ⟨1,central_one_tower _ _ (by simpa [ht] using h.2)⟩
  · have hh := h.2
    simp only [if_neg ht,Bool.and_eq_true] at hh
    exact ⟨2,central_two_tower _ _ _ _ hh.1.1 hh.1.2 hh.2⟩

structure CentralBatch where
  rows : List CentralRow
  checked : rows.all CentralRow.accepts = true

end P10.ThreeLower
