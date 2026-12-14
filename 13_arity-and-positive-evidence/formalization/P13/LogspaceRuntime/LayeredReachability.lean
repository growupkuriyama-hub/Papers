import P13.DiagnosticSupport.TransitionTwoWayReductions

/-! General reachability to DAG reachability. Use an explicit clock and
idle steps. The clock lemma applies to arbitrary finite nondeterministic
transition graphs, not just the configuration graph of the paper. -/
namespace P11.Complexity.Layered

open Relation P11.FixedTyping.LabelledGraph
variable {V A : Type*}

def padded (d : V → A → V) (p : V) : Option A → V
  | none => p
  | some a => d p a

def Arc (d : V → A → V) (B : ℕ) (p q : Fin (B+1) × V) : Prop :=
  q.1.val = p.1.val + 1 ∧ (p.2 = q.2 ∨ HasArc d p.2 q.2)

theorem increasing {d : V → A → V} {B : ℕ} {p q : Fin (B+1) × V}
    (h : TransGen (Arc d B) p q) : p.1.val < q.1.val := by
  induction h with
  | single h => exact h.1.symm ▸ Nat.lt_succ_self _
  | tail _ h ih => exact ih.trans (h.1.symm ▸ Nat.lt_succ_self _)

theorem sound {d : V → A → V} {B : ℕ} {p q : Fin (B+1) × V}
    (h : ReflTransGen (Arc d B) p q) : Reach d p.2 q.2 := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | tail _ he ih =>
    rcases he.2 with he | ⟨a,ha⟩
    · exact he ▸ ih
    · exact ih.trans ⟨[a],ha⟩

private theorem read_some (d : V → A → V) (x : V) (w : List A) :
    read (padded d) x (w.map some) = read d x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (d x a)

private theorem read_idle (d : V → A → V) (x : V) (k : ℕ) :
    read (padded d) x (List.replicate k none) = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ih

private theorem walk_clock (d : V → A → V) (B : ℕ) (i : Fin (B+1)) (x : V)
    (w : List (Option A)) (h : i.val+w.length ≤ B) :
    ReflTransGen (Arc d B) (i,x)
      (⟨i.val+w.length,Nat.lt_succ_of_le h⟩,read (padded d) x w) := by
  induction w generalizing i x with
  | nil =>
    have he : (⟨i.val+([ ] : List (Option A)).length,Nat.lt_succ_of_le h⟩ : Fin (B+1)) = i :=
      Fin.ext (Nat.add_zero _)
    simp only [he,read_nil]
    exact .refl
  | cons a w ih =>
    let j : Fin (B+1) := ⟨i.val+1, by simp only [List.length_cons] at h; omega⟩
    have hj : j.val+w.length ≤ B := by simp only [List.length_cons] at h; dsimp [j]; omega
    have edge : Arc d B (i,x) (j,padded d x a) := by
      refine ⟨rfl,?_⟩
      cases a with
      | none => exact Or.inl rfl
      | some a => exact Or.inr ⟨a,rfl⟩
    have r := ReflTransGen.head edge (ih j (padded d x a) hj)
    have same : (⟨j.val+w.length,Nat.lt_succ_of_le hj⟩ : Fin (B+1)) =
        ⟨i.val+(a::w).length,Nat.lt_succ_of_le h⟩ := by
      apply Fin.ext
      simp only [j,List.length_cons]
      omega
    rw [same] at r
    exact r

/-- Any witness shorter than the clock budget can be padded exactly
to the last layer. No extra reachability is introduced by the padding. -/
theorem complete (d : V → A → V) (B : ℕ) {p q : V} {w : List A}
    (hw : read d p w = q) (hl : w.length ≤ B) :
    ReflTransGen (Arc d B) (0,p) (Fin.last B,q) := by
  let u := w.map some ++ List.replicate (B-w.length) none
  have hu : u.length = B := by
    simp only [u,List.length_append,List.length_map,List.length_replicate]
    omega
  have hread : read (padded d) p u = q := by
    simp only [u,read_append,read_some,read_idle,hw]
  have h : (0 : Fin (B+1)).val+u.length ≤ B := by simp [hu]
  have hr := walk_clock d B 0 p u h
  have he : (⟨(0 : Fin (B+1)).val+u.length,Nat.lt_succ_of_le h⟩ : Fin (B+1)) = Fin.last B := by
    apply Fin.ext
    simp [hu]
  simpa only [hread,he] using hr

theorem iff_finite [Fintype V] (d : V → A → V) (p q : V) :
    let B := Fintype.card V-1
    ReflTransGen (Arc d B) (0,p) (Fin.last B,q) ↔ Reach d p q := by
  dsimp only
  refine ⟨sound,?_⟩
  intro h
  obtain ⟨w,hw,hl⟩ := (reach_iff_short d p q).mp h
  exact complete d _ hw (by omega)

def edgeBit {n m : ℕ} (d : Fin n → Fin m → Fin n) (B : ℕ) :
    Fin ((B+1)*n) → Fin ((B+1)*n) → Bool :=
  fun a b =>
    let p : Fin (B+1) × Fin n := finProdFinEquiv.symm a
    let q : Fin (B+1) × Fin n := finProdFinEquiv.symm b
    decide (q.1.val=p.1.val+1) &&
      (decide (p.2=q.2) || Stream.Config.seek (fun a => decide (d p.2 a=q.2)) m)

theorem edgeBit_iff {n m : ℕ} (d : Fin n → Fin m → Fin n) (B : ℕ)
    (p q : Fin (B+1) × Fin n) :
    edgeBit d B (finProdFinEquiv p) (finProdFinEquiv q) = true ↔ Arc d B p q := by
  simp only [edgeBit,Equiv.symm_apply_apply,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,Stream.Config.seek_spec,Arc,HasArc]
  exact and_congr Iff.rfl (or_congr Iff.rfl
    ⟨fun ⟨a,_,ha⟩ => ⟨a,ha⟩,fun ⟨a,ha⟩ => ⟨a,a.isLt,ha⟩⟩)

/-- Every emitted edge strictly increases the actual row-major vertex
number. Thus the output is already topologically numbered. -/
theorem edgeBit_ordered {n m : ℕ} (d : Fin n → Fin m → Fin n) (B : ℕ)
    {i j : Fin ((B+1)*n)} (h : edgeBit d B i j = true) : i.val < j.val := by
  obtain ⟨p,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨q,rfl⟩ := finProdFinEquiv.surjective j
  have he := ((edgeBit_iff d B p q).mp h).1
  change p.2.val+n*p.1.val < q.2.val+n*q.1.val
  rw [he,Nat.mul_add,Nat.mul_one]
  have hb := p.2.isLt
  omega

theorem encoded_iff {n m : ℕ} (d : Fin n → Fin m → Fin n) (p q : Fin n) :
    ReflTransGen (fun i j : Fin (((n-1)+1)*n) => edgeBit d (n-1) i j=true)
      (finProdFinEquiv (0,p)) (finProdFinEquiv (Fin.last (n-1),q)) ↔ Reach d p q := by
  let B := n-1
  have hl := iff_finite d p q
  rw [Fintype.card_fin] at hl
  refine ⟨fun h => hl.mp ?_,fun h => ?_⟩
  · have back (x y : Fin ((B+1)*n))
        (hx : ReflTransGen (fun a b => edgeBit d B a b=true) x y) :
        ReflTransGen (Arc d B) (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) := by
      induction hx with
      | refl => exact .refl
      | tail _ he ih =>
        exact ih.tail ((edgeBit_iff d B _ _).mp (by simpa only [Equiv.apply_symm_apply] using he))
    have hh := back (finProdFinEquiv ((0 : Fin (B+1)),p))
      (finProdFinEquiv (Fin.last B,q)) h
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
    exact hh
  · have fwd (x y : Fin (B+1) × Fin n) (hr : ReflTransGen (Arc d B) x y) :
        ReflTransGen (fun a b => edgeBit d B a b=true) (finProdFinEquiv x) (finProdFinEquiv y) := by
      induction hr with
      | refl => exact .refl
      | tail _ he ih => exact ih.tail ((edgeBit_iff d B _ _).mpr he)
    exact fwd _ _ (hl.mpr h)

def emit {n m : ℕ} (d : Fin n → Fin m → Fin n) (B : ℕ)
    (off : Fin (((B+1)*n)*((B+1)*n))) : Bool :=
  let rowCol : Fin ((B+1)*n) × Fin ((B+1)*n) := finProdFinEquiv.symm off
  edgeBit d B rowCol.1 rowCol.2

theorem emit_eq {n m : ℕ} (d : Fin n → Fin m → Fin n) (B : ℕ)
    (i j : Fin ((B+1)*n)) : emit d B (finProdFinEquiv (i,j)) = edgeBit d B i j := by
  simp [emit]

/-- Indexed emitter scratch: cursor, decoded row/column and their
temporaries, local counters and finite control. Only a single output
cell is computed at a time. -/
abbrev EmitterRegisters (n m B : ℕ) :=
  let w := (B+1)*n
  Fin (w*w) × (Fin 4 → Fin (w+1)) × (Fin 3 → Fin (n+m+B+2)) × Fin 8

theorem emitter_bit_bound (n m B b : ℕ) (h : n+m+B+2 ≤ 2^b) :
    Fintype.card (EmitterRegisters n m B) ≤ 2^(15*b+3) := by
  let x := n+m+B+2
  let w := (B+1)*n
  have hw : w+1 ≤ x^2 := by
    calc
      _ ≤ (B+1)*(n+1) := by dsimp [w]; rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ _ := by rw [pow_two]; apply Nat.mul_le_mul <;> dsimp [x] <;> omega
  have hw' : w ≤ x^2 := (Nat.le_succ _).trans hw
  simp only [EmitterRegisters,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  change w*w*((w+1)^4*(x^3*8)) ≤ _
  have poly (u : ℕ) : u^2*u^2*((u^2)^4*(u^3*8)) = 8*u^15 := by ring
  calc
    _ ≤ x^2*x^2*((x^2)^4*(x^3*8)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hw' hw')
        (Nat.mul_le_mul (Nat.pow_le_pow_left hw 4) le_rfl)
    _ = 8*x^15 := poly x
    _ ≤ 8*(2^b)^15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_mul,Nat.mul_comm b 15,pow_add]; ring

end P11.Complexity.Layered
