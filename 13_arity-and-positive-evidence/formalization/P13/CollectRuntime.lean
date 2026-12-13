import P13.CollectMeter

/-! An explicit upper debit for list-cell work in the collecting scan.
The alphabet, semigroup and cut table are fixed. Charges are upper bounds
in a unit-cost cell model (including counters bounded by input length),
not a claim about Lean's compiler or elapsed time. -/
namespace P13.Collect

set_option maxRecDepth 4096

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A S : Type*} [Semigroup S]

/-- The scan's linear search examines the original key, never the
expanded word at an entry. One final test is charged on a miss. -/
def probes [DecidableEq A] (key : Word A) : List (Entry A) → ℕ
  | [] => 1
  | e::es => 1 + if key.toList=e.key.toList then 0 else probes key es

theorem probes_le [DecidableEq A] (key : Word A) (es : List (Entry A)) :
    probes key es ≤ es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : key.toList=e.key.toList <;> simp only [probes,h,if_true,if_false,List.length_cons] <;> omega

/-- Debit of one attempted step in the list-cell model. Charge a full
length test, both fixed-length prefix traversals, the matching-key
search, at most one copy of the entry list, and a fixed selection
allowance. The allowance covers constructing/checking a cut on a
length-c key (equivalently, lookup in the finite fixed cut table). -/
def stepDebit [DecidableEq A] (c cutAllowance : ℕ) (es : List (Entry A)) (w : Word A) : ℕ :=
  (w.length+1) + if w.length<c then 0 else
    4*c+6 + (8*c+16)*probes (FreeMonoid.ofList (w.toList.take c)) es + es.length + cutAllowance

def stepConstant (c k cutAllowance : ℕ) : ℕ :=
  1 + (4*c+6 + (8*c+16)*(k+1) + k + cutAllowance)

theorem stepDebit_le [DecidableEq A] [Fintype A]
    (s : PosWord A →ₙ* S) {c : ℕ} (cutAllowance : ℕ) {es : List (Entry A)}
    {w : Word A} (hI : Invariant s c es) :
    stepDebit c cutAllowance es w ≤ w.length + stepConstant c (Fintype.card A^c) cutAllowance := by
  have hk := keys_card s hI
  have hp : probes (FreeMonoid.ofList (w.toList.take c)) es ≤ Fintype.card A^c + 1 :=
    (probes_le _ _).trans (Nat.add_le_add_right hk 1)
  have hm := Nat.mul_le_mul_left (8*c+16) hp
  by_cases h : w.length<c <;> simp only [stepDebit,h,if_true,if_false,stepConstant] <;> omega

private theorem extra_le_render (e : Entry A) : e.extra+1 ≤ e.render.length := by
  have ha : 1 ≤ e.cut.anchor.val.length := Nat.pos_of_ne_zero
    (fun h => e.cut.anchor.property (FreeMonoid.length_eq_zero.mp h))
  have hu : 1 ≤ e.cut.u.length := by
    simp only [LoopCut.u,FreeMonoid.length_mul]
    omega
  have hm : e.extra+1 ≤ e.cut.u.length*(e.extra+1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (e.extra+1) hu
  simp only [Entry.render,LoopCut.z,FreeMonoid.length_mul,len_pow]
  omega

/-- Expand powers by repeatedly placing one whole loop in front of the
output accumulated so far. Thus each copy visits only that loop's
cells. Use this equivalent code to specify the output-expansion
debit, independent of the original implementation of powers. -/
def expandPower (u : Word A) : ℕ → Word A
  | 0 => 1
  | j+1 => u * expandPower u j

theorem expandPower_eq (u : Word A) (j : ℕ) : expandPower u j=u^j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [expandPower,ih,pow_succ']

def expand (e : Entry A) : Word A :=
  e.cut.pre.val * (expandPower e.cut.u (e.extra+1) * (e.cut.anchor.val * e.cut.post.val))

theorem expand_eq (e : Entry A) : expand e=e.render := by
  simp only [expand,expandPower_eq,Entry.render,LoopCut.z,mul_assoc]

def output (es : List (Entry A)) (r : Word A) : Word A :=
  (es.map expand).prod*r

theorem output_eq (es : List (Entry A)) (r : Word A) : output es r=render es*r := by
  have h : (es.map expand).prod=render es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,List.prod_cons,render_cons,expand_eq,ih]
  simp only [output,h]

/-- Debit each copy of a loop, its counter step, the fixed pieces, and
the list-of-blocks concatenation. The residual list is already
constructed; an extra traversal of it is permitted by the debit. -/
def outputDebit (es : List (Entry A)) (r : Word A) : ℕ :=
  (es.map fun e => 4*e.render.length+2*(e.extra+1)+12).sum + r.length+1

theorem outputDebit_le (es : List (Entry A)) (r : Word A) :
    outputDebit es r ≤ 6*(render es*r).length+12*es.length+1 := by
  induction es with
  | nil => simp [outputDebit,render]; omega
  | cons e es ih =>
    have he := extra_le_render e
    simp only [outputDebit,List.map_cons,List.sum_cons,render_cons,
      FreeMonoid.length_mul,List.length_cons] at ih ⊢
    omega

def normalizeMetered [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (cutAllowance : ℕ) (w : Word A) : Word A × ℕ :=
  let z := meteredCore (step s) (stepDebit (blockLength A S) cutAllowance) w.length [] w
  (output z.1.1 z.1.2,(w.length+1)+z.2+outputDebit z.1.1 z.1.2)

theorem normalizeMetered_fst [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (cutAllowance : ℕ) (w : Word A) :
    (normalizeMetered s cutAllowance w).1=normalize s w := by
  simp only [normalizeMetered,output_eq,meteredCore_fst,normalize,scan]

private theorem charges_add {n k C used out slots : ℕ}
    (hUsed : used≤n*(n+C)) (hOut : out≤6*n+12*slots+1) (hSlots : slots≤k) :
    (n+1)+used+out ≤ n*(n+C)+7*n+12*k+2 := by omega

private theorem exitBudget [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (w : Word A) (out : List (Entry A) × Word A)
    (h : out = scan s w.length [] w) :
    outputDebit out.1 out.2 ≤ 6*w.length + 12*(Fintype.card A^blockLength A S)+1 := by
  have hI : Invariant s (blockLength A S) [] := ⟨List.nodup_nil,by simp⟩
  have hc := scan_correct s w.length [] w (Nat.le_refl _) hI
  have hl : (render out.1*out.2).length=w.length := by
    rw [h]
    simpa only [render_nil,one_mul] using hc.2.2.length_eq.symm
  have hk : out.1.length ≤ Fintype.card A^blockLength A S := by
    rw [h]
    exact keys_card s hc.2.1
  have hh := outputDebit_le out.1 out.2
  rw [hl] at hh
  omega

private theorem meterBudget [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (cutAllowance : ℕ) (w : Word A) :
    (meteredCore (step s) (stepDebit (blockLength A S) cutAllowance) w.length [] w).2 ≤
      w.length*(w.length+stepConstant (blockLength A S) (Fintype.card A^blockLength A S) cutAllowance) := by
  have hI : Invariant s (blockLength A S) [] := ⟨List.nodup_nil,by simp⟩
  refine metered_scan_le s (stepDebit (blockLength A S) cutAllowance) ?_ w.length [] w hI (Nat.le_refl _)
  intro es w' he hw
  exact (stepDebit_le s cutAllowance he).trans (Nat.add_le_add_right hw _)

theorem normalizeMetered_le [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (cutAllowance : ℕ) (w : Word A) :
    let c := blockLength A S
    let k := Fintype.card A^c
    (normalizeMetered s cutAllowance w).2 ≤
      w.length*(w.length + stepConstant c k cutAllowance) + 7*w.length+12*k+2 := by
  let c := blockLength A S
  let k := Fintype.card A^c
  let z := meteredCore (step s) (stepDebit c cutAllowance) w.length [] w
  have hz : z.1 = scan s w.length [] w := meteredCore_fst _ _ _ _ _
  have h := charges_add (n:=w.length) (k:=k) (slots:=k)
    (meterBudget s cutAllowance w) (exitBudget s w z.1 hz) (Nat.le_refl k)
  exact h

/-- Any chosen implementation of the selector on fixed-length block
keys has a uniform allowance for its supplied work function: all
these inputs belong to one finite table. -/
theorem finite_cut_allowance [Finite A] (c : ℕ) (work : ShortWord A c → ℕ) :
    ∃ allowance : ℕ, ∀ x, work x ≤ allowance := by
  classical
  letI : Fintype (ShortWord A c) := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset (ShortWord A c)).sup work,?_⟩
  intro x
  exact Finset.le_sup (f:=work) (Finset.mem_univ x)

end P13.Collect
