import P13.MeteredQuerySpelling

/-! Comparing chart marks or emitted clauses need not treat an entire
tuple or word as an atomic operation. Each comparison below exposes
its label comparisons, component cells and letter comparisons. -/
namespace P13.MCFG.QueryChart
open P11.FixedTyping P13.Lower P13.FiniteRuleChart P11.WordWork

variable {A N : Type*} [DecidableEq A] [DecidableEq N] (G : CountedMCFG A N) (w : Word A)

def eqList {T : Type*} (cmp : T→T→Work Bool) : List T→List T→Work Bool
  | [],[] => Work.ret true
  | x::xs,y::ys => both (cmp x y) (eqList cmp xs ys)
  | _,_ => Work.ret false

theorem eqList_exact {T : Type*} (cmp : T→T→Work Bool)
    (hc : ∀ x y,(cmp x y).value=true ↔ x=y) (xs ys : List T) :
    (eqList cmp xs ys).value=true ↔ xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqList,Work.ret]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqList,Work.ret]
    | cons y ys => simp only [eqList,both,Bool.and_eq_true,hc,ih,List.cons.injEq]

theorem eqList_steps {T : Type*} (cmp : T→T→Work Bool) {xs ys : List T} (b : ℕ)
    (h : ∀ x∈xs,∀ y∈ys,(cmp x y).steps≤b) :
    (eqList cmp xs ys).steps≤1+xs.length*(b+1) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqList,Work.ret]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqList,Work.ret]
    | cons y ys =>
      have hb := h x List.mem_cons_self y List.mem_cons_self
      have hT := ih (ys:=ys) (fun a ha a' ha' => h a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha'))
      simp only [eqList,both,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def key (e : Entry G w) : N×List (List A) :=
  (e.1,List.ofFn (fun i => (e.2 i).val.val.toList))

omit [DecidableEq N] in
theorem key_inj : Function.Injective (key G w) := by
  intro ⟨X,x⟩ ⟨Y,y⟩ he
  have hXY : X=Y := congrArg Prod.fst he
  subst Y
  have hT : List.ofFn (fun i => (x i).val.val.toList)=List.ofFn (fun i => (y i).val.val.toList) :=
    congrArg Prod.snd he
  have h : x=y := funext (fun i => Subtype.ext (Subtype.ext
    (FreeMonoid.toList.injective (congrFun (List.ofFn_inj.mp hT) i))))
  exact congrArg (Sigma.mk X) h

def keyDebit (d : ℕ) := 1+d*(d+3)

def eqEntry (x y : Entry G w) : Work Bool :=
  let kx := key G w x
  let ky := key G w y
  let c := both (eqAtom kx.1 ky.1) (eqList eqWord kx.2 ky.2)
  ⟨c.value,c.steps+keyDebit (G.grammar.fan x.1)+keyDebit (G.grammar.fan y.1)⟩

theorem eqEntry_exact (x y : Entry G w) : (eqEntry G w x y).value=true ↔ x=y := by
  rw [←(key_inj G w).eq_iff]
  simp only [eqEntry,both,Bool.and_eq_true,eqAtom,decide_eq_true_eq,eqList_exact _ eqWord_spec,Prod.ext_iff]

def entryBudget (f n : ℕ) : ℕ := 3+f*(n+2)+2*keyDebit f

theorem eqEntry_steps (x y : Entry G w) (f : ℕ) (hf : ∀ Z,G.grammar.fan Z≤f) :
    (eqEntry G w x y).steps≤entryBudget f w.length := by
  have hk (a : List A) (ha : a∈(key G w x).2) : a.length≤w.length := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact inventory_length_le w ((x.2 i).val.property)
  have hQ := eqList_steps (T:=List A) eqWord (xs:=(key G w x).2) (ys:=(key G w y).2)
    (w.length+1) (fun p hp q _ => (eqWord_steps p q).trans (Nat.add_le_add_right (hk p hp) 1))
  change _≤1+(key G w x).2.length*(w.length+2) at hQ
  have hK : (key G w x).2.length≤f := by simp [key,hf]
  have hD {d : ℕ} (hd : d≤f) : keyDebit d≤keyDebit f :=
    Nat.add_le_add_left (Nat.mul_le_mul hd (Nat.add_le_add_right hd 3)) 1
  have hP := Nat.mul_le_mul_right (w.length+2) hK
  have hX := hD (hf x.1)
  have hY := hD (hf y.1)
  unfold eqEntry both eqAtom entryBudget
  change 1+(eqList eqWord (key G w x).2 (key G w y).2).steps+1+
    keyDebit (G.grammar.fan x.1)+keyDebit (G.grammar.fan y.1)≤_
  omega

def eqClause (x y : FiniteRuleChart.Rule (Entry G w)) : Work Bool :=
  both (eqEntry G w x.head y.head) (eqList (eqEntry G w) x.inputs y.inputs)

theorem eqClause_exact (x y : FiniteRuleChart.Rule (Entry G w)) : (eqClause G w x y).value=true ↔ x=y := by
  cases x
  cases y
  simp only [eqClause,both,Bool.and_eq_true,eqEntry_exact,eqList_exact _ (eqEntry_exact G w),FiniteRuleChart.Rule.mk.injEq]

theorem eqClause_steps (x y : FiniteRuleChart.Rule (Entry G w)) (R f : ℕ)
    (hx : x.inputs.length≤R) (hf : ∀ Z,G.grammar.fan Z≤f) :
    (eqClause G w x y).steps≤2+entryBudget f w.length+R*(entryBudget f w.length+1) := by
  have hb := eqEntry_steps G w x.head y.head f hf
  have hI := eqList_steps (eqEntry G w) (xs:=x.inputs) (ys:=y.inputs) (entryBudget f w.length)
    (fun a _ b _ => eqEntry_steps G w a b f hf)
  have hP := Nat.mul_le_mul_right (entryBudget f w.length+1) hx
  change _+_+1≤_
  omega

end P13.MCFG.QueryChart
