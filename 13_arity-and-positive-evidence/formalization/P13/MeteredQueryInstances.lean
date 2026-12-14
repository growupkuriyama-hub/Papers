import P13.MeteredQueryEquality
import P13.MeteredQueryCache
import P13.MeteredDependentEnumeration

/-! Materialize every native query-rule instance from the supplied
finite piece inventory. Candidate tests use measured word spelling
and substring comparisons; no additional membership oracle is used. -/
namespace P13.MCFG.QueryChart
open P11.FixedTyping P13.Lower P13.MCFG.FanOne P13.FiniteRuleChart P11.WordWork
open scoped BigOperators
variable {A N : Type*} [DecidableEq A] [DecidableEq N]
variable (G : CountedMCFG A N) (w : Word A)
local instance : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def enumerateSaved (pieces : List (Piece w)) (d : ℕ) : Work (List (Saved w d)) :=
  P13.MeteredDependent.tupleList (fun _ : Fin d => pieces)

def enumerateChoice (r : RuleId G.grammar) (pieces : List (Piece w)) : Work (List (Choice G w r)) :=
  let pool (i : Fin r.2.rank) := enumerateSaved w pieces (G.grammar.fan (r.2.child i))
  let z := P13.MeteredDependent.tupleList (fun i => (pool i).value)
  ⟨z.value,1+(∑ i,(pool i).steps)+z.steps⟩

omit [DecidableEq N] in
theorem enumerateChoice_mem (r : RuleId G.grammar) (pieces : List (Piece w))
    (h : ∀ x : Piece w,x∈pieces) (xs : Choice G w r) :
    xs∈(enumerateChoice G w r pieces).value := by
  apply (P13.MeteredDependent.tupleList_mem _ _).mpr
  intro i
  exact (P13.MeteredDependent.tupleList_mem _ _).mpr (fun j => h (xs i j))

theorem enumerateSaved_length (pieces : List (Piece w)) (d : ℕ) :
    (enumerateSaved w pieces d).value.length=pieces.length^d := by
  rw [enumerateSaved,P13.MeteredDependent.tupleList_length]
  simp

omit [DecidableEq N] in
theorem enumerateChoice_len (r : RuleId G.grammar) (pieces : List (Piece w)) (B f : ℕ)
    (hB : pieces.length≤B) (hP : 1≤B) (hf : ∀ X,G.grammar.fan X≤f) :
    (enumerateChoice G w r pieces).value.length≤B^(f*r.2.rank) := by
  rw [enumerateChoice,pow_mul]
  refine P13.MeteredDependent.tupleList_len_le _ _ (fun i => ?_)
  rw [enumerateSaved_length]
  exact (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right hP (hf (r.2.child i)))

def enumerateCost (B f R : ℕ) :=
  1+R*P13.MeteredDependent.debit B f+P13.MeteredDependent.debit (B^f) R

theorem debit_mono (B : ℕ) {m n : ℕ} (h : m≤n) :
    P13.MeteredDependent.debit B m≤P13.MeteredDependent.debit B n := by
  unfold P13.MeteredDependent.debit
  exact Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right h 1))) 1)

omit [DecidableEq N] in
theorem enumerateChoice_charge (r : RuleId G.grammar) (pieces : List (Piece w)) (B f R : ℕ)
    (hB : pieces.length≤B) (hP : 1≤B) (hf : ∀ X,G.grammar.fan X≤f) (hr : r.2.rank≤R) :
    (enumerateChoice G w r pieces).steps≤enumerateCost B f R := by
  let pool (i : Fin r.2.rank) := enumerateSaved w pieces (G.grammar.fan (r.2.child i))
  have hC (i : Fin r.2.rank) : (pool i).steps≤P13.MeteredDependent.debit B f :=
    (P13.MeteredDependent.tupleList_steps _ _ (fun _ => hB)).trans (debit_mono B (hf _))
  have hL (i : Fin r.2.rank) : (pool i).value.length≤B^f := by
    change (enumerateSaved w pieces (G.grammar.fan (r.2.child i))).value.length≤_
    rw [enumerateSaved_length]
    exact (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right hP (hf _))
  have hS : (∑ i,(pool i).steps)≤R*P13.MeteredDependent.debit B f := by
    have h := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin r.2.rank))) => hC i)
    exact (h.trans_eq (by simp)).trans (Nat.mul_le_mul_right _ hr)
  have hT := (P13.MeteredDependent.tupleList_steps _ _ hL).trans (debit_mono (B^f) hr)
  exact Nat.add_le_add (Nat.add_le_add_left hS 1) hT

-- The conservative cache charge pays for spelling all head rows again
-- (even on refusal) and for looking up and storing every child coordinate.
def cacheDebit (r : RuleId G.grammar) : ℕ :=
  let ar := r.2.rank
  let d := G.grammar.fan r.1
  let m := (List.ofFn r.2.template.body).flatten.length
  let ks := (List.ofFn (fun i : Fin ar => G.grammar.fan (r.2.child i))).sum
  2+d+ar+ks*(ar+ks+3)+m*(w.length+ar+ks+6)

def cacheBudget (g n f R : ℕ) :=
  2+f+R+(R*f)*(R+R*f+3)+g*(n+R+R*f+6)

omit [DecidableEq A] [DecidableEq N] in
theorem cacheDebit_le (r : RuleId G.grammar) (g f R : ℕ)
    (hf : ∀ X,G.grammar.fan X≤f) (hR : r.2.rank≤R)
    (hL : (List.ofFn r.2.template.body).flatten.length≤g) :
    cacheDebit G w r≤cacheBudget g w.length f R := by
  let ar := r.2.rank
  let ks := (List.ofFn (fun i : Fin ar => G.grammar.fan (r.2.child i))).sum
  have hs : ks≤ar*f := by
    change (List.ofFn (fun i : Fin ar => G.grammar.fan (r.2.child i))).sum≤ar*f
    rw [List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin ar, f := Finset.sum_le_sum (fun i _ => hf (r.2.child i))
      _ = _ := by simp
  have hk : ks≤R*f := hs.trans (Nat.mul_le_mul_right _ hR)
  have h₁ : ks*(ar+ks+3)≤(R*f)*(R+R*f+3) :=
    Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.add_le_add hR hk) 3)
  have h₂ : (List.ofFn r.2.template.body).flatten.length*(w.length+ar+ks+6)≤g*(w.length+R+R*f+6) :=
    Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hR _) hk) _)
  unfold cacheDebit cacheBudget
  change 2+G.grammar.fan r.1+ar+ks*(ar+ks+3)+_≤_
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (hf r.1) 2) hR) h₁) h₂

def emitBatch (r : RuleId G.grammar) (inventory : List (Word A))
    (hi : ∀ u,u∈inventory ↔ u∈Substring.words w) :
    List (Choice G w r) → Work (List (FiniteRuleChart.Rule (Entry G w)))
  | [] => ⟨[],1⟩
  | x::xs =>
    let t := emitBatch r inventory hi xs
    let passed := candidateCheck G w r x inventory
    ⟨if h : passed.value=true then cachedInstance G w r x ((candidateCheck_exact G w r x inventory hi).mp h)::t.value else t.value,
      t.steps+passed.steps+cacheDebit G w r+2⟩

omit [DecidableEq N] in
theorem emitBatch_exact (r : RuleId G.grammar) (inventory : List (Word A))
    (hi : ∀ u,u∈inventory ↔ u∈Substring.words w) (xs : List (Choice G w r))
    (e : FiniteRuleChart.Rule (Entry G w)) :
    e∈(emitBatch G w r inventory hi xs).value ↔
      ∃ x∈xs,∃ h : CanStore G w r x,e=instanceRule G w r x h := by
  induction xs with
  | nil => simp [emitBatch]
  | cons x xs ih =>
    by_cases hx : (candidateCheck G w r x inventory).value=true
    · simp only [emitBatch,dif_pos hx,List.mem_cons,ih,cachedInstance_exact]
      let hC := (candidateCheck_exact G w r x inventory hi).mp hx
      constructor
      · intro h
        rcases h with h|⟨y,hy,hY,he⟩
        · exact ⟨x,.inl rfl,hC,h⟩
        · exact ⟨y,.inr hy,hY,he⟩
      · rintro ⟨y,rfl|hy,hyC,he⟩
        · exact .inl he
        · exact .inr ⟨y,hy,hyC,he⟩
    · simp only [emitBatch,dif_neg hx,List.mem_cons,ih]
      constructor
      · rintro ⟨y,hy,hY,he⟩
        exact ⟨y,.inr hy,hY,he⟩
      · rintro ⟨y,rfl|hy,hY,he⟩
        · exact (hx ((candidateCheck_exact G w r _ inventory hi).mpr hY)).elim
        · exact ⟨y,hy,hY,he⟩

omit [DecidableEq N] in
theorem emitBatch_bounds (r : RuleId G.grammar) (inventory : List (Word A))
    (hi : ∀ u,u∈inventory ↔ u∈Substring.words w) (xs : List (Choice G w r)) (B C : ℕ) (hc : cacheDebit G w r≤C)
    (hb : ∀ x∈xs,(candidateCheck G w r x inventory).steps≤B) :
    (emitBatch G w r inventory hi xs).steps≤1+xs.length*(B+C+2) ∧
      (emitBatch G w r inventory hi xs).value.length≤xs.length := by
  induction xs with
  | nil => simp [emitBatch]
  | cons x xs ih =>
    have h₁ := hb x List.mem_cons_self
    obtain ⟨h₂,h₃⟩ := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    by_cases hx : (candidateCheck G w r x inventory).value=true
    · simp only [emitBatch,dif_pos hx,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simp only [emitBatch,dif_neg hx,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

end P13.MCFG.QueryChart
