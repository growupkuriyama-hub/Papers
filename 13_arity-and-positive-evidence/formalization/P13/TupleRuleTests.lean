import P13.TemplateEnumeration

/-! Execute the common-context test on the finite name/context
inventory for a specified good template. No assumption about a
target grammar is used by this test. -/
namespace P13.MCFG.TupleLearning.Candidates
open P11.FixedTyping P13.TupleContext

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

local instance : DecidableEq (PosWord A) :=
  inferInstanceAs (DecidableEq {w : Word A // w≠1})

variable (B : Finset (Word A)) (s : PosWord A →ₙ* S)
variable (reduce : Word A→Word A) (K : Finset (Word A))
variable {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}

def inputs : Finset ((j : Fin r)→Objects A f (src j)) :=
  (Finset.univ : Finset ((j : Fin r)→(↑(tuples B ((src j).val+1)) : Set (Objects A f (src j))))).image
    (fun xs j => (xs j).val)

theorem inputs_exact (ys : (j : Fin r)→Objects A f (src j)) :
    ys∈inputs B ↔ ∀ j i, (ys j i).val∈B := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    exact fun j => (tuple_exact B (q j).val).mp (q j).property
  · intro h
    let q (j : Fin r) : (↑(tuples B ((src j).val+1)) : Set (Objects A f (src j))) :=
      ⟨ys j,(tuple_exact B _).mpr (h j)⟩
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩

def checks (p : Operation A r src dst) (E : ContextCode (A:=A) (dst.val+1))
    (x : Objects A f dst) (ys : (j : Fin r)→Objects A f (src j)) : Bool :=
  decide (type s x=type s (p.val.eval ys) ∧
    reduce ((interpret E).fill x)∈K ∧ reduce ((interpret E).fill (p.val.eval ys))∈K)

def RuleNames := Objects A f dst × ((j : Fin r)→Objects A f (src j))

def namesTable (p : Operation A r src dst) : Finset (RuleNames (A:=A) (src:=src) (dst:=dst)) :=
  ((tuples B (dst.val+1)).product (inputs B (src:=src))).filter (fun v =>
    ∃ E∈contexts B (dst.val+1), checks s reduce K p E v.1 v.2=true)

theorem names_exact (p : Operation A r src dst) (x : Objects A f dst)
    (ys : (j : Fin r)→Objects A f (src j)) :
    (x,ys)∈namesTable B s reduce K p ↔
    (∀ i, (x i).val∈B) ∧ (∀ j i, (ys j i).val∈B) ∧
    type s x=type s (p.val.eval ys) ∧
      ∃ E : TupleContext A (dst.val+1),
        E.left∈B ∧ (∀ i, (E.gaps i).val∈B) ∧ E.right∈B ∧
          reduce (E.fill x)∈K ∧ reduce (E.fill (p.val.eval ys))∈K := by
  rw [namesTable,Finset.mem_filter]
  change ((x,ys)∈(tuples B (dst.val+1) ×ˢ inputs B (src:=src)) ∧
    (∃ E∈contexts B (dst.val+1), checks s reduce K p E x ys=true)) ↔ _
  rw [Finset.mem_product,tuple_exact,inputs_exact]
  constructor
  · rintro ⟨⟨hx,hy⟩,t,ht,hPass⟩
    obtain ⟨hTy,h₁,h₂⟩ := of_decide_eq_true hPass
    obtain ⟨hl,hg,hr⟩ := (context_exact B (interpret t)).mp ⟨t,ht,rfl⟩
    exact ⟨hx,hy,hTy,interpret t,hl,hg,hr,h₁,h₂⟩
  · rintro ⟨hx,hy,hTy,E,hl,hg,hr,h₁,h₂⟩
    obtain ⟨t,ht,he⟩ := (context_exact B E).mpr ⟨hl,hg,hr⟩
    exact ⟨⟨hx,hy⟩,t,ht,by unfold checks; rw [he]; exact decide_eq_true ⟨hTy,h₁,h₂⟩⟩

theorem inputs_count :
    (inputs B (src:=src)).card≤(B.card+1)^(f*r) := by
  have h : (inputs B (src:=src)).card≤
      Fintype.card ((j : Fin r)→(↑(tuples B ((src j).val+1)) : Set (Objects A f (src j)))) := by
    unfold inputs
    exact Finset.card_image_le.trans (by rw [Finset.card_univ])
  refine h.trans ?_
  rw [Fintype.card_pi,pow_mul]
  refine (Finset.prod_le_pow_card _ _ _ (fun i _ => ?_)).trans_eq (by rw [Finset.card_univ,Fintype.card_fin])
  change Fintype.card {x : Objects A f (src i) // x∈tuples B ((src i).val+1)} ≤ _
  rw [Fintype.card_coe]
  exact (tuple_count B _).trans
    ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (src i).isLt))

theorem names_count (p : Operation A r src dst) :
    (namesTable B s reduce K p).card≤(B.card+1)^(f*(r+1)) := by
  unfold namesTable
  refine (Finset.card_filter_le ..).trans ?_
  change ((tuples B (dst.val+1)) ×ˢ inputs B (src:=src)).card≤_
  rw [Finset.card_product,Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_comm]
  have hc : (tuples B (dst.val+1)).card≤(B.card+1)^f :=
    (tuple_count B _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) dst.isLt))
  exact Nat.mul_le_mul (inputs_count B) hc

end P13.MCFG.TupleLearning.Candidates
