import P13.AppendixLinearGrammarSound
import P13.OriginalRuleUseTools

/-! Exact derivations for each of the three nonterminal families. -/
namespace P13.AppendixLinear
open P11.FixedTyping P13.OriginalThickness
variable {A : Type*} [DecidableEq A] (a d : A) (q k : ℕ)

omit [DecidableEq A] in
theorem wrap_parse {G : GeneralCFG (NT q k) A} {X Y : NT q k} {b : A} {w : List A}
    (r : (X,[Sum.inl b,Sum.inr Y,Sum.inl b])∈G.rules) (h : G.Parse [Sum.inr Y] w) :
    G.Parse [Sum.inr X] (b::(w++[b])) :=
  parse_singleton r (.letter (h.append (.letter .nil)))

theorem produceC (t : ℕ) (h : t≤k) :
    (linearGrammar a d q k).Parse [.inr (cLabel ⟨t,Nat.lt_succ_of_le h⟩)] (List.replicate (2^t) a) := by
  induction t with
  | zero =>
    exact parse_singleton (legal_row a d (.inr (.inr (.inr (.inr (.inl ())))))) (.letter .nil)
  | succ t ih =>
    let j : Fin k := ⟨t,h⟩
    have hR := legal_row a d (q:=q) (k:=k) (.inr (.inr (.inr (.inr (.inr j)))))
    have hp := ih (Nat.le_of_succ_le h)
    have hY := parse_singleton hR (hp.append hp)
    simpa only [←List.replicate_add,pow_succ,Nat.mul_two] using hY

theorem produceH (j : ℕ) (h : j≤q) :
    (linearGrammar a d q k).Parse [.inr (hLabel ⟨j,Nat.lt_succ_of_le h⟩)]
      (List.replicate (2^k+2*j) a) := by
  induction j with
  | zero =>
    change (linearGrammar a d q k).Parse [.inr (hLabel ⟨0,Nat.lt_succ_of_le h⟩)] (List.replicate (2^k) a)
    exact parse_singleton (legal_row a d (.inr (.inr (.inl ())))) (produceC a d q k k le_rfl)
  | succ j ih =>
    let j' : Fin q := ⟨j,h⟩
    have hr := legal_row a d (q:=q) (k:=k) (.inr (.inr (.inr (.inl j'))))
    have hp := wrap_parse q k hr (ih (Nat.le_of_succ_le h))
    rw [rep_wrap] at hp
    exact hp

theorem produceA (j : ℕ) (h : j≤q) (i : ℕ) (hi : i≤j) :
    (linearGrammar a d q k).Parse [.inr (aLabel ⟨j,Nat.lt_succ_of_le h⟩)]
      (targetWord a d (2^k) j i) := by
  induction j generalizing i with
  | zero =>
    have hi' : i=0 := Nat.eq_zero_of_le_zero hi
    subst i
    have hp := wrap_parse q k
      (legal_row a d (q:=q) (k:=k) (.inl ⟨0,Nat.lt_succ_of_le h⟩)) (produceH a d q k 0 h)
    simpa [targetWord] using hp
  | succ j ih =>
    cases i with
    | zero =>
      have hp := wrap_parse q k
        (legal_row a d (q:=q) (k:=k) (.inl ⟨j+1,Nat.lt_succ_of_le h⟩))
        (produceH a d q k (j+1) h)
      simpa [targetWord] using hp
    | succ i =>
      let j' : Fin q := ⟨j,h⟩
      have hr := legal_row a d (q:=q) (k:=k) (.inr (.inl j'))
      have hp := wrap_parse q k hr (ih (Nat.le_of_succ_le h) i (Nat.le_of_succ_le_succ hi))
      simpa only [target_wrap] using hp

theorem linear_grammar_exact : (linearGrammar a d q k).lang=family a d (2^k) q := by
  apply Set.Subset.antisymm (grammar_language_subset a d q k)
  rintro w ⟨i,hi,rfl⟩
  exact ⟨aLabel (top q),Finset.mem_singleton_self _,_,produceA a d q k q le_rfl i hi,rfl⟩

theorem linear_all_productive (X : NT q k) :
    ∃ w,(linearGrammar a d q k).Parse [.inr X] w := by
  rcases X with (X|(X|X))
  · exact ⟨_,produceA a d q k X.val (Nat.le_of_lt_succ X.isLt) 0 (Nat.zero_le _)⟩
  · exact ⟨_,produceH a d q k X.val (Nat.le_of_lt_succ X.isLt)⟩
  · exact ⟨_,produceC a d q k X.val (Nat.le_of_lt_succ X.isLt)⟩

end P13.AppendixLinear
