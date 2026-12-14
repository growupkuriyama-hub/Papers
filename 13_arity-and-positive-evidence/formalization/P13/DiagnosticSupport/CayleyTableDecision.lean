import P13.DiagnosticSupport.CayleyTableTests
import P11.SemigroupLevelBoundary

/-! Proposition 6.2: the tabular condition can be decided without a
minimal-ideal, reachability, or whole-word-equality oracle. -/
namespace P11.FixedTyping.Cayley

open WordWork
variable {A S : Type*} [Semigroup S]

def tableProduct : List S → Work (WithOne S)
  | [] => ⟨1,1⟩
  | p :: ps =>
    let t := tableProduct ps
    ⟨(p : WithOne S)*t.value,t.steps+3⟩

theorem tableProduct_steps (nodes : List S) : (tableProduct nodes).steps = 1+3*nodes.length := by
  induction nodes with
  | nil => rfl
  | cons p ps ih => simp only [tableProduct,ih,List.length_cons,Nat.mul_succ]; omega

private theorem mul_old_left (K : MinimalIdeal S) {x : S} (h : x ∈ K.carrier) (q : WithOne S) :
    ∃ y ∈ K.carrier, q*(x : WithOne S) = (y : WithOne S) := by
  induction q using WithOne.recOneCoe with
  | one => exact ⟨x,h,one_mul _⟩
  | coe q => exact ⟨q*x,K.mul_mem_left h,(WithOne.coe_mul _ _).symm⟩

private theorem mul_old_right (K : MinimalIdeal S) {x : S} (h : x ∈ K.carrier) (q : WithOne S) :
    ∃ y ∈ K.carrier, (x : WithOne S)*q = (y : WithOne S) := by
  induction q using WithOne.recOneCoe with
  | one => exact ⟨x,h,mul_one _⟩
  | coe q => exact ⟨x*q,K.mul_mem_right h,(WithOne.coe_mul _ _).symm⟩

theorem tableProduct_in_minimal (K : MinimalIdeal S) (nodes : List S)
    (h : ∃ p ∈ nodes, p ∈ K.carrier) :
    ∃ k ∈ K.carrier, (tableProduct nodes).value = (k : WithOne S) := by
  induction nodes with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨t,ht,hK⟩ := h
    rcases List.mem_cons.mp ht with he | he
    · subst t
      exact mul_old_right K hK (tableProduct ps).value
    · obtain ⟨k,hk,he⟩ := ih ⟨t,he,hK⟩
      simp only [tableProduct,he]
      exact mul_old_left K hk p

variable [DecidableEq S]
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def belongsToPrincipal (Q : List (WithOne S)) (k : WithOne S) (e : S) : Work Bool :=
  WordWork.any (fun p => WordWork.any
    (fun q => ⟨decide (p*k*q = (e : WithOne S)),4⟩) Q) Q

theorem belongsToPrincipal_spec (K : MinimalIdeal S) (nodes : List S)
    (hnodes : ∀ p : S, p ∈ nodes) {k : S} (hk : k ∈ K.carrier) (e : S) :
    (belongsToPrincipal (vertices nodes) k e).value = true ↔ e ∈ K.carrier := by
  rw [belongsToPrincipal,any_spec]
  simp only [any_spec,decide_eq_true_eq]
  constructor
  · rintro ⟨p,_,q,_,hpq⟩
    obtain ⟨z,hz,he⟩ := mul_old_left K hk p
    obtain ⟨y,hy,hy'⟩ := mul_old_right K hz q
    rw [he,hy'] at hpq
    exact Option.some.inj hpq ▸ hy
  · intro he
    obtain ⟨p,q,h⟩ := K.mem_principal k he
    exact ⟨p,vertices_complete nodes hnodes p,q,vertices_complete nodes hnodes q,h.symm⟩

theorem belongsToPrincipal_steps (Q : List (WithOne S)) (k : WithOne S) (e : S) :
    (belongsToPrincipal Q k e).steps ≤ 1+Q.length*(2+5*Q.length) := by
  unfold belongsToPrincipal
  let row (p : WithOne S) := WordWork.any (fun q => ⟨decide (p*k*q = (e : WithOne S)),4⟩) Q
  have hr (p : WithOne S) : (row p).steps ≤ 1+Q.length*5 :=
    any_steps _ Q 4 (fun _ _ => le_rfl)
  have h := any_steps row Q (1+Q.length*5) (fun p _ => hr p)
  have he : 1+Q.length*(1+Q.length*5+1) = 1+Q.length*(2+5*Q.length) := by ring
  exact h.trans_eq he

variable [DecidableEq A]

def scanType (f : A → S) (nodes : List S) (L : List A) (Q : List (WithOne S))
    (U : Table (WithOne S) A) (k : WithOne S) (e : S) : Work Bool :=
  if e*e = e then
    (belongsToPrincipal Q k e).thenDo fun inside =>
      if inside then Work.ret true else
        (suffixes f nodes L e).thenDo (checkAlong f nodes L e U)
  else ⟨true,3⟩

def scanBudget (n a : ℕ) : ℕ :=
  let q := n+1
  7+q*(2+5*q)+pathBudget q a (n-1)+localBudget n a

theorem scanType_steps (f : A → S) (nodes : List S) (L : List A)
    (hnodes : ∀ p : S, p ∈ nodes) (k : WithOne S) (e : S) :
    (scanType f nodes L (vertices nodes) (prefixes f nodes L).value k e).steps ≤
      scanBudget nodes.length L.length := by
  have hi := belongsToPrincipal_steps (vertices nodes) k e
  rw [vertices_length] at hi
  have hs := suffixes_steps f nodes L e
  have hc := checkAlong_steps f nodes L e hnodes
  by_cases he : e*e=e
  · unfold scanType
    rw [if_pos he]
    cases h : (belongsToPrincipal (vertices nodes) k e).value <;>
      simp only [Work.thenDo,h,Bool.false_eq_true,if_false,if_true,Work.ret,scanBudget] <;> omega
  · simp only [scanType,if_neg he,scanBudget]
    omega

/-- Charge preparation of vertex lists, lengths, and outer bookkeeping
by a separate polynomial allowance. The remaining work is composed
from materialized path tables and metered comparisons. -/
def tableDecision (f : A → S) (nodes : List S) (L : List A) : Work Bool :=
  let Q := vertices nodes
  let h := (tableProduct nodes).thenDo fun k =>
    (prefixes f nodes L).thenDo fun U =>
      WordWork.all (scanType f nodes L Q U k) nodes
  ⟨h.value,h.steps+30*(nodes.length+1)^2+4*(L.length+1)⟩

def tableBudget (n a : ℕ) : ℕ :=
  let q := n+1
  10+3*n+q*(pathBudget q a n+2*q+5)+n*(scanBudget n a+1)+30*q^2+4*(a+1)

theorem tableDecision_steps (f : A → S) (nodes : List S) (L : List A)
    (hnodes : ∀ p : S, p ∈ nodes) :
    (tableDecision f nodes L).steps ≤ tableBudget nodes.length L.length := by
  have hp := prefixes_steps f nodes L
  have h := all_steps _ nodes _ (fun e _ =>
    scanType_steps f nodes L hnodes (tableProduct nodes).value e)
  dsimp only [tableDecision,tableBudget,Work.thenDo]
  rw [tableProduct_steps]
  omega

theorem tableDecision_spec [Fintype S] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (nodes : List S) (hN : nodes.Nodup) (hnodes : ∀ p : S, p ∈ nodes)
    (L : List A) (hL : ∀ a, a ∈ L) :
    (tableDecision (fun a => s (letter a)) nodes L).value = true ↔ FibreCondition K s := by
  let f := fun a => s (letter a)
  obtain ⟨z,hz⟩ := K.nonempty
  obtain ⟨k,hk,hprod⟩ := tableProduct_in_minimal K nodes ⟨z,hnodes z,hz⟩
  simp only [tableDecision,Work.thenDo,hprod,all_spec]
  have each (e : S) :
      (scanType f nodes L (vertices nodes) (prefixes f nodes L).value k e).value = true ↔
        (e*e=e → e ∉ K.carrier → CommFibre s e) := by
    unfold scanType
    by_cases he : e*e=e
    · rw [if_pos he]
      have hi := belongsToPrincipal_spec K nodes hnodes hk e
      cases h : (belongsToPrincipal (vertices nodes) k e).value with
      | true => simp [Work.thenDo,h,Work.ret,he,hi.mp h]
      | false =>
        have hout : e ∉ K.carrier := by
          intro h'; have hf := hi.mpr h'; rw [h] at hf; contradiction
        simp only [Work.thenDo,h,Bool.false_eq_true,if_false,he,hout,true_implies,not_false_eq_true]
        exact checkAlong_spec s onto nodes hN hnodes L hL e
    · simp [he]
  constructor
  · intro h e
    exact (each e).mp (h e (hnodes e))
  · intro h e _
    exact (each e).mpr (h e)

/-- The checked worst-case bound is a polynomial in table dimensions.
This states a uniform monomial bound as well as the loop-by-loop one. -/
theorem tableBudget_polynomial (n a : ℕ) : tableBudget n a ≤ 200*(n+a+2)^5 := by
  let b := n+a+2
  have hN : n ≤ b := by dsimp [b]; omega
  have hQ : n+1 ≤ b := by dsimp [b]; omega
  have hA : a ≤ b := by dsimp [b]; omega
  have hA' : a+1 ≤ b := by dsimp [b]; omega
  have hpos : 1 ≤ b := by dsimp [b]; omega
  have hsmall : n-1 ≤ n := Nat.sub_le _ _
  unfold tableBudget scanBudget localBudget pathBudget
  dsimp only
  have hmono : 1+3*(n+1)+n*(2+(n+1)*((a+1)*(2*(n+1)+5)+3)) ≤
      1+3*b+b*(2+b*(b*(2*b+5)+3)) := by gcongr
  have hmono' : 1+3*(n+1)+(n-1)*(2+(n+1)*((a+1)*(2*(n+1)+5)+3)) ≤
      1+3*b+b*(2+b*(b*(2*b+5)+3)) := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsmall) _).trans hmono
  calc
    _ ≤ 10+3*b+b*((1+3*b+b*(2+b*(b*(2*b+5)+3)))+2*b+5)+
      b*((7+b*(2+5*b)+(1+3*b+b*(2+b*(b*(2*b+5)+3)))+
        (2*b+10+b*(4*b+7*b+15+1)+b*(2+b*(4*b+7*b+15+1))))+1)+
      30*b^2+4*b := by gcongr
    _ = 4*b^5+21*b^4+38*b^3+64*b^2+32*b+10 := by ring
    _ ≤ 200*b^5 := by
      have h1 : 1 ≤ b^5 := Nat.one_le_pow _ _ hpos
      have h2 : b ≤ b^5 := by simpa only [pow_one] using Nat.pow_le_pow_right hpos (show 1≤5 by decide)
      have h3 : b^2 ≤ b^5 := Nat.pow_le_pow_right hpos (by decide)
      have h4 : b^3 ≤ b^5 := Nat.pow_le_pow_right hpos (by decide)
      have h5 : b^4 ≤ b^5 := Nat.pow_le_pow_right hpos (by decide)
      omega

/-- The executable input consists just of the multiplication operation,
its finite element list, and the images of an explicit list of letters. -/
theorem tableDecision_letter_input [Fintype S] (K : MinimalIdeal S)
    (f : A → S) (fallback : S) (onto : Function.Surjective (typingOfLetters f fallback))
    (nodes : List S) (hN : nodes.Nodup) (hnodes : ∀ p : S, p ∈ nodes)
    (L : List A) (hL : ∀ a, a ∈ L) :
    (tableDecision f nodes L).value = true ↔ FibreCondition K (typingOfLetters f fallback) := by
  simpa only [typingOfLetters_letter] using
    tableDecision_spec K (typingOfLetters f fallback) onto nodes hN hnodes L hL

theorem tableDecision_polynomial (f : A → S) (nodes : List S) (L : List A)
    (hnodes : ∀ p : S, p ∈ nodes) :
    (tableDecision f nodes L).steps ≤ 200*(nodes.length+L.length+2)^5 :=
  (tableDecision_steps f nodes L hnodes).trans (tableBudget_polynomial _ _)

end P11.FixedTyping.Cayley
