import P13.HomogeneousWidthChain
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A finite Ramsey witness supplies actual end cuts, safe
idempotent old colour and a positive altered colour. No literal
interval or test is changed while choosing the cuts. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

namespace ShorteningTape
variable {n : ℕ} (q : ShorteningTape p n)

private theorem lastD_mem_of_cons (a d : ℕ) (xs : List ℕ) :
    (a::xs).getLastD d ∈ a::xs := by
  induction xs generalizing a d with
  | nil => simp [List.getLastD_cons]
  | cons x xs ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem _ (ih x a)

structure SafeChain (t : PosWord A →ₙ* T) (C : Tests T) where
  i : ℕ
  j : ℕ
  lt : i<j
  fit : j≤n
  e : T
  f : T
  idem : e*e=e
  safe : e∈safeIdeal C
  oldType : extendTyping t (FreeMonoid.ofList
    (ParseChange.unchanged p (q.cut i) (q.cut j)).factor)=(e : WithOne T)
  chain : ShortChain p (q.cut i) (q.cut j) (2*(Fintype.card T).factorial+1)
  homogeneous : chain.homogeneous t e f

theorem safe_chain_of_many (t : PosWord A →ₙ* T) (C : Tests T)
    (hSafe : ∀ i (hi : i<n), ∃ e∈safeIdeal C, ((q.block i hi).colours t).1=(e : WithOne T))
    (hMany : homogeneousBudget ((Fintype.card T+1)^2)
      (2*(Fintype.card T).factorial+2)≤n+1) :
    Nonempty (q.SafeChain t C) := by
  classical
  letI : Fintype (WithOne T) := inferInstanceAs (Fintype (Option T))
  letI : Nonempty (WithOne T×WithOne T) := ⟨(1,1)⟩
  have hCard : Fintype.card (WithOne T×WithOne T)=(Fintype.card T+1)^2 := by
    rw [Fintype.card_prod,pow_two]
    change Fintype.card (Option T)*Fintype.card (Option T)=_
    rw [Fintype.card_option]
  let m := (Fintype.card T).factorial
  have hm : 0<m := Nat.factorial_pos _
  obtain ⟨c,ys,hLen,hSub,hPairs⟩ :=
    ordered_homogeneous (fun i j => q.walk t i (j-i)) (List.range (n+1)) (2*m+2)
      (by rwa [List.length_range,hCard])
  have hOrder := List.pairwise_lt_range.sublist hSub
  have hFit (i : ℕ) (hi : i∈ys) : i≤n := by
    have h := List.mem_range.mp (hSub.subset hi)
    omega
  cases ys with
  | nil => simp [m] at hLen
  | cons i tail =>
    have hL : tail.length=2*m+1 := by simp only [List.length_cons] at hLen; omega
    have hi := hFit i List.mem_cons_self
    have hMem (j : ℕ) (hj : j∈tail) : j≤n := hFit j (List.mem_cons_of_mem _ hj)
    have hCj := (List.pairwise_cons.mp hPairs).1
    have hOrd := (List.pairwise_cons.mp hOrder).1
    let j := tail.getLastD i
    have hjM : j∈tail := by
      cases tail with
      | nil => simp only [List.length_nil] at hL; omega
      | cons u us => exact lastD_mem_of_cons u i us
    have hj := hMem j hjM
    have hij := hOrd j hjM
    have hc := hCj j hjM
    obtain ⟨e,he,hce⟩ := q.walk_before_safe t C hSafe hij hj
    obtain ⟨b,hb⟩ := q.block_for_interval t hij hj
    have hbEq : b.colours t=c := hb.trans hc
    let u := b.edit.positiveFactor b.pos b.fit
    let f := t u
    have hcf : c.2=(f : WithOne T) := (congrArg Prod.snd hbEq).symm.trans
      (extendTyping_pos t u)
    have hce' : c.1=(e : WithOne T) := (congrArg Prod.fst hc).symm.trans hce
    have hColours : c=((e : WithOne T),(f : WithOne T)) := Prod.ext hce' hcf
    have hId : c*c=c := by
      cases tail with
      | nil => simp only [List.length_nil] at hL; omega
      | cons j' after =>
        cases after with
        | nil => simp only [List.length_cons,List.length_nil] at hL; omega
        | cons k' after =>
          have h1 := hCj j' List.mem_cons_self
          have h2 := hCj k' (List.mem_cons_of_mem _ List.mem_cons_self)
          have h3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hPairs).2).1 k' List.mem_cons_self
          have hLt1 := hOrd j' List.mem_cons_self
          have hLt2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hOrder).2).1 k' List.mem_cons_self
          have hEq := q.walk_splits t hLt1.le hLt2.le
          rw [h1,h2,h3] at hEq
          exact hEq.symm
    have hE : e*e=e := WithOne.coe_inj.mp (by
      simpa only [hColours,Prod.mul_def,WithOne.coe_mul] using congrArg Prod.fst hId)
    obtain ⟨chain,ht⟩ := q.extract_chain t e f i tail hi hMem hOrder
      (hPairs.imp (fun h => h.trans hColours))
    have hOld : extendTyping t (FreeMonoid.ofList
        (ParseChange.unchanged p (q.cut i) (q.cut j)).factor)=(e : WithOne T) :=
      (congrArg Prod.fst hbEq).trans hce'
    have cast_homogeneous {a b' : ℕ} (h : a=b') (w : ShortChain p (q.cut i) (q.cut j) a) :
        ((h ▸ w : ShortChain p (q.cut i) (q.cut j) b').homogeneous t e f) ↔ w.homogeneous t e f := by
      cases h
      rfl
    exact ⟨⟨i,j,hij,hj,e,f,hE,he,hOld,hL ▸ chain,(cast_homogeneous hL chain).mpr ht⟩⟩

end ShorteningTape
end P13.OneHole
