import P13.LowerFiveSource
import P13.LowerFiveCodeTypes
import P13.Observation

/-! A fixed arbitrary exposed test selects exactly the full source
tree. The pads come from the independent test's multipliers, not
from the substitution typing. This file does not assume that the
remaining physical exchange has already been proved. -/
namespace P13.Lower
open P11.FixedTyping P13.Observation FreeMonoid SourceParser

variable {A S : Type*} [Semigroup S]

structure TestCode (t : PosWord A →ₙ* S) (C : Tests S) where
  a : Word A
  b : Word A
  xi : Word A
  left : Word A
  right : Word A
  e : S
  k : S
  test : Set S
  test_mem : test∈C
  length_eq : a.length=b.length
  base_pos : 0<a.length
  distinct : a≠b
  pad_bound : left.length+right.length<xi.length*a.length
  val_a : extendTyping t a=(e : WithOne S)
  val_b : extendTyping t b=(e : WithOne S)
  val_xi : extendTyping t xi=(k : WithOne S)
  idem : e*e=e
  below : ProperBelow e k
  yes : passes test (extendTyping t left) (extendTyping t right) e
  no : ¬passes test (extendTyping t left) (extendTyping t right) k

private theorem names_withOne (t : PosWord A →ₙ* S) (onto : Function.Surjective t) :
    Function.Surjective (extendTyping t) := by
  intro p
  induction p using WithOne.recOneCoe with
  | one => exact ⟨1,map_one _⟩
  | coe p =>
    obtain ⟨a,ha⟩ := onto p
    exact ⟨a.val,(extendTyping_pos t a).trans (congrArg _ ha)⟩

private theorem idem_pow {e : WithOne S} (he : e*e=e) {j : ℕ} (hj : 0<j) : e^j=e := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  induction i with
  | zero => exact pow_one _
  | succ i ih => rw [pow_succ,ih (Nat.succ_pos _),he]

theorem testCode_exists (t : PosWord A →ₙ* S) (onto : Function.Surjective t)
    (C : Tests S) (notF : ¬RestrictedFibreCondition C t) : Nonempty (TestCode t C) := by
  classical
  unfold RestrictedFibreCondition at notF
  push_neg at notF
  obtain ⟨e,hExp,hComm⟩ := notF
  obtain ⟨he,k,hk,test,hTest,l,r,hY,hN⟩ := hExp
  unfold CommFibre at hComm
  push_neg at hComm
  obtain ⟨x,y,hx,hy,hne⟩ := hComm
  obtain ⟨P,hP⟩ := names_withOne t onto l
  obtain ⟨Q,hQ⟩ := names_withOne t onto r
  obtain ⟨b,hb⟩ := onto k
  let a₁ := x.val*y.val
  let a₂ := y.val*x.val
  let j := P.length+Q.length+1
  let xi := b.val^j
  have hj : 0<j := by dsimp only [j]; omega
  have ha : 0<a₁.length := by
    have h := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr x.property)
    rw [show a₁.length=x.val.length+y.val.length from FreeMonoid.length_mul _ _]
    omega
  have hbpos : 0<b.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr b.property)
  have hPad : P.length+Q.length<xi.length*a₁.length := by
    have hl : j≤xi.length := by
      change j≤(b.val^j).length
      rw [P11.FixedTyping.LowerCodeWords.len_pow]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right j hbpos
    exact (Nat.lt_succ_self _).trans_le (hl.trans (by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left xi.length ha)))
  refine ⟨⟨a₁,a₂,xi,P,Q,e,k,test,hTest,?_,ha,hne,hPad,?_,?_,?_,he,hk,?_,?_⟩⟩
  · simp only [a₁,a₂,length_mul,Nat.add_comm]
  · rw [show a₁=x.val*y.val from rfl,map_mul,extendTyping_pos,extendTyping_pos,hx,hy,←WithOne.coe_mul,he]
  · rw [show a₂=y.val*x.val from rfl,map_mul,extendTyping_pos,extendTyping_pos,hx,hy,←WithOne.coe_mul,he]
  · rw [show xi=b.val^j from rfl,map_pow,extendTyping_pos,hb]
    exact idem_pow (by rw [←WithOne.coe_mul,hk.1]) hj
  · rwa [hP,hQ]
  · rwa [hP,hQ]

namespace TestCode
variable {t : PosWord A →ₙ* S} {C : Tests S} (c : TestCode t C)

def padded (w : List Source) : Word A := c.left*encode c.a c.b c.xi w*c.right

def target (n : ℕ) : Set (Word A) := {w | ∃ x, SrcWord n x ∧ c.padded x=w}

def exceptional (n : ℕ) : Word A := c.padded (fullWord n)

theorem value (w : List Source) (hne : w≠[]) :
    extendTyping t (encode c.a c.b c.xi w)=(if .reduced∈w then (c.k : WithOne S) else c.e) := by
  have hXi : 0<c.xi.length := by
    by_contra! h
    have hc := c.pad_bound
    rw [Nat.eq_zero_of_le_zero h,Nat.zero_mul] at hc
    exact (Nat.not_lt_zero _) hc
  have hE : (c.e : WithOne S)*(c.e : WithOne S)=c.e := by rw [←WithOne.coe_mul,c.idem]
  have hK : (c.k : WithOne S)*(c.k : WithOne S)=c.k := by rw [←WithOne.coe_mul,c.below.1]
  have hL : (c.e : WithOne S)*(c.k : WithOne S)=c.k := by rw [←WithOne.coe_mul,c.below.2.2.1]
  have hR : (c.k : WithOne S)*(c.e : WithOne S)=c.k := by rw [←WithOne.coe_mul,c.below.2.2.2]
  have h := encode_value (extendTyping t)
    (code_value (extendTyping t) c.val_a c.val_b c.val_xi hE hK hL hR c.base_pos hXi) hE hK hL hR w
  simpa only [if_neg hne] using h

theorem passing_unique {n : ℕ} {w : Word A} (hw : w∈c.target n) :
    extendTyping t w∈(fun z : S => (z : WithOne S)) '' c.test ↔ w=c.exceptional n := by
  obtain ⟨x,hx,rfl⟩ := hw
  have hxV := c.value x hx.nonempty
  constructor
  · intro hs
    have hNo : .reduced∉x := by
      intro hm
      apply c.no
      simpa only [padded,map_mul,hxV,if_pos hm] using hs
    exact congrArg c.padded ((no_reduced_iff hx).mp hNo)
  · intro he
    rw [he]
    have hV := c.value (fullWord n) (fullWord_mem n).nonempty
    simpa only [exceptional,padded,map_mul,hV,if_neg (fullWord_no_reduced n)] using c.yes

theorem exceptional_length (n : ℕ) :
    (c.exceptional n).length=c.left.length+(3*2^n-2)*width c.a c.xi+c.right.length := by
  simp only [exceptional,padded,length_mul,encode_length c.length_eq,fullWord_length]

theorem passing_exponential (n : ℕ) :
    ∃ w∈c.target n, extendTyping t w∈(fun z : S => (z : WithOne S)) '' c.test ∧
      ∀ v∈c.target n, extendTyping t v∈(fun z : S => (z : WithOne S)) '' c.test → 2^n≤v.length := by
  have hw : c.exceptional n∈c.target n := ⟨fullWord n,fullWord_mem n,rfl⟩
  refine ⟨_,hw,(c.passing_unique hw).mpr rfl,?_⟩
  intro v hv hV
  rw [(c.passing_unique hv).mp hV,c.exceptional_length]
  have hW : 1≤width c.a c.xi := Nat.mul_pos (by simp [width]) c.base_pos
  have hPow : 1≤2^n := Nat.pow_pos (by decide)
  have hh := Nat.mul_le_mul_left (3*2^n-2) hW
  rw [Nat.mul_one] at hh
  omega

end TestCode
end P13.Lower
