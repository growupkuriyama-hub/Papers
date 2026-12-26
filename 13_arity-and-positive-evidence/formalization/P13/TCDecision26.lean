import P13.DiagnosticSupport.CayleyTableDecision
import P13.TransientWords

/-! Section 2.3. The root criterion is stated for a shortest positive
representative. The metered decision uses the existing finite Cayley
table algorithm, which tests commutation without extracting roots. -/
namespace P13.EditionDec26
open P11.FixedTyping P11.FixedTyping.Cayley P11.FixedTyping.DirectWordRec
open P13.OneHole P13.Collect

variable {A S : Type*} [Semigroup S]

theorem shortest_in_fibre [Fintype S] (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (e : S) :
    ∃ w : PosWord A, s w=e ∧ w.val.length ≤ Fintype.card S ∧
      ∀ y : PosWord A, s y=e → w.val.length ≤ y.val.length := by
  classical
  obtain ⟨l,hl,hb⟩ := exists_prefix (fun a => s (letter a)) (e : WithOne S) (run_onto s onto e)
  rw [run_eq,one_mul,tableTyping_eq_extend] at hl
  have hp : FreeMonoid.ofList l ≠ 1 := by
    intro eq
    rw [eq,map_one] at hl
    exact WithOne.one_ne_coe hl
  let x : PosWord A := ⟨FreeMonoid.ofList l,hp⟩
  have hx : s x=e := by
    change extendTyping s x.val = (e : WithOne S) at hl
    rw [extendTyping_pos] at hl
    exact Option.some.inj hl
  have H : ∃ n : ℕ, ∃ w : PosWord A, s w=e ∧ w.val.length=n := ⟨_,x,hx,rfl⟩
  obtain ⟨w,hw,he⟩ := Nat.find_spec H
  have least (y : PosWord A) (hy : s y=e) : w.val.length ≤ y.val.length :=
    he.trans_le (Nat.find_min' H ⟨y,hy,rfl⟩)
  exact ⟨w,hw,(least x hx).trans hb,least⟩

/-- A positive generator of the centralizer is primitive, and
the fibre commutes exactly when it lies in its positive powers. -/
theorem root_test (s : PosWord A →ₙ* S) (x : PosWord A) :
    ∃ z : Word A, z≠1 ∧ z.length≤x.val.length ∧
      (∀ y : Word A, ∀ k : ℕ, z=y^k → y.length≥z.length) ∧
      (∃ n : ℕ, 0<n ∧ x.val=z^n) ∧
      (CommFibre s (s x) ↔ ∀ y : PosWord A, s y=s x → ∃ m : ℕ, 0<m ∧ y.val=z^m) := by
  obtain ⟨z,hz,hc⟩ := exists_centralizer_root x.val x.property
  have powers (y : PosWord A) (hy : y.val*x.val=x.val*y.val) :
      ∃ m : ℕ, 0<m ∧ y.val=z^m := by
    obtain ⟨m,hm⟩ := (hc y.val).mp hy
    exact ⟨m,Nat.pos_of_ne_zero (fun h => y.property (by rw [hm,h,pow_zero])),hm⟩
  have lower (y : Word A) (hy : y≠1) (h : y*x.val=x.val*y) : z.length≤y.length := by
    obtain ⟨m,hm,eq⟩ := powers ⟨y,hy⟩ h
    change y=z^m at eq
    rw [eq,length_word_pow]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right z.length hm
  refine ⟨z,hz,lower x.val x.property rfl,?_,powers x rfl,?_⟩
  · intro y k hk
    have ny : y≠1 := by intro h; apply hz; rw [hk,h,one_pow]
    apply lower y ny
    obtain ⟨n,_,hn⟩ := powers x rfl
    rw [hn,hk,←pow_mul,←pow_succ',←pow_succ]
  · constructor
    · intro comm y hy
      exact powers y (comm y x hy rfl)
    · intro h u v hu hv
      obtain ⟨m,_,hm⟩ := h u hu
      obtain ⟨n,_,hn⟩ := h v hv
      rw [hm,hn,←pow_add,←pow_add,Nat.add_comm]

theorem tc_table_test [Fintype S] [DecidableEq A] [DecidableEq S]
    (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (nodes : List S) (letters : List A) (hn : nodes.Nodup)
    (hs : ∀ x, x∈nodes) (ha : ∀ x, x∈letters) :
    let result := tableDecision (fun a => s (letter a)) nodes letters
    (result.value=true ↔ FibreCondition I s) ∧
      result.steps≤200*(nodes.length+letters.length+2)^5 :=
  ⟨tableDecision_spec I s onto nodes hn hs letters ha,
    tableDecision_polynomial _ nodes letters hs⟩

/-- The fibre statement restored in Section 2.4, with a shortest
representative as well as a common primitive root for each fibre. -/
theorem tc_iff_primitive [Fintype S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) :
    FibreCondition I s ↔ ∀ e : S, e*e=e → e∉I.carrier →
      ∃ (x : PosWord A) (z : Word A), s x=e ∧ x.val.length≤Fintype.card S ∧
        (∀ y : PosWord A, s y=e → x.val.length≤y.val.length) ∧
        z≠1 ∧ z.length≤x.val.length ∧
        (∀ y : Word A, ∀ k : ℕ, z=y^k → y.length≥z.length) ∧
        (∀ y : PosWord A, s y=e → ∃ m : ℕ, 0<m ∧ y.val=z^m) := by
  constructor
  · intro h e hi ht
    obtain ⟨x,hx,hb,hl⟩ := shortest_in_fibre s onto e
    obtain ⟨z,hz,hz',hp,_,he⟩ := root_test s x
    rw [hx] at he
    exact ⟨x,z,hx,hb,hl,hz,hz',hp,he.mp (h e hi ht)⟩
  · intro h e hi ht u v hu hv
    obtain ⟨_,z,_,_,_,_,_,_,hp⟩ := h e hi ht
    obtain ⟨m,_,hm⟩ := hp u hu
    obtain ⟨n,_,hn⟩ := hp v hv
    rw [hm,hn,←pow_add,←pow_add,Nat.add_comm]

end P13.EditionDec26
