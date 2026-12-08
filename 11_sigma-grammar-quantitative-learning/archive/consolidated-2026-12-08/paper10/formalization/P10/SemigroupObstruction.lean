import P10.Semilattice
import P10.SequentialTower

namespace P10

-- A positive semigroup power; index zero denotes length one.
def positivePower {A : Type} [Mul A] (a : A) : Nat → A
  | 0 => a
  | n+1 => positivePower a n * a

theorem positivePower_mul {A : Type} [Semigroup A] (a : A) (i j : Nat) :
    positivePower a i * positivePower a j = positivePower a (i+j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    calc
      _ = (positivePower a i * positivePower a j) * a := (mul_assoc _ _ _).symm
      _ = positivePower a (i+j+1)*a := congrArg (fun w => w*a) ih
      _ = _ := by rw [show i+(j+1)+1=(i+j+1)+1 by omega]; rfl

theorem exists_idempotent_positive_power {A : Type} [Semigroup A] [Fintype A] (x : A) :
    ∃ i, positivePower x i * positivePower x i = positivePower x i := by
  classical
  let φ (i : Fin (Fintype.card A+1)) := positivePower x i.val
  have hni : ¬ Function.Injective φ := by
    intro h
    have hh := Fintype.card_le_of_injective φ h
    rw [Fintype.card_fin] at hh
    omega
  have hcol : ∃ a b : Fin (Fintype.card A+1), a < b ∧ φ a = φ b := by
    have h' := hni
    unfold Function.Injective at h'
    push_neg at h'
    obtain ⟨a,b,he,hne⟩ := h'
    rcases lt_trichotomy a b with h | h | h
    · exact ⟨a,b,h,he⟩
    · exact False.elim (hne h)
    · exact ⟨b,a,h,he.symm⟩
  obtain ⟨a,b,hab,he⟩ := hcol
  let d := b.val-a.val
  have hpos : 1 ≤ d := by have : a.val < b.val := hab; omega
  have he' : positivePower x (a.val+d) = positivePower x a.val := by
    have hv : a.val+d=b.val := by have := Nat.le_of_lt (show a.val < b.val from hab); omega
    exact hv.symm ▸ he.symm
  have hp (k : Nat) : positivePower x (a.val+k+d) = positivePower x (a.val+k) := by
    induction k with
    | zero => exact he'
    | succ k ih =>
      rw [show a.val+(k+1)+d = (a.val+k+d)+1 by omega,positivePower,ih]
      rfl
  have hper (m : Nat) (hm : a.val ≤ m) :
      positivePower x (m+d) = positivePower x m := by
    convert hp (m-a.val) using 2 <;> omega
  let m := (a.val+1)*d-1
  have hz : a.val ≤ m := by
    have hh := Nat.mul_le_mul_left (a.val+1) hpos
    simp only [Nat.mul_one] at hh
    omega
  have hcycle (k : Nat) : positivePower x (m+k*d) = positivePower x m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,hper _ (hz.trans (Nat.le_add_right _ _)),ih]
  refine ⟨m,?_⟩
  rw [positivePower_mul]
  have hm : m+1 = (a.val+1)*d := by
    have := Nat.mul_pos (by omega : 0 < a.val+1) (by omega : 0 < d)
    omega
  rw [Nat.add_assoc,hm,hcycle]

def TwoSidedIdeal {A : Type} [Mul A] (K : Set A) : Prop :=
  (∀ x y, y ∈ K → x*y ∈ K) ∧ (∀ x y, x ∈ K → x*y ∈ K)

theorem two_idempotents_from_external {A : Type} [Semigroup A] [Fintype A]
    (K : Set A) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (e : A) (hei : e*e=e) (he : e ∉ K) :
    ∃ b ∈ K, b ≠ e ∧ b*b=b ∧ e*b=b ∧ b*e=b := by
  obtain ⟨k,hk⟩ := hKn
  let w := e*k*e
  have hwK : w ∈ K := hK.2 _ _ (hK.1 _ _ hk)
  have hwl : e*w=w := by
    dsimp [w]
    rw [← mul_assoc,← mul_assoc,hei]
  have hwr : w*e=w := by
    dsimp [w]
    rw [mul_assoc,hei]
  have hpow (n : Nat) : positivePower w n ∈ K ∧
      e*positivePower w n = positivePower w n ∧ positivePower w n*e=positivePower w n := by
    induction n with
    | zero => exact ⟨hwK,hwl,hwr⟩
    | succ n ih =>
      simp only [positivePower]
      exact ⟨hK.2 _ _ ih.1,by rw [← mul_assoc,ih.2.1],by rw [mul_assoc,hwr]⟩
  obtain ⟨n,hn⟩ := exists_idempotent_positive_power w
  exact ⟨_,(hpow n).1,fun he' => he (he' ▸ (hpow n).1),hn,(hpow n).2⟩

theorem semigroup_external_idempotent_relative_obstruction {A : Type} [Semigroup A] [Fintype A]
    (K : Set A) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (e : A) (hei : e*e=e) (he : e ∉ K) :
    ∃ P R : A → Prop, RelativeConjunction (fun x y : A => x*y) P R := by
  obtain ⟨b,_,hne,hbi,hel,her⟩ := two_idempotents_from_external K hK hKn e hei he
  let P (p : A) := p=e ∨ p=b
  let R (p : A) := p=e
  refine ⟨P,R,⟨⟨e,rfl⟩,fun _ h => Or.inl h,⟨b,Or.inr rfl,hne⟩,?_,?_⟩⟩
  · intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [P,hei,hbi,hel,her]
  · intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [R,hei,hbi,hel,her,hne]

theorem semigroup_foldl_mul {A : Type} [Semigroup A] (xs : List A) (a b : A) :
    xs.foldl (· * ·) (a*b) = a * xs.foldl (· * ·) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [mul_assoc,ih]

theorem semigroup_foldl_mem_ideal {A : Type} [Semigroup A] {K : Set A}
    (hK : TwoSidedIdeal K) (xs : List A) (a : A) (ha : a ∈ K) :
    xs.foldl (· * ·) a ∈ K := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (hK.2 _ _ ha)

theorem semigroup_long_products_mem_ideal {A : Type} [Semigroup A] [Fintype A]
    (K : Set A) (hK : TwoSidedIdeal K) (hi : ∀ t : A, t*t=t → t ∈ K)
    (x : A) (xs : List A) (hlen : Fintype.card A ≤ xs.length) :
    xs.foldl (· * ·) x ∈ K := by
  classical
  let φ (i : Fin (Fintype.card A+1)) := (xs.take i.val).foldl (· * ·) x
  have hni : ¬ Function.Injective φ := by
    intro hf
    have hh := Fintype.card_le_of_injective φ hf
    rw [Fintype.card_fin] at hh
    omega
  have hpair : ∃ i j : Fin (Fintype.card A+1), i < j ∧ φ i = φ j := by
    unfold Function.Injective at hni
    push_neg at hni
    obtain ⟨i,j,he,hne⟩ := hni
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i,j,h,he⟩
    · exact False.elim (hne h)
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := hpair
  let mid := (xs.drop i.val).take (j.val-i.val)
  have hm : xs.take j.val = xs.take i.val ++ mid := by
    have : i.val < j.val := hij
    have he : i.val+(j.val-i.val)=j.val := by omega
    rw [← he,List.take_add]
  have hmpos : 0 < mid.length := by
    simp only [mid,List.length_take,List.length_drop]
    have : i.val < j.val := hij
    have := j.isLt
    omega
  have hmid : mid.foldl (· * ·) (φ i) = φ i := by
    conv_rhs => rw [he]
    simp only [φ,hm,List.foldl_append]
  obtain ⟨y,ys,hys⟩ : ∃ y ys, mid=y::ys := by
    cases h : mid with
    | nil => simp [h] at hmpos
    | cons y ys => exact ⟨y,ys,rfl⟩
  have hc : φ i * (ys.foldl (· * ·) y) = φ i := by
    rw [hys,List.foldl_cons,semigroup_foldl_mul] at hmid
    exact hmid
  let t := ys.foldl (· * ·) y
  have hp (n : Nat) : φ i * positivePower t n = φ i := by
    induction n with
    | zero => exact hc
    | succ n ih => rw [positivePower,← mul_assoc,ih]; exact hc
  obtain ⟨n,hn⟩ := exists_idempotent_positive_power t
  have hφ : φ i ∈ K := hp n ▸ hK.1 _ _ (hi _ hn)
  rw [← List.take_append_drop i.val xs,List.foldl_append]
  exact semigroup_foldl_mem_ideal hK _ _ hφ

abbrev semigroupSignature (A : Type) : Signature :=
  ⟨Option A,fun f => match f with | none => 2 | some _ => 0⟩

def semigroupObserver {A : Type} [Mul A] : Algebra (semigroupSignature A) A :=
  ⟨fun f => match f with
    | none => fun v => v (0 : Fin 2)*v (1 : Fin 2)
    | some x => fun _ => x⟩

theorem semigroupObserver_onto {A : Type} [Mul A] (p : A) :
    ∃ t : Term (semigroupSignature A), t.eval semigroupObserver = p :=
  ⟨.node (some p) (fun i => Fin.elim0 i),rfl⟩

theorem semigroupObserver_external_idempotent {A : Type} [Semigroup A] [Fintype A]
    (K : Set A) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (e : A) (hei : e*e=e) (he : e ∉ K) :
    ∃ (d : TwoContext (semigroupSignature A)) (P R : A → Prop),
      RelativeConjunction (d.eval semigroupObserver) P R ∧
      (∀ p, P p → ∃ t : Term (semigroupSignature A), t.eval semigroupObserver = p) := by
  obtain ⟨P,R,h⟩ := semigroup_external_idempotent_relative_obstruction K hK hKn e hei he
  let r := Rooted2.binaryNode (S := semigroupSignature A) (none : Option A) rfl
  have heval : (TwoContext.fork r).eval semigroupObserver = (fun x y : A => x*y) := by
    funext x y
    rw [TwoContext.eval,Rooted2.eval_binaryNode]
    rfl
  exact ⟨.fork r,P,R,heval.symm ▸ h,fun p _ => semigroupObserver_onto p⟩

theorem semigroupObserver_external_idempotent_lower {A : Type} [Semigroup A] [Fintype A]
    (K : Set A) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (e : A) (hei : e*e=e) (he : e ∉ K) :
    ∃ c : Nat, ∀ n : Nat, 1 ≤ n →
      ∃ (Q : Type) (iq : Fintype Q), letI := iq
      ∃ g : RTG (semigroupSignature A) Q,
        (∀ q, g.productive q) ∧ g.ruleCount ≤ c*n+c ∧
        g.ordinaryThickness ≤ c*(n+1) ∧ 2^n ≤ g.typedThickness semigroupObserver ∧
        InClass semigroupObserver g.lang ∧
        (∀ (H : Type) (hyp : Set (Term (semigroupSignature A)) → H)
          (out : H → Language (Term (semigroupSignature A))),
          (∀ L, InClass semigroupObserver L → ∃ U, CharSample hyp out L U) →
          ∀ U, CharSample hyp out g.lang U → ∃ t ∈ U, 2^n ≤ t.nodes) ∧
        (∀ (H : Type) (hyp : List (Term (semigroupSignature A)) → H)
          (out : H → Language (Term (semigroupSignature A))),
          (∀ L, InClass semigroupObserver L → TxtExOn hyp out L) →
          ∀ u, Locking hyp out g.lang u → ∃ t ∈ u, 2^n ≤ t.nodes) := by
  obtain ⟨d,P,R,h,r⟩ := semigroupObserver_external_idempotent K hK hKn e hei he
  exact relative_conjunctive_exponential_lower semigroupObserver d P R h r

end P10
