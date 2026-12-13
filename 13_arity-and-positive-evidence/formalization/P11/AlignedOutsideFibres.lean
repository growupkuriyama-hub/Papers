import P11.AlignedBlockSlice
import P11.OutsideFactorPieces
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A common fixed block width gives a literal block name to every
outside idempotent. Commutativity of its full raw fibre, not merely
commutativity of values, makes each corresponding aligned word pure. -/

namespace P11.FixedTyping.AlignedBlocks

open FreeMonoid BinaryCFG.LiteralExtension

variable {A S : Type*} [Semigroup S]

def liftedIdeal (K : MinimalIdeal S) (t : WithOne S) : Prop :=
  ∃ x ∈ K.carrier, t=(x : WithOne S)

theorem liftedIdeal_mul (K : MinimalIdeal S) : IdealPred (liftedIdeal K) := by
  constructor
  · rintro x _ ⟨y,hy,rfl⟩
    induction x using WithOne.recOneCoe with
    | one => exact ⟨y,hy,one_mul _⟩
    | coe x => exact ⟨x*y,K.mul_mem_left hy,(WithOne.coe_mul x y).symm⟩
  · rintro _ y ⟨x,hx,rfl⟩
    induction y using WithOne.recOneCoe with
    | one => exact ⟨x,hx,mul_one _⟩
    | coe y => exact ⟨x*y,K.mul_mem_right hx,(WithOne.coe_mul x y).symm⟩

@[simp] theorem liftedIdeal_coe (K : MinimalIdeal S) {x : S} :
    liftedIdeal K (x : WithOne S) ↔ x ∈ K.carrier := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [Option.some.inj he]
    exact hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem slice_letter_eq {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S) (b : Block A D)
    (hb : ofList b.val ≠ 1) :
    sliceTyping s hD (letter b)=s ⟨ofList b.val,hb⟩ := by
  have he : expandHom A D (letter b).val=ofList b.val := by
    change ofList (expand [b])=ofList b.val
    simp
  exact congrArg s (Subtype.ext he)

theorem expanded_typing {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S)
    (w : PosWord (Block A D)) :
    sliceTyping s hD w=s ⟨expandHom A D w.val,fun h =>
      w.property (expandHom_injective hD h)⟩ := rfl

theorem aligned_fibre_commutes {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S) {e : S}
    (he : CommFibre s e) : CommFibre (sliceTyping s hD) e :=
  commFibre_of_injective_expansion s (sliceTyping s hD) (expandHom A D)
    (expandHom_injective hD) (fun _ => rfl) he

/-- A width can be selected once for the entire typing. Its size
is independent of the CFG; its positive name for each idempotent
is a power of a raw positive name of that same idempotent. -/
theorem exists_common_width [Fintype S] (s : PosWord A →ₙ* S) (onto : Function.Surjective s) :
    ∃ D, ∃ hD : 0<D, ∀ e, e*e=e → ∃ b : Block A D, sliceTyping s hD (letter b)=e := by
  classical
  choose u hu using onto
  have hpos (e : S) : 0<(u e).val.length :=
    Nat.pos_of_ne_zero (fun h => (u e).property (length_eq_zero.mp h))
  let D := ∏ e : S, (u e).val.length
  have hD : 0<D := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun e _ => (hpos e).ne'))
  refine ⟨D,hD,?_⟩
  intro e he
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun i => (u i).val.length) (Finset.mem_univ e)
  have hkpos : k≠0 := by
    intro h
    rw [h,Nat.mul_zero] at hk
    exact hD.ne' hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
  let w := PosWord.powSucc (u e) j
  have hlen : w.val.length=D := by
    change D = _ at hk
    rw [hk]
    have hl (n : ℕ) : ((u e).val^n).length=(u e).val.length*n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,length_mul,ih,Nat.mul_succ]
    simpa only [w,PosWord.val_powSucc] using hl (j+1)
  let b : Block A D := ⟨w.val.toList,hlen⟩
  have hspell : ofList b.val=w.val := ofList_toList _
  refine ⟨b,?_⟩
  rw [slice_letter_eq hD s b (by simpa only [hspell] using w.property)]
  have heq : (⟨ofList b.val,by simpa only [hspell] using w.property⟩ : PosWord A)=w :=
    Subtype.ext hspell
  rw [heq]
  exact (PosWord.map_powSucc_idempotent s (u e) (by simpa only [hu] using he) j).trans (hu e)

def OutsideLetter {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S) (K : MinimalIdeal S)
    (a : Block A D) : Prop :=
  let e := sliceTyping s hD (letter a)
  e*e=e ∧ e ∉ K.carrier

theorem pureFibre_of_aligned {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e) :
    PureFibre (extendTyping (sliceTyping s hD)) (liftedIdeal K) (OutsideLetter hD s K) := by
  intro w hw hout hid
  let p : PosWord (Block A D) := ⟨ofList w,fun h => hw (by exact congrArg toList h)⟩
  let e := sliceTyping s hD p
  have he : wordValue (extendTyping (sliceTyping s hD)) w=(e : WithOne S) :=
    extendTyping_pos _ p
  rw [he] at hout hid
  rw [liftedIdeal_coe] at hout
  have hi : e*e=e := Option.some.inj ((WithOne.coe_mul e e).trans hid)
  obtain ⟨a,ha⟩ := hnames e hi
  refine ⟨a,?_,?_⟩
  · simpa only [OutsideLetter,ha] using ⟨hi,hout⟩
  · exact only_letter_in_fibre _ (aligned_fibre_commutes hD s (hF e hi hout)) ha (w:=p) rfl

end P11.FixedTyping.AlignedBlocks
