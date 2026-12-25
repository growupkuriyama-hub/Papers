import P13.PowerBound
import P13.GreedyCutSpelling
import P11.LowerCodeWords
import Mathlib.Data.Fintype.Powerset

/-! Lemma "Repeated cut records" of the edition of 25 December 2026
(evening). An interval is cut into blocks of H+1 letters, each with one
fixed shortening. A record consists of the type of the prefix and the
set of types obtained by shortening a nonempty set of its blocks. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Transient P13.Observation
open P11.FixedTyping.LowerCodeWords (Primitive)

variable {A N S : Type*} [Semigroup S]

section Algebra
variable [Fintype S]

omit [Fintype S] in
private theorem powSucc_right (s : PosWord A →ₙ* S) {e : S} {v : PosWord A} (h : s v*e=s v) (m : ℕ) :
    s (PosWord.powSucc v m)*e=s (PosWord.powSucc v m) := by
  cases m with
  | zero => exact h
  | succ m => rw [PosWord.powSucc,map_mul,mul_assoc,h]

/-- The two idempotents of the printed proof. U is the original word and
V the changed word between two equal records (q,F). -/
theorem repeated_record (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (hF : FibreCondition I s)
    (U V : PosWord A) (q : WithOne S) (F : Set (WithOne S))
    (hq : q*(s U : WithOne S)=q) (hqV : q*(s V : WithOne S)∈F)
    (hU : ∀ f∈F, f*(s U : WithOne S)∈F) (hV : ∀ f∈F, f*(s V : WithOne S)∈F) (hout : q∉F) :
    (∃ m, s (PosWord.powSucc U m)*s (PosWord.powSucc U m)=s (PosWord.powSucc U m) ∧
      s (PosWord.powSucc U m)∉I.carrier) ∧ ∃ x∈I.carrier, q*(x : WithOne S)∈F := by
  obtain ⟨m,hm⟩ := exists_idempotent_powSucc s U
  let g := PosWord.powSucc U m
  have qg : q*(s g : WithOne S)=q := by
    have h (k : ℕ) : q*(s (PosWord.powSucc U k) : WithOne S)=q := by
      induction k with
      | zero => exact hq
      | succ k ih => rw [PosWord.powSucc,map_mul,WithOne.coe_mul,←mul_assoc,ih,hq]
    exact h m
  have Fg (f : WithOne S) (hf : f∈F) : f*(s g : WithOne S)∈F := by
    have h (k : ℕ) : f*(s (PosWord.powSucc U k) : WithOne S)∈F := by
      induction k with
      | zero => exact hU f hf
      | succ k ih =>
        rw [PosWord.powSucc,map_mul,WithOne.coe_mul,←mul_assoc]
        exact hU _ ih
    exact h m
  let T := g*V*g
  have hT : s T=s g*s V*s g := by rw [map_mul,map_mul]
  have FT (f : WithOne S) (hf : f∈F) : f*(s T : WithOne S)∈F := by
    rw [hT,WithOne.coe_mul,WithOne.coe_mul,←mul_assoc,←mul_assoc]
    exact Fg _ (hV _ (Fg f hf))
  have qT : q*(s T : WithOne S)∈F := by
    rw [hT,WithOne.coe_mul,WithOne.coe_mul,←mul_assoc,←mul_assoc,qg]
    exact Fg _ hqV
  obtain ⟨n,hn⟩ := exists_idempotent_powSucc s T
  let w := PosWord.powSucc T n
  have qw : q*(s w : WithOne S)∈F := by
    have h (k : ℕ) : q*(s (PosWord.powSucc T k) : WithOne S)∈F := by
      induction k with
      | zero => exact qT
      | succ k ih =>
        rw [PosWord.powSucc,map_mul,WithOne.coe_mul,←mul_assoc]
        exact FT _ ih
    exact h n
  have hgg : s g*s g=s g := hm
  have hgw : s g*s w=s w := powSucc_absorb s (by rw [hT,←mul_assoc,←mul_assoc,hgg]) n
  have hwg : s w*s g=s w := powSucc_right s (by rw [hT,mul_assoc,hgg]) n
  have hne : s w≠s g := by
    intro h
    rw [h,qg] at qw
    exact hout qw
  refine ⟨⟨m,hgg,?_⟩,s w,?_,qw⟩
  · intro h
    exact (idempotents_all I hgg).2.1.mp h ⟨s w,hn,hne,hgw,hwg⟩
  · by_contra hw
    have h1 := hF (s w) hn hw (g*w) w (by rw [map_mul,hgw]) rfl
    rw [PosWord.val_mul,←mul_assoc] at h1
    have h2 : g.val*w.val=w.val*g.val := mul_right_cancel h1
    obtain ⟨r,i,j,hi,hj⟩ := commute_common_power _ _ h2
    have hipos : 0 < i := Nat.pos_of_ne_zero fun h => g.property (by rw [hi,h,pow_zero])
    have hjpos : 0<j := Nat.pos_of_ne_zero fun h => w.property (by rw [hj,h,pow_zero])
    apply hne
    apply WithOne.coe_inj.mp
    calc
      (s w : WithOne S)=extendTyping s (w.val^i) := (type_pow s hn hipos).symm
      _ = extendTyping s (g.val^j) := by rw [hj,hi,←pow_mul,←pow_mul,Nat.mul_comm]
      _ = s g := type_pow s hgg hjpos
end Algebra

section Roots

theorem exists_primitive_root (w : Word A) (hw : w≠1) :
    ∃ (z : Word A) (k : ℕ), Primitive z ∧ z≠1 ∧ 0<k ∧ w=z^k := by
  induction hl : w.length using Nat.strong_induction_on generalizing w with
  | h l ih =>
    by_cases hp : Primitive w
    · exact ⟨w,1,hp,hw,Nat.one_pos,(pow_one w).symm⟩
    · unfold Primitive at hp
      push_neg at hp
      obtain ⟨r,m,hm,hr⟩ := hp
      have hr1 : r≠1 := by
        intro h
        exact hw (by rw [hr,h,one_pow])
      have hrl : 0<r.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr hr1)
      have hlen : r.length<l := by
        rw [←hl,hr,length_word_pow]
        have := Nat.mul_le_mul_right r.length hm
        omega
      obtain ⟨z,k,hz,hz1,hk,he⟩ := ih r.length hlen r hr1 rfl
      exact ⟨z,k*m,hz,hz1,Nat.mul_pos hk (by omega),by rw [hr,he,pow_mul]⟩

/-- A word commuting with a primitive word is a power of it. -/
theorem power_of_primitive {z u : Word A} (hz : Primitive z) (h : u*z=z*u) : ∃ k, u=z^k := by
  obtain ⟨r,i,j,hi,hj⟩ := commute_common_power u z h
  have hj2 : ¬2≤j := fun h => hz r j h hj
  have hj0 : j≠0 := by
    intro h
    have h1 : z=1 := by rw [hj,h,pow_zero]
    exact hz 1 2 le_rfl (by rw [h1,one_pow])
  have hj1 : j=1 := by omega
  rw [hj1,pow_one] at hj
  exact ⟨i,by rw [hi,hj]⟩

/-- One primitive word for each transient idempotent. -/
theorem transient_roots [Finite S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition I s) :
    ∃ B : Finset (Word A), (∀ z∈B, Primitive z) ∧ ∀ (U : PosWord A) (m : ℕ),
      s (PosWord.powSucc U m)*s (PosWord.powSucc U m)=s (PosWord.powSucc U m) →
      s (PosWord.powSucc U m)∉I.carrier → ∃ z∈B, ∃ k, U.val=z^k := by
  classical
  letI := Fintype.ofFinite S
  have data (e : S) : ∃ z : Option (Word A), (∀ y∈z, Primitive y) ∧
      ∀ (U : PosWord A) (m : ℕ), s (PosWord.powSucc U m)=e → e*e=e → e∉I.carrier →
        ∃ y∈z, ∃ k, U.val=y^k := by
    by_cases h : e*e=e ∧ e∉I.carrier ∧ ∃ v : PosWord A, s v=e
    · obtain ⟨he,ht,v,hv⟩ := h
      obtain ⟨z,k,hz,hz1,hk,hvz⟩ := exists_primitive_root v.val v.property
      refine ⟨some z,?_,?_⟩
      · intro y hy
        rw [←Option.mem_some.mp hy]
        exact hz
      · intro U m hU _ _
        have h1 := hF e he ht (PosWord.powSucc U m) v hU hv
        rw [PosWord.val_powSucc] at h1
        have h2 : U.val*v.val=v.val*U.val := commute_of_power U.property v.property h1
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [hvz] at h2
        have h3 : z*U.val=U.val*z := commute_of_power hz1 U.property h2.symm
        exact ⟨z,rfl,power_of_primitive hz h3.symm⟩
    · refine ⟨none,(by simp),?_⟩
      intro U m hU he ht
      exact (h ⟨he,ht,_,hU⟩).elim
  choose z hz hzU using data
  refine ⟨(Finset.univ.image z).eraseNone,?_,?_⟩
  · intro y hy
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp hy)
    exact hz e y he
  · intro U m he ht
    obtain ⟨y,hy,k,hk⟩ := hzU _ U m rfl he ht
    exact ⟨y,Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hy⟩),k,hk⟩
end Roots

variable {G : BinaryCFG N A} {X : N}

/-- The cuts l, l+(H+1), l+2(H+1), ... -/
def cutAt (l H : ℕ) : ℕ → ℕ
  | 0 => l
  | n+1 => cutAt l H n+(H+1)

theorem cutAt_eq (l H n : ℕ) : cutAt l H n=l+n*(H+1) := by
  induction n with
  | zero => rw [cutAt,Nat.zero_mul,Nat.add_zero]
  | succ n ih => rw [cutAt,ih,Nat.succ_mul,Nat.add_assoc]

theorem cutAt_mono (l H : ℕ) {i j : ℕ} (h : i≤j) : cutAt l H i≤cutAt l H j := by
  rw [cutAt_eq,cutAt_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- The type of an original factor, and of a changed one. -/
noncomputable def pieceType (s : PosWord A →ₙ* S) (p : Parse G X) (l r : ℕ) : WithOne S :=
  extendTyping s (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
noncomputable def changeType (s : PosWord A →ₙ* S) {p : Parse G X} {l r : ℕ} (d : ParseChange p l r) :
    WithOne S := extendTyping s (FreeMonoid.ofList d.factor)

/-- One fixed shortening of every full block. -/
structure ShortBlocks (p : Parse G X) (l H M : ℕ) where
  edit : ∀ n, ParseChange p (cutAt l H n) (cutAt l H (n+1))
  small : ∀ n<M, (edit n).factor.length≤H

/-- The types obtained from the first n blocks by shortening a nonempty
set of them. The first shortened block is used by `first`. -/
inductive Shortened (s : PosWord A →ₙ* S) {p : Parse G X} {l H M : ℕ} (C : ShortBlocks p l H M) :
    ℕ → WithOne S → Prop
  | first (n) : Shortened s C (n+1) (pieceType s p l (cutAt l H n)*changeType s (C.edit n))
  | keep {n x} : Shortened s C n x →
      Shortened s C (n+1) (x*pieceType s p (cutAt l H n) (cutAt l H (n+1)))
  | change {n x} : Shortened s C n x → Shortened s C (n+1) (x*changeType s (C.edit n))

/-- The record at the n-th cut. -/
noncomputable def cutRecord (s : PosWord A →ₙ* S) {p : Parse G X} {l H M : ℕ} (C : ShortBlocks p l H M) (n : ℕ) :
    WithOne S×Set (WithOne S) := (pieceType s p l (cutAt l H n),{x | Shortened s C n x})

/-- No change of the interval keeps its type and shortens it. This is
what a slot of a shortest completion provides. -/
def IntervalMinimum (s : PosWord A →ₙ* S) (p : Parse G X) (l r : ℕ) : Prop :=
  ∀ d : ParseChange p l r, changeType s d=pieceType s p l r → r-l≤d.factor.length

section Records
variable {s : PosWord A →ₙ* S} {p : Parse G X} {l r H M : ℕ}

theorem pieceType_append {a b c : ℕ} (h : a≤b) (h' : b≤c) :
    pieceType s p a c=pieceType s p a b*pieceType s p b c := by
  rw [pieceType,unchanged_factor_append p h h',FreeMonoid.ofList_append,map_mul]
  rfl

theorem changeType_append {a b c : ℕ} (d : ParseChange p a b) (e : ParseChange p b c) (h : a≤b) (h' : b≤c) :
    changeType s (d.append e h h')=changeType s d*changeType s e := by
  rw [changeType,ParseChange.factor_append,FreeMonoid.ofList_append,map_mul]
  rfl

theorem pieceType_self (a : ℕ) : pieceType s p a a=1 := by
  have h : (ParseChange.unchanged p a a).factor=[] := by
    simp only [ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,List.drop_take_self]
  rw [pieceType,h,FreeMonoid.ofList_nil,map_one]

theorem pieceType_pos {a b : ℕ} (h : a<b) (hb : b≤p.yield.length) :
    ∃ U : PosWord A, U.val=FreeMonoid.ofList (ParseChange.unchanged p a b).factor ∧
      pieceType s p a b=(s U : WithOne S) :=
  ⟨(ParseChange.unchanged p a b).positiveFactor h hb,rfl,
    extendTyping_pos s ((ParseChange.unchanged p a b).positiveFactor h hb)⟩

theorem changeType_pos {a b : ℕ} (d : ParseChange p a b) (h : a<b) (hb : b≤p.yield.length) :
    ∃ V : PosWord A, V.val=FreeMonoid.ofList d.factor ∧ changeType s d=(s V : WithOne S) :=
  ⟨d.positiveFactor h hb,rfl,extendTyping_pos s (d.positiveFactor h hb)⟩

variable (C : ShortBlocks p l H M)

/-- Every type in a record comes from an actual shorter prefix. -/
theorem Shortened.realized {n : ℕ} {x : WithOne S} (h : Shortened s C n x) (hn : n≤M)
    (hr : cutAt l H M≤p.yield.length) :
    ∃ d : ParseChange p l (cutAt l H n), changeType s d=x ∧ d.factor.length<cutAt l H n-l := by
  have low (n : ℕ) : l≤cutAt l H n := cutAt_mono l H (Nat.zero_le n)
  have step (n : ℕ) : cutAt l H (n+1)=cutAt l H n+(H+1) := rfl
  induction h with
  | first n =>
    have h1 := low n
    have h2 := step n
    have h3 := C.small n (by omega)
    have h4 := (cutAt_mono l H (show n≤M by omega)).trans hr
    refine ⟨(ParseChange.unchanged p l _).append (C.edit n) h1 (by omega),changeType_append _ _ _ _,?_⟩
    rw [ParseChange.factor_append,List.length_append,ParseChange.unchanged_len p h4]
    omega
  | @keep n x _ ih =>
    obtain ⟨d,hd,hl⟩ := ih (by omega)
    have h1 := low n
    have h2 := step n
    have h4 := (cutAt_mono l H hn).trans hr
    refine ⟨d.append (ParseChange.unchanged p _ _) h1 (by omega),?_,?_⟩
    · rw [changeType_append,hd]
      rfl
    · rw [ParseChange.factor_append,List.length_append,ParseChange.unchanged_len p h4]
      omega
  | @change n x _ ih =>
    obtain ⟨d,hd,hl⟩ := ih (by omega)
    have h1 := low n
    have h2 := step n
    have h3 := C.small n (by omega)
    refine ⟨d.append (C.edit n) h1 (by omega),by rw [changeType_append,hd],?_⟩
    rw [ParseChange.factor_append,List.length_append]
    omega

/-- p is not in F. -/
theorem prefix_not_shortened (hMin : IntervalMinimum s p l r) (hM : cutAt l H M≤r)
    (hr : r≤p.yield.length) {n : ℕ} (hn : n≤M) :
    ¬Shortened s C n (pieceType s p l (cutAt l H n)) := by
  intro h
  obtain ⟨d,hd,hl⟩ := h.realized C hn (hM.trans hr)
  have h1 : l≤cutAt l H n := cutAt_mono l H (Nat.zero_le n)
  have h2 := (cutAt_mono l H hn).trans hM
  have h3 := hMin (d.append (ParseChange.unchanged p _ r) h1 h2) (by
    rw [changeType_append,hd,pieceType_append h1 h2]
    rfl)
  rw [ParseChange.factor_append,List.length_append,ParseChange.unchanged_len p hr] at h3
  omega

theorem Shortened.keep_run {i : ℕ} {x : WithOne S} (h : Shortened s C i x) (k : ℕ) :
    Shortened s C (i+k) (x*pieceType s p (cutAt l H i) (cutAt l H (i+k))) := by
  induction k with
  | zero => rw [Nat.add_zero,pieceType_self,mul_one]; exact h
  | succ k ih =>
    have h1 := ih.keep
    rw [mul_assoc,←pieceType_append (cutAt_mono l H (Nat.le_add_right i k)) (cutAt_mono l H (Nat.le_succ _))] at h1
    exact h1

/-- All blocks between two cuts are shortened. -/
theorem change_run (i k : ℕ) : ∃ v : ParseChange p (cutAt l H i) (cutAt l H (i+(k+1))),
    (∀ x, Shortened s C i x → Shortened s C (i+(k+1)) (x*changeType s v)) ∧
      Shortened s C (i+(k+1)) (pieceType s p l (cutAt l H i)*changeType s v) := by
  induction k with
  | zero => exact ⟨C.edit i,fun _ h => h.change,.first i⟩
  | succ k ih =>
    obtain ⟨v,h1,h2⟩ := ih
    refine ⟨v.append (C.edit (i+(k+1))) (cutAt_mono l H (Nat.le_add_right _ _)) (cutAt_mono l H (Nat.le_succ _)),?_,?_⟩
    · intro x hx
      rw [changeType_append,←mul_assoc]
      exact (h1 x hx).change
    · rw [changeType_append,←mul_assoc]
      exact h2.change

/-- What two equal records give, before the roots are named. -/
theorem equal_records [Fintype S] (I : MinimalIdeal S) (hF : FibreCondition I s)
    (hMin : IntervalMinimum s p l r) (hM : cutAt l H M≤r) (hr : r≤p.yield.length)
    {i j : ℕ} (hij : i<j) (hj : j≤M) (he : cutRecord s C i=cutRecord s C j) :
    (∃ (U : PosWord A) (m : ℕ),
      U.val=FreeMonoid.ofList (ParseChange.unchanged p (cutAt l H i) (cutAt l H j)).factor ∧
      s (PosWord.powSucc U m)*s (PosWord.powSucc U m)=s (PosWord.powSucc U m) ∧
      s (PosWord.powSucc U m)∉I.carrier) ∧
    ∃ x∈I.carrier, Shortened s C i (pieceType s p l (cutAt l H i)*(x : WithOne S)) := by
  obtain ⟨k,rfl⟩ : ∃ k, j=i+(k+1) := ⟨j-i-1,by omega⟩
  have hp : pieceType s p l (cutAt l H i)=pieceType s p l (cutAt l H (i+(k+1))) := congrArg Prod.fst he
  have hS (x : WithOne S) : Shortened s C i x ↔ Shortened s C (i+(k+1)) x :=
    Set.ext_iff.mp (congrArg Prod.snd he) x
  have hlt : cutAt l H i<cutAt l H (i+(k+1)) := by
    rw [cutAt_eq,cutAt_eq]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos H)) _
  have hfit := ((cutAt_mono l H hj).trans hM).trans hr
  obtain ⟨U,hU,hUt⟩ := pieceType_pos (s:=s) (p:=p) hlt hfit
  obtain ⟨v,h1,h2⟩ := change_run (s:=s) C i k
  obtain ⟨V,_,hVt⟩ := changeType_pos (s:=s) v hlt hfit
  obtain ⟨⟨m,hm,ht⟩,x,hx,hxF⟩ := repeated_record I s hF U V (pieceType s p l (cutAt l H i))
    {x | Shortened s C i x}
    (by rw [←hUt,←pieceType_append (show l≤cutAt l H i from cutAt_mono l H (Nat.zero_le i)) hlt.le]; exact hp.symm)
    (by rw [←hVt]; exact (hS _).mpr h2)
    (by intro f hf; rw [←hUt]; exact (hS _).mpr (Shortened.keep_run C hf (k+1)))
    (by intro f hf; rw [←hVt]; exact (hS _).mpr (h1 f hf))
    (prefix_not_shortened C hMin hM hr (by omega))
  exact ⟨⟨U,m,hU,hm,ht⟩,x,hx,hxF⟩

/-- Printed bound on the number of records. -/
def recordCount (S : Type*) [Fintype S] : ℕ := 1+Fintype.card S*2^(Fintype.card S-1)

theorem Shortened.positive [Fintype S] {n : ℕ} {x : WithOne S} (h : Shortened s C n x) (hn : n≤M)
    (hr : cutAt l H M≤p.yield.length) : ∃ y : S, x=y ∧ 0<n := by
  obtain ⟨d,hd,hl⟩ := h.realized C hn hr
  have hlt : l<cutAt l H n := by omega
  obtain ⟨V,_,hV⟩ := changeType_pos (s:=s) d hlt ((cutAt_mono l H hn).trans hr)
  refine ⟨s V,hd.symm.trans hV,Nat.pos_of_ne_zero ?_⟩
  rintro rfl
  exact lt_irrefl _ hlt

/-- Among more than `recordCount` cuts two records agree. -/
theorem records_repeat [Fintype S] (hMin : IntervalMinimum s p l r) (hM : cutAt l H M≤r)
    (hr : r≤p.yield.length) (hc : recordCount S≤M) :
    ∃ i j, i<j ∧ j≤M ∧ cutRecord s C i=cutRecord s C j := by
  classical
  let Q := Option (Σ q : S, Finset {x : S // x≠q})
  have hpos (n : ℕ) (hn : n≤M) (h : 0<n) : ∃ q : S, pieceType s p l (cutAt l H n)=q := by
    have hlt : l<cutAt l H n := by
      rw [cutAt_eq]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos h (Nat.succ_pos H))
    obtain ⟨U,_,hU⟩ := pieceType_pos (s:=s) (p:=p) hlt (((cutAt_mono l H hn).trans hM).trans hr)
    exact ⟨s U,hU⟩
  let code (n : Fin (M+1)) : Q := if h : 0<n.val then
    some ⟨(hpos n.val (by omega) h).choose,Finset.univ.filter fun x => Shortened s C n.val (x.val : WithOne S)⟩
    else none
  have hcard : Fintype.card Q<Fintype.card (Fin (M+1)) := by
    have h1 (q : S) : Fintype.card (Finset {x : S // x≠q})=2^(Fintype.card S-1) := by
      rw [Fintype.card_finset]
      congr 1
      have h2 := Fintype.card_subtype_compl (fun x : S => x=q)
      rw [Fintype.card_subtype_eq] at h2
      exact h2
    have h3 : Fintype.card Q=recordCount S := by
      change Fintype.card (Option _)=_
      rw [Fintype.card_option,Fintype.card_sigma]
      simp only [h1,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      exact Nat.add_comm _ _
    rw [h3,Fintype.card_fin]
    omega
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  wlog hlt : i.val<j.val generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h => hne (Fin.ext h.symm)))
  have hj : 0<j.val := by omega
  have hi : 0 < i.val := by
    by_contra h
    simp only [code,dif_neg h,dif_pos hj] at he
    exact Option.noConfusion he
  refine ⟨i.val,j.val,hlt,by omega,?_⟩
  have ei := (hpos i.val (by omega) hi).choose_spec
  have ej := (hpos j.val (by omega) hj).choose_spec
  simp only [code,dif_pos hi,dif_pos hj,Option.some.injEq] at he
  generalize (hpos i.val (by omega) hi).choose=a at he ei
  generalize (hpos j.val (by omega) hj).choose=b at he ej
  obtain ⟨h1,h2⟩ := Sigma.mk.inj_iff.mp (Option.some.inj he)
  subst h1
  have h3 := eq_of_heq h2
  apply Prod.ext
  · exact ei.trans ej.symm
  · ext x
    have go (m n : ℕ) (hm : m≤M) (hem : pieceType s p l (cutAt l H m)=a)
        (hs : ∀ y : S, y≠a → Shortened s C m y → Shortened s C n y) (hx : Shortened s C m x) :
        Shortened s C n x := by
      obtain ⟨y,rfl,_⟩ := hx.positive C hm (hM.trans hr)
      apply hs y _ hx
      rintro rfl
      exact prefix_not_shortened C hMin hM hr hm (hem.symm ▸ hx)
    have mem (y : S) (hy : y≠a) : Shortened s C i.val y ↔ Shortened s C j.val y := by
      have h4 := Finset.ext_iff.mp h3 ⟨y,hy⟩
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h4
    exact ⟨go i.val j.val (by omega) ei fun y hy => (mem y hy).mp,
      go j.val i.val (by omega) ej fun y hy => (mem y hy).mpr⟩
end Records

/-- Lemma "Repeated cut records", first part. The set B depends only on
the typing: between equal records the original word is a power of one of
its primitive words. -/
theorem repeated_cut_records [Fintype S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition I s) :
    ∃ B : Finset (Word A), (∀ z∈B, Primitive z) ∧
      ∀ {Q : Type*} {J : BinaryCFG Q A} {Y : Q} {p : Parse J Y} {l r H M : ℕ}
        (C : ShortBlocks p l H M), IntervalMinimum s p l r → cutAt l H M≤r → r≤p.yield.length →
        ∀ i j, i<j → j≤M → cutRecord s C i=cutRecord s C j →
          ∃ z∈B, ∃ k, FreeMonoid.ofList
            (ParseChange.unchanged p (cutAt l H i) (cutAt l H j)).factor=z^k := by
  obtain ⟨B,hB,h⟩ := transient_roots I s hF
  refine ⟨B,hB,?_⟩
  intro Q J Y p l r H M C hMin hM hr i j hij hj he
  obtain ⟨⟨U,m,hU,hm,ht⟩,_⟩ := equal_records C I hF hMin hM hr hij hj he
  rw [←hU]
  exact h U m hm ht

/-- Lemma "Repeated cut records", second part: every interval of at least
D=`recordCount`·(H+1) letters has a shorter change of type in the minimal
ideal and of length at most D+H. -/
theorem interval_change [Fintype S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition I s) {p : Parse G X} {l r T H : ℕ} (short : ShortChoice G T)
    (hH : (2*p.height+1)*T≤H) (hMin : IntervalMinimum s p l r) (hr : r≤p.yield.length)
    (hD : l+recordCount S*(H+1)≤r) :
    ∃ (d : ParseChange p l r) (y : PosWord A), y.val=FreeMonoid.ofList d.factor ∧ s y∈I.carrier ∧
      d.factor.length<r-l ∧ d.factor.length≤recordCount S*(H+1)+H := by
  let M := recordCount S
  have hM : cutAt l H M≤r := by rw [cutAt_eq]; exact hD
  have block (n : ℕ) : ∃ d : ParseChange p (cutAt l H n) (cutAt l H (n+1)), n<M → d.factor.length≤H := by
    by_cases h : n<M
    · obtain ⟨d,hd⟩ := ParseChange.factor_short p short (cutAt_mono l H (Nat.le_succ n))
        (((cutAt_mono l H h).trans hM).trans hr)
      exact ⟨d,fun _ => hd.trans hH⟩
    · exact ⟨ParseChange.unchanged p _ _,fun h' => (h h').elim⟩
  choose e he using block
  let C : ShortBlocks p l H M := ⟨e,he⟩
  obtain ⟨i,j,hij,hj,heq⟩ := records_repeat (s:=s) C hMin hM hr le_rfl
  obtain ⟨_,x,hx,hxF⟩ := equal_records C I hF hMin hM hr hij hj heq
  obtain ⟨d,hd,hl⟩ := hxF.realized C (hij.le.trans hj) (hM.trans hr)
  have h1 : l≤cutAt l H i := cutAt_mono l H (Nat.zero_le i)
  have h2 : cutAt l H i+(H+1)≤r := (cutAt_mono l H (Nat.succ_le_of_lt hij)).trans ((cutAt_mono l H hj).trans hM)
  have h3 : cutAt l H i≤l+recordCount S*(H+1) := by
    rw [←cutAt_eq]
    exact cutAt_mono l H (hij.le.trans hj)
  obtain ⟨f,hf⟩ := ParseChange.factor_short p short (show cutAt l H i≤r by omega) hr
  have hf' := hf.trans hH
  let all := d.append f h1 (show cutAt l H i≤r by omega)
  obtain ⟨y,hy,hyt⟩ := changeType_pos (s:=s) all (by omega) hr
  have hlen : all.factor.length=d.factor.length+f.factor.length := by
    rw [show all.factor=_ from ParseChange.factor_append _ _ _ _,List.length_append]
  refine ⟨all,y,hy,?_,by omega,by omega⟩
  apply ideal_absorb I hx (pieceType s p l (cutAt l H i)) (changeType s f)
  rw [←hyt,←hd]
  exact changeType_append _ _ _ _

end P13.OneHole
