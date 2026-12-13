import P11.LowerWitnessGrammar
import P11.TransientIdempotent
import P11.TransientFibreCondition
import P11.WordOutputFibre

/-! Close the fixed-alphabet lower-bound witness: actual finite word
CFGs, singleton output-fibre deletion, and exclusion for arbitrary
eligible characteristic-sample operators and TxtEx learners. -/
namespace P11.FixedTyping.LowerEvidenceWitness

open FreeMonoid LowerSourceParser LowerCodeWords LowerEncodedMarkers LowerPhysicalExchange
open LowerTokenRecovery LowerWitnessGrammar NullableBinaryCFG
variable {A M : Type*} [Monoid M]

private theorem source_length {i : ℕ} {w : List Letter} (h : Word i w) :
    w.length ≤ (fullWord i).length := by
  induction h with
  | leaf => rfl
  | reduce _ ih =>
    simp only [fullWord, List.length_append, List.length_cons, List.length_nil] at *
    omega
  | full _ _ ihu ihv =>
    simp only [fullWord, List.length_append, List.length_cons, List.length_nil] at *
    omega

local instance : Fintype Letter where
  elems := {.leaf,.full,.reduced}
  complete c := by cases c <;> simp

theorem finite_source (i : ℕ) : Set.Finite {w : List Letter | Word i w} := by
  classical
  let B := (fullWord i).length
  let I := Σ n : Fin (B+1), Fin n.val → Letter
  let pack (d : I) : List Letter := List.ofFn d.2
  apply (Set.finite_range pack).subset
  intro w hw
  have h : w.length ≤ B := source_length hw
  let n : Fin (B+1) := ⟨w.length, by omega⟩
  exact ⟨⟨n,w.get⟩, List.ofFn_get w⟩

structure CodeCertificate (s : FreeMonoid A →* M) where
  a : FreeMonoid A
  b : FreeMonoid A
  xi : FreeMonoid A
  e : M
  k : M
  primitive : Primitive a
  pos_a : 0 < a.length
  pos_xi : 0 < xi.length
  same_length : a.length = b.length
  distinct : a ≠ b
  types_distinct : e ≠ k
  val_a : s a = e
  val_b : s b = e
  val_xi : s xi = k
  ee : e*e=e
  kk : k*k=k
  ek : e*k=k
  ke : k*e=k

namespace CodeCertificate
variable {s : FreeMonoid A →* M} (C : CodeCertificate s)

def L (n : ℕ) : Set (FreeMonoid A) := encodedLang C.a C.b C.xi n

def Lminus (n : ℕ) : Set (FreeMonoid A) := LowerWitnessGrammar.lang C.a C.b C.xi n (.required n)

def longWord (n : ℕ) : FreeMonoid A := encode C.a C.b C.xi (fullWord n)

theorem width_pos : 0 < width C.a C.xi := by
  unfold width
  exact Nat.mul_pos (by omega) C.pos_a

theorem full_grammar (n : ℕ) : LowerWitnessGrammar.lang C.a C.b C.xi n (.all n) = C.L n :=
  all_lang _ _ _ _

theorem value (w : List Letter) (hw : w ≠ []) :
    s (encode C.a C.b C.xi w) = if .reduced ∈ w then C.k else C.e := by
  have h := encode_value s
    (code_value s C.val_a C.val_b C.val_xi C.ee C.kk C.ek C.ke C.pos_a C.pos_xi)
    C.ee C.kk C.ek C.ke w
  simpa [hw] using h

theorem longWord_type (n : ℕ) : s (C.longWord n) = C.e := by
  unfold longWord
  rw [C.value _ (fullWord_mem n).nonempty, if_neg (fullWord_no_reduced n)]

theorem longWord_mem (n : ℕ) : C.longWord n ∈ C.L n :=
  ⟨_, fullWord_mem n, rfl⟩

theorem longWord_length (n : ℕ) :
    (C.longWord n).length = (3*2^n-2)*width C.a C.xi := by
  simp [longWord, encode_length C.same_length, fullWord_length]

theorem longWord_exponential (n : ℕ) : 2^n ≤ (C.longWord n).length := by
  rw [C.longWord_length]
  have hp : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  calc
    _ ≤ 3*2^n-2 := by omega
    _ ≤ _ := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3*2^n-2) C.width_pos

theorem finite_L (n : ℕ) : (C.L n).Finite := by
  have hf := (finite_source n).image (encode C.a C.b C.xi)
  exact hf.subset (fun z ⟨w,hw,he⟩ => ⟨w,hw,he⟩)

theorem full_type_unique {n : ℕ} {z : FreeMonoid A}
    (hz : z ∈ C.L n) (ht : s z = C.e) : z = C.longWord n := by
  obtain ⟨w,hw,rfl⟩ := hz
  have hno : .reduced ∉ w := by
    intro hm
    rw [C.value w hw.nonempty, if_pos hm] at ht
    exact C.types_distinct ht.symm
  exact congrArg (encode C.a C.b C.xi) ((no_reduced_iff hw).mp hno)

theorem full_type_representative {n : ℕ} {z : FreeMonoid A}
    (ht : s z = C.e) (h : WordDist (C.L n) (C.longWord n) z) :
    z = C.longWord n := by
  have hctx := h 1 1
  simp only [one_mul, mul_one] at hctx
  exact C.full_type_unique (hctx.mp (C.longWord_mem n)) ht

theorem cut_fibre (n : ℕ) : C.Lminus n = C.L n ∩ s ⁻¹' {C.k} := by
  rw [Lminus, required_lang]
  ext z
  constructor
  · rintro ⟨w,hw,hm,rfl⟩
    refine ⟨⟨w,hw,rfl⟩, ?_⟩
    change s (encode C.a C.b C.xi w) = C.k
    rw [C.value w hw.nonempty, if_pos hm]
  · rintro ⟨⟨w,hw,rfl⟩, hk⟩
    change s (encode C.a C.b C.xi w) = C.k at hk
    by_cases hm : .reduced ∈ w
    · exact ⟨w,hw,hm,rfl⟩
    · rw [C.value w hw.nonempty, if_neg hm] at hk
      exact (C.types_distinct hk).elim

theorem singleton_deletion (n : ℕ) : C.Lminus n = C.L n \ {C.longWord n} := by
  ext z
  constructor
  · intro hz
    rw [C.cut_fibre] at hz
    refine ⟨hz.1,?_⟩
    intro he
    change z = C.longWord n at he
    have ht : s z = C.k := hz.2
    rw [he, C.longWord_type] at ht
    exact C.types_distinct ht
  · rintro ⟨⟨w,hw,rfl⟩,hnot⟩
    rw [C.cut_fibre]
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    have hm : .reduced ∈ w := by
      by_contra hn
      exact hnot (congrArg (encode C.a C.b C.xi) ((no_reduced_iff hw).mp hn))
    change s (encode C.a C.b C.xi w) = C.k
    rw [C.value w hw.nonempty, if_pos hm]

theorem nonempty_Lminus {n : ℕ} (hn : 0 < n) : (C.Lminus n).Nonempty :=
  ⟨_, (word_complete C.a C.b C.xi (reducedWord_mem n) le_rfl).2 (reducedWord_has_reduced hn)⟩

theorem full_wordSubst (n : ℕ) : WordSubst (C.L n) s := by
  intro x y _ h
  obtain ⟨l,r,hx,hy⟩ := h
  exact encodedLang_substitutable C.primitive C.pos_a C.same_length C.distinct hx hy

theorem reduced_wordSubst (n : ℕ) : WordSubst (C.Lminus n) s := by
  rw [C.cut_fibre]
  exact filter_wordSubst (C.full_wordSubst n) _

theorem finite_Lminus (n : ℕ) : (C.Lminus n).Finite := by
  rw [C.cut_fibre]
  exact (C.finite_L n).subset Set.inter_subset_left

/-- Both word CFGs have the same finite rule table and only differ
in their initial nonterminal; these measures are on the original
literal RHSs, before any optional binarization. -/
theorem grammar_bounds (n : ℕ) :
    presentationSize C.a C.b C.xi n ≤ (1+5*n)*(2*width C.a C.xi+3) ∧
    ∀ {q : NT} {z : FreeMonoid A}, Derives (table C.a C.b C.xi n) q z →
      ∃ z', Derives (table C.a C.b C.xi n) q z' ∧ z'.length ≤ (2*n+1)*width C.a C.xi :=
  ⟨presentation_bound C.same_length n, thickness_bound C.same_length⟩

theorem missing_only {n : ℕ} {z : FreeMonoid A} :
    z ∈ C.L n \ C.Lminus n ↔ z = C.longWord n := by
  rw [C.singleton_deletion]
  constructor
  · rintro ⟨hz,hn⟩
    by_contra he
    exact hn ⟨hz,he⟩
  · intro he
    subst z
    exact ⟨C.longWord_mem n, fun h => h.2 rfl⟩

theorem char_forced {H : Type*} {op : Set (FreeMonoid A) → H} {lang : H → Set (FreeMonoid A)}
    {n : ℕ} {K K' : Set (FreeMonoid A)}
    (hK : CharSample op lang (C.L n) K) (hK' : CharSample op lang (C.Lminus n) K') :
    C.longWord n ∈ K := by
  have hsub : C.Lminus n ⊆ C.L n := by rw [C.singleton_deletion]; exact fun _ x => x.1
  have hne : (C.L n \ C.Lminus n).Nonempty := ⟨_, C.missing_only.mpr rfl⟩
  obtain ⟨x,hx,hy⟩ := characteristic_exclusion hsub hne hK hK'
  exact C.missing_only.mp hy ▸ hx

theorem lock_forced [Encodable (FreeMonoid A)] {H : Type*}
    {hyp : List (FreeMonoid A) → H} {lang : H → Set (FreeMonoid A)}
    {n : ℕ} (hn : 0 < n) {σ : List (FreeMonoid A)}
    (hσ : SemanticLock hyp lang (C.L n) σ) (hex : TxtExOn hyp lang (C.Lminus n)) :
    C.longWord n ∈ σ := by
  have hsub : C.Lminus n ⊆ C.L n := by rw [C.singleton_deletion]; exact fun _ x => x.1
  have hne : (C.L n \ C.Lminus n).Nonempty := ⟨_, C.missing_only.mpr rfl⟩
  obtain ⟨x,hx,hy⟩ := semantic_lock_exclusion hsub hne (C.nonempty_Lminus hn) hσ hex
  exact C.missing_only.mp hy ▸ hx

end CodeCertificate

variable {S : Type*} [Semigroup S]

private theorem mul_idem_pow (e : M) (he : e*e=e) {j : ℕ} (hj : 0 < j) : e^j=e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  induction m with
  | zero => exact pow_one e
  | succ m ih => rw [pow_succ, ih (Nat.succ_pos _), he]

theorem certificate_of_bad_fibre [Finite S] (K : MinimalIdeal S)
    (t : PosWord A →ₙ* S) (onto : Function.Surjective t) {e : S} (hee : e*e=e)
    (hbad : e ∉ K.carrier) (hcomm : ¬ CommFibre t e) :
    Nonempty (CodeCertificate (extendTyping t)) := by
  classical
  obtain ⟨f,_,hff,hne,hef,hfe⟩ := K.exists_proper_idempotent hee hbad
  obtain ⟨ξ,hξ⟩ := onto f
  unfold CommFibre at hcomm
  push_neg at hcomm
  obtain ⟨u,v,hu,hv,hn⟩ := hcomm
  have hu0 : 0 < u.val.length := Nat.pos_of_ne_zero (fun h => u.property (length_eq_zero.mp h))
  have hv0 : 0 < v.val.length := Nat.pos_of_ne_zero (fun h => v.property (length_eq_zero.mp h))
  let ell := v.val.length+2*u.val.length
  have hEll : 0 < ell := by dsimp [ell]; omega
  have hlim : v.val.length+2*u.val.length ≤ ell*u.val.length := by
    change ell ≤ ell*u.val.length
    simpa using Nat.mul_le_mul_left ell hu0
  obtain ⟨hPr,hB,hLen⟩ := long_blocks u.property v.property hn hlim
  let s := extendTyping t
  let E : WithOne S := (e : WithOne S)
  let F : WithOne S := (f : WithOne S)
  have hE : E*E=E := by change (e : WithOne S)*(e : WithOne S) = e; rw [← WithOne.coe_mul, hee]
  have hF : F*F=F := by change (f : WithOne S)*(f : WithOne S) = f; rw [← WithOne.coe_mul, hff]
  have hEF : E*F=F := by change (e : WithOne S)*(f : WithOne S) = f; rw [← WithOne.coe_mul, hef]
  have hFE : F*E=F := by change (f : WithOne S)*(e : WithOne S) = f; rw [← WithOne.coe_mul, hfe]
  have hsu : s u.val = E := by rw [show s = extendTyping t from rfl, extendTyping_pos, hu]
  have hsv : s v.val = E := by rw [show s = extendTyping t from rfl, extendTyping_pos, hv]
  have hsξ : s ξ.val = F := by rw [show s = extendTyping t from rfl, extendTyping_pos, hξ]
  have hsa : s (u.val^ell*v.val) = E := by
    rw [map_mul,map_pow,hsu,hsv,mul_idem_pow E hE hEll,hE]
  have hsb : s (v.val*u.val^ell) = E := by
    rw [map_mul,map_pow,hsu,hsv,mul_idem_pow E hE hEll,hE]
  refine ⟨⟨u.val^ell*v.val,v.val*u.val^ell,ξ.val,E,F,hPr,?_,?_,hLen,hB,?_,
    hsa,hsb,hsξ,hE,hF,hEF,hFE⟩⟩
  · rw [length_mul]; omega
  · exact Nat.pos_of_ne_zero (fun h => ξ.property (length_eq_zero.mp h))
  · exact fun h => hne (Option.some.inj h).symm

/-- Theorem 4.2. The certificate is chosen before the depth n.
For every n ≥ 1 its two literal CFGs have linear presentation
size and ordinary thickness (grammar_bounds), finite nonempty
typed-substitutable languages, and differ on exactly longWord n.
The two evidence conclusions are char_forced and lock_forced. -/
theorem fixed_alphabet_lower_bound [Finite S] [Nonempty S]
    (t : PosWord A →ₙ* S) (onto : Function.Surjective t) {e : S} (he : e*e=e)
    (hcorner : ¬ (letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x))
    (hcomm : ¬ CommFibre t e) :
    ∃ C : CodeCertificate (extendTyping t), ∀ n : ℕ, 0 < n →
      (C.L n).Finite ∧ (C.Lminus n).Finite ∧ (C.Lminus n).Nonempty ∧
      PositiveWordSubst (C.L n) t ∧ PositiveWordSubst (C.Lminus n) t ∧
      C.Lminus n = C.L n \ {C.longWord n} ∧ C.longWord n ∈ C.L n ∧
      2^n ≤ (C.longWord n).length := by
  obtain ⟨K⟩ := MinimalIdeal.exists_of_finite (S := S)
  have ht := (K.transient_idempotent he).2.1.mpr hcorner
  obtain ⟨C⟩ := certificate_of_bad_fibre K t onto he ht hcomm
  have transfer {L : Set (FreeMonoid A)} (h : WordSubst L (extendTyping t)) :
      PositiveWordSubst L t := by
    intro x y hv
    apply h
    simp [hv]
  exact ⟨C, fun n hn =>
    ⟨C.finite_L n,C.finite_Lminus n,C.nonempty_Lminus hn,transfer (C.full_wordSubst n),
      transfer (C.reduced_wordSubst n),C.singleton_deletion n,C.longWord_mem n,
      C.longWord_exponential n⟩⟩

theorem failure_of_F_certificate [Finite S] (K : MinimalIdeal S)
    (t : PosWord A →ₙ* S) (onto : Function.Surjective t) (h : ¬ FibreCondition K t) :
    Nonempty (CodeCertificate (extendTyping t)) := by
  classical
  unfold FibreCondition at h
  push_neg at h
  obtain ⟨e,hee,ht,hc⟩ := h
  exact certificate_of_bad_fibre K t onto hee ht hc

end P11.FixedTyping.LowerEvidenceWitness
