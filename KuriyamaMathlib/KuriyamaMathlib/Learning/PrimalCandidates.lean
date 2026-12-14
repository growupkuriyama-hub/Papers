import KuriyamaMathlib.Learning.DualStableStage
import KuriyamaMathlib.Learning.PrimalDataBound

/-! Finite typed primal candidates (KY2017 Algorithm 2, as stated in
Paper 09). The reset data fixes the label type and terminal tuples;
only the context tests change between resets. Nonempty homogeneous
kernels determine their type, even without a finite ambient observer. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u z v
variable {α : Type u} {M : Type z} [DecidableEq α]

def PrimalNT (D : Finset (Word α)) (obs : Word α → M) (k : Nat) :=
  { A : Finset (Word α) × M //
    A.1 ⊆ allSampleFactors D ∧ A.1.Nonempty ∧ A.1.card ≤ k ∧
    (↑A.1 : Set (Word α)) ⊆ fiber obs A.2 }

def primalKernel {D : Finset (Word α)} {obs : Word α → M} {k : Nat}
    (A : PrimalNT D obs k) : Finset (Word α) := A.val.1

def primalType {D : Finset (Word α)} {obs : Word α → M} {k : Nat}
    (A : PrimalNT D obs k) : M := A.val.2

theorem primalKernel_injective (D : Finset (Word α)) (obs : Word α → M) (k : Nat) :
    Function.Injective (@primalKernel α M _ D obs k) := by
  intro A B he
  apply Subtype.ext
  apply Prod.ext
  · exact he
  · obtain ⟨w,hw⟩ := A.property.2.1
    have ha : obs w=A.val.2 := A.property.2.2.2 hw
    have hbmem : w ∈ B.val.1 := by
      change w ∈ primalKernel B
      rw [← he]
      exact hw
    have hb : obs w=B.val.2 := B.property.2.2.2 hbmem
    exact ha.symm.trans hb

noncomputable instance primalNTFintype (D : Finset (Word α)) (obs : Word α → M)
    (k : Nat) : Fintype (PrimalNT D obs k) := by
  classical
  let f : PrimalNT D obs k → {K // K ∈ (allSampleFactors D).powerset} :=
    fun A => ⟨A.val.1,Finset.mem_powerset.mpr A.property.1⟩
  exact Fintype.ofInjective f (fun A B he =>
    primalKernel_injective D obs k (congrArg Subtype.val he))

theorem primalNT_card (D : Finset (Word α)) (obs : Word α → M) (k : Nat) :
    Fintype.card (PrimalNT D obs k) ≤ (allSampleFactors D).card^k :=
  small_kernel_labels_card _ primalKernel k (fun A => A.property.1)
    (fun A => A.property.2.1) (fun A => A.property.2.2.1)
    (primalKernel_injective D obs k)

def PrimalCandidate (D : Finset (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (A : PrimalNT D obs k) (rhs : List (MixedSymbol (PrimalNT D obs k) α)) : Prop :=
  primalType A = rhsType obs primalType e mul rhs ∧
  ∃ parts : List (Word α × PrimalNT D obs k), ∃ last : Word α,
    parts.length ≤ r ∧ rhs=tupleRhs parts last ∧
    ∃ w ∈ D, TupleOccurs (terminalBlocks parts last) w

def PrimalStageRules (D : Finset (Word α)) (J : Set (Context α))
    (L : Set (Word α)) (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) :
    MixedRules (PrimalNT D obs k) α :=
  fun A rhs => PrimalCandidate D r k obs e mul A rhs ∧
    J ∩ frames L (↑(primalKernel A)) ⊆
      frames L (rhsSet (fun B => ↑(primalKernel B)) rhs)

def primalStageInitial (D : Finset (Word α)) (L : Set (Word α))
    (k : Nat) (obs : Word α → M) : Set (PrimalNT D obs k) :=
  {A | (↑(primalKernel A) : Set (Word α)) ⊆ L}

theorem primalStage_typed (D : Finset (Word α)) (J : Set (Context α))
    (L : Set (Word α)) (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y)) :
    RuleFiberConsistent (PrimalStageRules D J L r k obs e mul) obs primalType :=
  ruleFiberConsistent_of_types _ obs primalType e mul hnil happend
    (fun _ _ hr => hr.1.1)

theorem tupleOccurs_total_length {blocks : List (Word α)} {w : Word α}
    (h : TupleOccurs blocks w) : (blocks.map List.length).sum ≤ w.length := by
  induction blocks generalizing w with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨p,q,he,ht⟩ := h
    have hh := ih ht
    rw [he]
    simp only [List.map_cons,List.sum_cons,List.length_append]
    omega

theorem tupleRhs_total_length {N : Type v} (parts : List (Word α × N)) (last : Word α) :
    (tupleRhs parts last).length =
      parts.length + ((terminalBlocks parts last).map List.length).sum := by
  induction parts with
  | nil => simp [tupleRhs,terminalBlocks]
  | cons p ps ih =>
    rcases p with ⟨w,A⟩
    simp only [tupleRhs,List.length_append,List.length_map,List.length_cons,
      terminalBlocks,List.map_cons,List.cons_append,List.sum_cons] at *
    omega

theorem primalStage_rhs_length (D : Finset (Word α)) (J : Set (Context α))
    (L : Set (Word α)) (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M)
    (A : PrimalNT D obs k) (rhs : List (MixedSymbol (PrimalNT D obs k) α))
    (hr : PrimalStageRules D J L r k obs e mul A rhs) :
    rhs.length ≤ sampleSize D+r := by
  obtain ⟨parts,last,hp,he,w,hw,hocc⟩ := hr.1.2
  have hlen := tupleOccurs_total_length hocc
  have hcharge := sample_word_charge D w hw
  rw [he,tupleRhs_total_length]
  omega

theorem reset_primal_covers (D : Finset (Word α)) (J : Set (Context α))
    (L : Set (Word α)) (r k : Nat) (hk : 1 ≤ k)
    (hD : (↑D : Set (Word α)) ⊆ L)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y)) :
    (↑D : Set (Word α)) ⊆ grammarLanguage (PrimalStageRules D J L r k obs e mul)
      (primalStageInitial D L k obs) := by
  classical
  intro w hw
  have hwF : w ∈ allSampleFactors D := by
    by_cases he : w=[]
    · subst w
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((sampleFactors_spec D w).mpr
        ⟨he,w,hw,[],[],by simp⟩)
  let A : PrimalNT D obs k := ⟨({w},obs w),by
    refine ⟨?_,⟨w,by simp⟩,by simpa using hk,?_⟩
    · intro v hv
      have he : v=w := Finset.mem_singleton.mp hv
      exact he.symm ▸ hwF
    · intro v hv
      have he : v=w := by simpa using hv
      exact congrArg obs he⟩
  have hK : (↑(primalKernel A) : Set (Word α)) = {w} := by
    simp [primalKernel,A]
  have hr : PrimalStageRules D J L r k obs e mul A (w.map Sum.inr) := by
    refine ⟨⟨?_,⟨[],w,Nat.zero_le _,rfl,w,hw,[],[],by simp,trivial⟩⟩,?_⟩
    · exact (rhsType_literal obs e mul hnil happend primalType w).symm
    · intro c hc v hv
      have he := literal_realizes_unique _ w v hv
      subst v
      exact hc.2 w (by rw [hK]; rfl)
  refine ⟨A,?_,leastClosed_closed _ A ⟨_,hr,literal_rhs_realizes _ w⟩⟩
  change (↑(primalKernel A) : Set (Word α)) ⊆ L
  rw [hK]
  intro v hv
  have he : v=w := hv
  exact he.symm ▸ hD hw

theorem primal_stage_stable_sound (D : Finset (Word α)) (L : Set (Word α))
    (J : Nat → Set (Context α)) (r k i : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hmono : Monotone J) (hcover : ∀ c ∈ ContextsOf L, ∃ t, c ∈ J t)
    (hs : ∀ t ≥ i, PrimalStageRules D (J t) L r k obs e mul =
      PrimalStageRules D (J i) L r k obs e mul)
    (hcomplete : L ⊆ grammarLanguage (PrimalStageRules D (J i) L r k obs e mul)
      (primalStageInitial D L k obs)) :
    grammarLanguage (PrimalStageRules D (J i) L r k obs e mul)
      (primalStageInitial D L k obs)=L ∧
    SoundPrefixedPoint (PrimalStageRules D (J i) L r k obs e mul)
      (primalStageInitial D L k obs) (fun A => closure L (↑(primalKernel A))) ∧
    SoundPrefixedPoint (PrimalStageRules D (J i) L r k obs e mul)
      (primalStageInitial D L k obs)
      (fun A => typedClosure L (↑(primalKernel A)) obs (primalType A)) := by
  apply stable_primal_sound (PrimalStageRules D (J i) L r k obs e mul)
    (primalStageInitial D L k obs) L obs primalType
    (fun A : PrimalNT D obs k => (↑(primalKernel A) : Set (Word α))) J i
  · intro A
    obtain ⟨w,hw⟩ := A.property.2.1
    exact ⟨w,hw⟩
  · exact hmono
  · exact hcover
  · intro t ht A rhs hr
    have hrt : PrimalStageRules D (J t) L r k obs e mul A rhs := by
      rw [hs t ht]
      exact hr
    exact hrt.2
  · exact fun _ h => h
  · exact hcomplete
  · exact primalStage_typed D (J i) L r k obs e mul hnil happend
  · exact fun A => A.property.2.2.2

end KuriyamaMathlib
