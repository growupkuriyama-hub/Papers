import KuriyamaMathlib.Paper09.FlatFramePresentation
import KuriyamaMathlib.Paper09.ExactPresentations
import KuriyamaMathlib.CFG.FinitePresentations

/-! Manuscript ex:flat(i), observer part.  The observer `flatObs` records
whether `b` or the tag occurs; `true` is the absorbing type ζ.  Prop ideal
applied to the exact grammar of FlatFramePresentation gives an
`flatObs`-typed strong 1-FCP presentation of `deleted n` (= M♭_n), and the
production and frame lengths are bounded explicitly by a quadratic in n.

The generic part counts the productions of an allowed refinement: each
production is a base production together with one type per nonterminal
occurrence and a type for the left-hand side. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open scoped BigOperators
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

/-- Number of nonterminal occurrences on a right-hand side. -/
def ntCount : List (MixedSymbol N α) → Nat
  | [] => 0
  | Sum.inl _ :: r => ntCount r + 1
  | Sum.inr _ :: r => ntCount r

theorem ntCount_map_inr_append (l : List α) (r : List (MixedSymbol N α)) :
    ntCount (l.map Sum.inr ++ r) = ntCount r := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [ntCount] using ih

/-- Lifts of a right-hand side in which each nonterminal keeps its base label. -/
noncomputable def typedLiftSet (ok : N → M → Prop) [Fintype (AllowedNT ok)] :
    List (MixedSymbol N α) → Finset (List (MixedSymbol (AllowedNT ok) α))
  | [] => {[]}
  | Sum.inr a::r => by
    classical
    exact (typedLiftSet ok r).image (fun t => Sum.inr a::t)
  | Sum.inl A::r => by
    classical
    exact ((Finset.univ : Finset (AllowedNT ok)).filter (fun B => B.val.1 = A)).biUnion
      (fun B => (typedLiftSet ok r).image (fun t => Sum.inl B::t))

theorem typedLiftSet_covers (ok : N → M → Prop) [Fintype (AllowedNT ok)] :
    ∀ r : List (MixedSymbol (AllowedNT ok) α),
      r ∈ typedLiftSet ok (r.map allowedErase)
  | [] => by simp [typedLiftSet]
  | Sum.inr a::r => by
    classical
    simp only [List.map_cons, allowedErase, typedLiftSet]
    exact Finset.mem_image.mpr ⟨r,typedLiftSet_covers ok r,rfl⟩
  | Sum.inl B::r => by
    classical
    simp only [List.map_cons, allowedErase, typedLiftSet]
    exact Finset.mem_biUnion.mpr ⟨B,by simp,
      Finset.mem_image.mpr ⟨r,typedLiftSet_covers ok r,rfl⟩⟩

theorem typedLiftSet_length (ok : N → M → Prop) [Fintype (AllowedNT ok)] :
    ∀ (r : List (MixedSymbol N α)) (t : List (MixedSymbol (AllowedNT ok) α)),
      t ∈ typedLiftSet ok r → t.length = r.length
  | [], t, ht => by
    simp only [typedLiftSet, Finset.mem_singleton] at ht
    subst t
    rfl
  | Sum.inr a::r, t, ht => by
    classical
    simp only [typedLiftSet] at ht
    obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp ht
    simp [typedLiftSet_length ok r t' ht']
  | Sum.inl A::r, t, ht => by
    classical
    simp only [typedLiftSet] at ht
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp hB
    simp [typedLiftSet_length ok r t' ht']

theorem label_filter_card [Fintype M] (ok : N → M → Prop) [Fintype (AllowedNT ok)]
    [DecidableEq N] (A : N) :
    ((Finset.univ : Finset (AllowedNT ok)).filter (fun B => B.val.1 = A)).card ≤
      Fintype.card M := by
  classical
  have h := Finset.card_le_card_of_injOn (fun B : AllowedNT ok => B.val.2)
    (s := (Finset.univ : Finset (AllowedNT ok)).filter (fun B => B.val.1 = A))
    (t := (Finset.univ : Finset M)) (fun _ _ => by simp) ?_
  · simpa using h
  · intro B hB C hC he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB hC
    apply Subtype.ext
    exact Prod.ext (hB.trans hC.symm) he

theorem typedLiftSet_card [Fintype M] (ok : N → M → Prop) [Fintype (AllowedNT ok)] :
    ∀ r : List (MixedSymbol N α),
      (typedLiftSet ok r).card ≤ Fintype.card M ^ ntCount r
  | [] => by simp [typedLiftSet, ntCount]
  | Sum.inr a::r => by
    classical
    simp only [typedLiftSet, ntCount]
    exact (Finset.card_image_le).trans (typedLiftSet_card ok r)
  | Sum.inl A::r => by
    classical
    simp only [typedLiftSet, ntCount]
    calc _ ≤ ∑ B ∈ (Finset.univ : Finset (AllowedNT ok)).filter (fun B => B.val.1 = A),
          ((typedLiftSet ok r).image (fun t => Sum.inl B::t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ B ∈ (Finset.univ : Finset (AllowedNT ok)).filter (fun B => B.val.1 = A),
          Fintype.card M ^ ntCount r := by
          apply Finset.sum_le_sum
          intro B _
          exact (Finset.card_image_le).trans (typedLiftSet_card ok r)
      _ = ((Finset.univ : Finset (AllowedNT ok)).filter (fun B => B.val.1 = A)).card *
          Fintype.card M ^ ntCount r := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card M * Fintype.card M ^ ntCount r :=
          Nat.mul_le_mul_right _ (label_filter_card ok A)
      _ = Fintype.card M ^ (ntCount r + 1) := by ring

theorem productionLength_union_le {β : Type _} [DecidableEq β]
    (P Q : Finset (β × List (MixedSymbol β α))) :
    productionLength (P ∪ Q) ≤ productionLength P + productionLength Q := by
  unfold productionLength
  have h := Finset.sum_union_inter (s₁ := P) (s₂ := Q) (f := fun p => p.2.length + 1)
  omega

theorem productionLength_biUnion_le {β γ : Type _} [DecidableEq β] [DecidableEq γ]
    (P : Finset γ) (f : γ → Finset (β × List (MixedSymbol β α))) :
    productionLength (P.biUnion f) ≤ ∑ p ∈ P, productionLength (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [productionLength]
  | insert p P hp ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hp]
    exact (productionLength_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem productionLength_le_card_mul {β : Type _}
    (P : Finset (β × List (MixedSymbol β α))) (ρ : Nat)
    (h : ∀ p ∈ P, p.2.length ≤ ρ) :
    productionLength P ≤ P.card * (ρ + 1) := by
  unfold productionLength
  have := Finset.sum_le_card_nsmul P (fun p => p.2.length + 1) (ρ+1)
    (fun p hp => Nat.add_le_add_right (h p hp) 1)
  simpa [smul_eq_mul] using this

/-- An allowed refinement has a finite exact production set whose total
length is at most `|M|^(d+1)` times that of a base cover, when every base
right-hand side has at most `d` nonterminal occurrences. -/
theorem allowed_production_length_bound [Fintype M] [Nonempty M]
    (R : MixedRules N α) (obs : Word α → M) (e : M) (mul : M → M → M)
    (ok : N → M → Prop) [Fintype (AllowedNT ok)]
    (P : Finset (N × List (MixedSymbol N α)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P)
    (d : Nat) (hd : ∀ p ∈ P, ntCount p.2 ≤ d) :
    ∃ P' : Finset (AllowedNT ok × List (MixedSymbol (AllowedNT ok) α)),
      (∀ A rhs, (A,rhs) ∈ P' ↔ allowedRules R obs e mul ok A rhs) ∧
      productionLength P' ≤ Fintype.card M ^ (d+1) * productionLength P := by
  classical
  let piece : N × List (MixedSymbol N α) →
      Finset (AllowedNT ok × List (MixedSymbol (AllowedNT ok) α)) := fun p =>
    ((Finset.univ : Finset (AllowedNT ok)).filter (fun A => A.val.1 = p.1)) ×ˢ
      typedLiftSet ok p.2
  let Q := P.biUnion piece
  let P' := Q.filter (fun q => allowedRules R obs e mul ok q.1 q.2)
  have hcov : ∀ A rhs, allowedRules R obs e mul ok A rhs → (A,rhs) ∈ Q := by
    intro A rhs hr
    refine Finset.mem_biUnion.mpr ⟨(A.val.1,rhs.map allowedErase),hP _ _ hr.1,?_⟩
    exact Finset.mem_product.mpr ⟨by simp,typedLiftSet_covers ok rhs⟩
  refine ⟨P',?_,?_⟩
  · intro A rhs
    simp only [P', Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hcov A rhs h,h⟩⟩
  · have hpos : 1 ≤ Fintype.card M := Fintype.card_pos
    have hpiece : ∀ p ∈ P, productionLength (piece p) ≤
        Fintype.card M ^ (d+1) * (p.2.length + 1) := by
      intro p hp
      have hl : ∀ q ∈ piece p, q.2.length ≤ p.2.length := by
        intro q hq
        exact (typedLiftSet_length ok p.2 q.2 (Finset.mem_product.mp hq).2).le
      have hc : (piece p).card ≤ Fintype.card M ^ (d+1) := by
        simp only [piece, Finset.card_product]
        calc _ ≤ Fintype.card M * Fintype.card M ^ ntCount p.2 :=
              Nat.mul_le_mul (label_filter_card ok p.1) (typedLiftSet_card ok p.2)
          _ ≤ Fintype.card M * Fintype.card M ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (hd p hp))
          _ = Fintype.card M ^ (d+1) := by ring
      exact (productionLength_le_card_mul _ _ hl).trans (Nat.mul_le_mul_right _ hc)
    calc productionLength P' ≤ productionLength Q := by
          unfold productionLength
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ p ∈ P, productionLength (piece p) := productionLength_biUnion_le P piece
      _ ≤ ∑ p ∈ P, Fintype.card M ^ (d+1) * (p.2.length + 1) :=
          Finset.sum_le_sum hpiece
      _ = Fintype.card M ^ (d+1) * productionLength P := by
          rw [productionLength, Finset.mul_sum]

end KuriyamaMathlib

namespace KuriyamaMathlib.FlatDeletion
open LeanCfgProject.TCS1
open scoped BigOperators

/-- The observer s♭: `true` iff `b` or the tag occurs. -/
def flatObs : WordObservation Letter Bool where
  eval w := w.any (fun c => c != Letter.a)
  identity := false
  mul := (· || ·)
  eval_nil := rfl
  eval_append := by
    intro x y
    simp [List.any_append]
  onto := by
    intro m
    cases m
    · exact ⟨[],rfl⟩
    · exact ⟨[Letter.b],rfl⟩

theorem flatObs_false_iff (w : Word Letter) :
    flatObs.eval w = false ↔ ∀ c ∈ w, c = Letter.a := by
  simp [flatObs]

theorem flatObs_ideal : TwoSidedIdeal flatObs ({true} : Set Bool) := by
  intro a b c hb
  have hb' : b = true := hb
  subst hb'
  simp [flatObs]

theorem flatObs_tag (i : Nat) : flatObs.eval (tagWord i) = true := by
  simp [flatObs, tagWord]

theorem flatFrame_forces (n : Nat) (A : FlatNT n) (hA : A ∉ ({none} : Set (FlatNT n)))
    (c : Context Letter) (hc : c ∈ ({flatFrame n A} : Set (Context Letter))) :
    ForcesIdeal flatObs ({true} : Set Bool) c := by
  have hc' : c = flatFrame n A := hc
  subst hc'
  cases A with
  | none => exact False.elim (hA rfl)
  | some A =>
    intro b
    change ((flatObs.eval (tagWord A.val) || b) || flatObs.eval []) ∈ ({true} : Set Bool)
    rw [flatObs_tag]
    simp

private theorem removed_replicate (n : Nat) :
    removed n = List.replicate (2 ^ n) Letter.a := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  unfold removed flatPrefix
  rw [← List.replicate_succ']
  congr 1
  omega

theorem flat_untyped_part (n : Nat) :
    language n \ {x | flatObs.eval x ∈ ({true} : Set Bool)} = {removed n} := by
  ext w
  constructor
  · rintro ⟨hw,ht⟩
    have hf : flatObs.eval w = false := by
      cases h : flatObs.eval w
      · rfl
      · exact False.elim (ht h)
    have ha := (flatObs_false_iff w).mp hf
    rcases hw with hw | ⟨i,_,v,_,rfl⟩
    · change w = removed n
      rw [removed_replicate]
      exact List.eq_replicate_iff.mpr ⟨hw.1,ha⟩
    · have := ha Letter.tag (by simp [tagWord])
      exact False.elim (by cases this)
  · intro hw
    have hw' : w = removed n := hw
    subst hw'
    rw [removed_replicate]
    refine ⟨Or.inl ⟨by simp,by simp⟩,?_⟩
    intro ht
    have hf : flatObs.eval (List.replicate (2 ^ n) Letter.a) = false :=
      (flatObs_false_iff _).mpr (fun c hc => (List.mem_replicate.mp hc).2)
    have ht' : flatObs.eval (List.replicate (2 ^ n) Letter.a) = true := ht
    rw [hf] at ht'
    cases ht'

abbrev FlatIdealNT (n : Nat) := IdealNT ({none} : Set (FlatNT n)) ({true} : Set Bool)

noncomputable instance (n : Nat) : Fintype (FlatIdealNT n) := Fintype.ofFinite _

def flatIdealRules (n : Nat) : MixedRules (FlatIdealNT n) Letter :=
  idealRules (flatRules n) {none} flatObs {true}

def flatIdealInitial (n : Nat) : Set (FlatIdealNT n) :=
  idealInitial {none} {true}

noncomputable def flatIdealFrames (n : Nat) : FlatIdealNT n → Finset (Context Letter) :=
  fun A => {flatFrame n A.val.1}

theorem flatIdeal_language (n : Nat) :
    grammarLanguage (flatIdealRules n) (flatIdealInitial n) = deleted n := by
  unfold flatIdealRules flatIdealInitial
  rw [ideal_language (flatRules n) {none} flatObs {true}
    (fun A rhs hr B hB => by
      have hB' : B = none := hB
      subst hB'
      exact flatRules_start_absent n A rhs hr),
    flatRules_language, ideal_eq_delete flatObs {true} _ _ (flat_untyped_part n)]
  rfl

/-- ex:flat(i): the s♭-typed strong 1-FCP. -/
theorem flatIdeal_strong (n : Nat) (A : FlatIdealNT n) :
    LeastClosedLanguage (flatIdealRules n) A =
      exemplars (grammarLanguage (flatIdealRules n) (flatIdealInitial n))
        (↑(flatIdealFrames n A) : Set (Context Letter)) ∩ fiber flatObs.eval A.val.2 := by
  have h := ideal_frame_strong (flatRules n) {none} flatObs {true}
    (fun A => {flatFrame n A})
    (fun A rhs hr B hB => by
      have hB' : B = none := hB
      subst hB'
      exact flatRules_start_absent n A rhs hr)
    flatObs_ideal (flatFrame_forces n) (flatRules_exact_frames n) A
  simpa [flatIdealRules, flatIdealInitial, flatIdealFrames] using h

theorem flatIdeal_typed (n : Nat) :
    RuleFiberConsistent (flatIdealRules n) flatObs.eval (fun A => A.val.2) :=
  ideal_rules_typed _ _ _ _

theorem flatIdeal_nt_card (n : Nat) : Fintype.card (FlatIdealNT n) ≤ 2 * (n+2) := by
  have h := ideal_nt_card (N := FlatNT n) (M := Bool) {none} {true}
  simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- Explicit cover of the base productions of ex:flat(i). -/
def flatBaseProductions (n : Nat) :
    Finset (FlatNT n × List (MixedSymbol (FlatNT n) Letter)) :=
  {(none,[Sum.inl (some (Fin.last n))])} ∪
  (Finset.univ.image (fun B : Fin (n+1) => (none,taggedRhs n B))) ∪
  {(some 0,[Sum.inr Letter.a]),(some 0,[Sum.inr Letter.b])} ∪
  (Finset.univ.image (fun B : Fin n =>
    ((some B.succ : FlatNT n),[Sum.inl (some B.castSucc),Sum.inl (some B.castSucc)])))

theorem flatBase_covers (n : Nat) (A : FlatNT n)
    (rhs : List (MixedSymbol (FlatNT n) Letter)) (hr : flatRules n A rhs) :
    (A,rhs) ∈ flatBaseProductions n := by
  unfold flatBaseProductions
  cases A with
  | none =>
    rcases hr with rfl | ⟨B,rfl⟩
    · simp
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨B,rfl⟩))
  | some A =>
    rcases hr with ⟨h0,rfl | rfl⟩ | ⟨B,hAB,rfl⟩
    · have hA : A = 0 := Fin.ext (by simpa using h0)
      subst hA
      simp
    · have hA : A = 0 := Fin.ext (by simpa using h0)
      subst hA
      simp
    · have hB : B.val < n := by have := A.isLt; omega
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      refine Or.inr ⟨⟨B.val,hB⟩,?_⟩
      have h1 : (⟨B.val,hB⟩ : Fin n).succ = A := Fin.ext (by simp [hAB])
      have h2 : (⟨B.val,hB⟩ : Fin n).castSucc = B := Fin.ext (by simp)
      rw [h1,h2]

theorem flatBase_sound (n : Nat) (p : FlatNT n × List (MixedSymbol (FlatNT n) Letter))
    (hp : p ∈ flatBaseProductions n) : flatRules n p.1 p.2 ∧ ntCount p.2 ≤ 2 := by
  unfold flatBaseProductions at hp
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert] at hp
  rcases hp with ((rfl | ⟨B,rfl⟩) | (rfl | rfl)) | ⟨B,rfl⟩
  · exact ⟨Or.inl rfl,by simp [ntCount]⟩
  · refine ⟨Or.inr ⟨B,rfl⟩,?_⟩
    simp only [taggedRhs, ntCount_map_inr_append]
    simp [ntCount]
  · exact ⟨Or.inl ⟨by simp,Or.inl rfl⟩,by simp [ntCount]⟩
  · exact ⟨Or.inl ⟨by simp,Or.inr rfl⟩,by simp [ntCount]⟩
  · exact ⟨Or.inr ⟨B.castSucc,by simp,rfl⟩,by simp [ntCount]⟩

theorem flatBase_card (n : Nat) : (flatBaseProductions n).card ≤ 2*n+4 := by
  unfold flatBaseProductions
  have h1 := Finset.card_union_le
    ({(none,[Sum.inl (some (Fin.last n))])} ∪
      (Finset.univ.image (fun B : Fin (n+1) => ((none : FlatNT n),taggedRhs n B))) ∪
      {((some 0 : FlatNT n),[Sum.inr Letter.a]),(some 0,[Sum.inr Letter.b])})
    (Finset.univ.image (fun B : Fin n =>
      ((some B.succ : FlatNT n),[Sum.inl (some B.castSucc),Sum.inl (some B.castSucc)])))
  have h2 := Finset.card_union_le
    ({((none : FlatNT n),[Sum.inl (some (Fin.last n))])} ∪
      (Finset.univ.image (fun B : Fin (n+1) => ((none : FlatNT n),taggedRhs n B))))
    {((some 0 : FlatNT n),[Sum.inr Letter.a]),(some 0,[Sum.inr Letter.b])}
  have h3 := Finset.card_union_le
    {((none : FlatNT n),[Sum.inl (some (Fin.last n))])}
    (Finset.univ.image (fun B : Fin (n+1) => ((none : FlatNT n),taggedRhs n B)))
  have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (n+1))))
    (f := fun B : Fin (n+1) => ((none : FlatNT n),taggedRhs n B))
  have h5 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
    (f := fun B : Fin n =>
      ((some B.succ : FlatNT n),[Sum.inl (some B.castSucc),Sum.inl (some B.castSucc)]))
  have h6 := Finset.card_insert_le ((some 0 : FlatNT n),[Sum.inr Letter.a])
    {((some 0 : FlatNT n),[Sum.inr Letter.b])}
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h4 h5 h6 h3
  omega

theorem flatBase_length (n : Nat) :
    productionLength (flatBaseProductions n) ≤ (2*n+4) * (n+4) := by
  refine (productionLength_le_card_mul _ (n+3) ?_).trans
    (Nat.mul_le_mul_right _ (flatBase_card n))
  intro p hp
  exact flatRules_rhs_bound n p.1 p.2 (flatBase_sound n p hp).1

/-- ex:flat(i): explicit O(n²) total length of the s♭-typed presentation. -/
theorem flatIdeal_production_length (n : Nat) :
    ∃ P : Finset (FlatIdealNT n × List (MixedSymbol (FlatIdealNT n) Letter)),
      (∀ A rhs, (A,rhs) ∈ P ↔ flatIdealRules n A rhs) ∧
      productionLength P ≤ 8 * ((2*n+4) * (n+4)) := by
  obtain ⟨P,hP,hl⟩ := allowed_production_length_bound (flatRules n) flatObs.eval
    flatObs.identity flatObs.mul (idealAllowed ({none} : Set (FlatNT n)) ({true} : Set Bool))
    (flatBaseProductions n) (flatBase_covers n) 2 (fun p hp => (flatBase_sound n p hp).2)
  refine ⟨P,hP,?_⟩
  simp only [Fintype.card_bool] at hl
  exact hl.trans (Nat.mul_le_mul (by norm_num) (flatBase_length n))

theorem flatIdeal_frame_length (n : Nat) :
    frameLength (flatIdealFrames n) ≤ 2 * (n+2) * (n+3) := by
  unfold frameLength flatIdealFrames
  have hle : ∀ A : FlatIdealNT n,
      (∑ c ∈ ({flatFrame n A.val.1} : Finset (Context Letter)),
        (c.1.length + c.2.length + 1)) ≤ n+3 := by
    intro A
    rw [Finset.sum_singleton]
    have := flatRules_frame_length n A.val.1
    omega
  calc _ ≤ ∑ _A : FlatIdealNT n, (n+3) := Finset.sum_le_sum (fun A _ => hle A)
    _ = Fintype.card (FlatIdealNT n) * (n+3) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 2 * (n+2) * (n+3) := Nat.mul_le_mul_right _ (flatIdeal_nt_card n)

/-- ex:flat(i), assembled: M♭_n has an s♭-typed strong 1-FCP presentation
(one context per nonterminal, of length at most n+2) of total length
at most 18(n+4)². -/
theorem flat_ideal_presentation (n : Nat) :
    grammarLanguage (flatIdealRules n) (flatIdealInitial n) = deleted n ∧
    RuleFiberConsistent (flatIdealRules n) flatObs.eval (fun A => A.val.2) ∧
    (∀ A, LeastClosedLanguage (flatIdealRules n) A =
      exemplars (grammarLanguage (flatIdealRules n) (flatIdealInitial n))
        (↑(flatIdealFrames n A) : Set (Context Letter)) ∩ fiber flatObs.eval A.val.2) ∧
    (∀ A, (flatIdealFrames n A).card = 1) ∧
    (∀ A, ∀ c ∈ flatIdealFrames n A, c.1.length + c.2.length ≤ n+2) ∧
    ∃ P : Finset (FlatIdealNT n × List (MixedSymbol (FlatIdealNT n) Letter)),
      (∀ A rhs, (A,rhs) ∈ P ↔ flatIdealRules n A rhs) ∧
      productionLength P + frameLength (flatIdealFrames n) ≤ 18 * (n+4)^2 := by
  obtain ⟨P,hP,hl⟩ := flatIdeal_production_length n
  have hf := flatIdeal_frame_length n
  refine ⟨flatIdeal_language n,flatIdeal_typed n,flatIdeal_strong n,
    fun A => by simp [flatIdealFrames],?_,P,hP,?_⟩
  · intro A c hc
    have hc' : c = flatFrame n A.val.1 := by simpa [flatIdealFrames] using hc
    subst hc'
    exact flatRules_frame_length n A.val.1
  · nlinarith

end KuriyamaMathlib.FlatDeletion
