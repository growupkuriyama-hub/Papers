import P13.PositiveBinaryForm
import P13.FanOneSize
import P13.IndependentGoodMCFGLowerBound
import P13.NativeOrdinaryCharacter
import P13.WordOperator
import P13.ShortReaching

/-! Lemma "A binary form with short yields" with its full size, and
Proposition "One word operator for all hole bounds", both in the edition
of 24 December 2026. The source CFG has arbitrary rank and may have
empty right sides. -/
namespace P13.BinaryPresentation
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OriginalThickness P13.MCFG P13.TupleContext
open P13.Completion P13.Lower P13.Observation P13.MCFG.TupleLearning.NativeLearner

section Explicit
variable {N A : Type*} [Fintype N] [Fintype A]

/-- The three rule forms A→a, A→B, A→BC. -/
def IsRule (B : BinaryCFG N A) : N×List (A⊕N) → Prop := fun r =>
  (∃ a, B.terminal r.1 a ∧ r.2=[.inl a]) ∨ (∃ Y, B.single r.1 Y ∧ r.2=[.inr Y]) ∨
    ∃ Y Z, B.pair r.1 Y Z ∧ r.2=[.inr Y,.inr Z]

private abbrev Index (N A : Type*) := (N×A)⊕((N×N)⊕(N×N×N))

private def body : Index N A → N×List (A⊕N)
  | .inl (X,a) => (X,[.inl a])
  | .inr (.inl (X,Y)) => (X,[.inr Y])
  | .inr (.inr (X,Y,Z)) => (X,[.inr Y,.inr Z])

/-- The finite rule table of a binary CFG with one start symbol. -/
noncomputable def explicit (B : BinaryCFG N A) (start : N) : GeneralCFG N A := by
  classical
  exact ⟨{start},(Finset.univ.image body).filter (IsRule B)⟩

theorem mem_rules (B : BinaryCFG N A) (start : N) (r : N×List (A⊕N)) :
    r∈(explicit B start).rules ↔ IsRule B r := by
  classical
  unfold explicit
  rw [Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply Finset.mem_image.mpr
  rcases r with ⟨X,xs⟩
  rcases h with ⟨a,_,h⟩|⟨Y,_,h⟩|⟨Y,Z,_,h⟩
  · exact ⟨.inl (X,a),Finset.mem_univ _,Prod.ext rfl h.symm⟩
  · exact ⟨.inr (.inl (X,Y)),Finset.mem_univ _,Prod.ext rfl h.symm⟩
  · exact ⟨.inr (.inr (X,Y,Z)),Finset.mem_univ _,Prod.ext rfl h.symm⟩

theorem positive_rules (B : BinaryCFG N A) (start : N) : FanOne.PositiveRules (explicit B start) := by
  intro r hr h
  rcases (mem_rules B start r).mp hr with ⟨_,_,he⟩|⟨_,_,he⟩|⟨_,_,_,he⟩ <;> simp [h] at he

theorem rank_two (B : BinaryCFG N A) (start : N) : RankAtMost (explicit B start) 2 := by
  intro r hr
  rw [←FanOne.children_rank]
  rcases (mem_rules B start r).mp hr with ⟨_,_,he⟩|⟨_,_,he⟩|⟨_,_,_,he⟩ <;>
    rw [he] <;> simp [FanOne.children]

variable {B : BinaryCFG N A} {start : N}

theorem parse_of_binary {X : N} (p : B.Parse X) : (explicit B start).Parse [.inr X] p.yield := by
  induction p with
  | @leaf X a h =>
    exact parse_singleton ((mem_rules B start (X,[.inl a])).mpr (.inl ⟨a,h,rfl⟩)) (.letter .nil)
  | @unit X Y h p ih =>
    exact parse_singleton ((mem_rules B start (X,[.inr Y])).mpr (.inr (.inl ⟨Y,h,rfl⟩))) ih
  | @fork X Y Z h p q ihp ihq =>
    exact parse_singleton ((mem_rules B start (X,[.inr Y,.inr Z])).mpr (.inr (.inr ⟨Y,Z,h,rfl⟩)))
      (ihp.append ihq)

private def Reads (B : BinaryCFG N A) : List (A⊕N) → List A → Prop
  | [],w => w=[]
  | .inl a::xs,w => ∃ v, w=a::v ∧ Reads B xs v
  | .inr X::xs,w => ∃ (p : B.Parse X) (v : List A), w=p.yield++v ∧ Reads B xs v

private theorem reads_of_parse {xs : List (A⊕N)} {w : List A} (h : (explicit B start).Parse xs w) :
    Reads B xs w := by
  induction h with
  | nil => rfl
  | letter _ ih => exact ⟨_,rfl,ih⟩
  | @step X rhs rs u v hr _ _ ih₁ ih₂ =>
    rcases (mem_rules B start (X,rhs)).mp hr with ⟨a,ha,he⟩|⟨Y,hY,he⟩|⟨Y,Z,hYZ,he⟩
    · change rhs=_ at he
      subst he
      obtain ⟨u',hu,hn⟩ := ih₁
      have hn' : u'=[] := hn
      subst hn'
      subst hu
      exact ⟨.leaf ha,v,rfl,ih₂⟩
    · change rhs=_ at he
      subst he
      obtain ⟨p,u',hu,hn⟩ := ih₁
      have hn' : u'=[] := hn
      subst hn'
      subst hu
      exact ⟨.unit hY p,v,by simp [BinaryCFG.Parse.yield],ih₂⟩
    · change rhs=_ at he
      subst he
      obtain ⟨p,u',hu,q,u'',hu',hn⟩ := ih₁
      have hn' : u''=[] := hn
      subst hn'
      subst hu'
      subst hu
      exact ⟨.fork hYZ p q,v,by simp [BinaryCFG.Parse.yield],ih₂⟩

theorem binary_of_parse {X : N} {w : List A} (h : (explicit B start).Parse [.inr X] w) :
    ∃ p : B.Parse X, p.yield=w := by
  obtain ⟨p,v,hw,hv⟩ := reads_of_parse h
  have hv' : v=[] := hv
  subst hv'
  exact ⟨p,by rw [hw,List.append_nil]⟩

theorem explicit_lang (hStart : B.initial={start}) : (explicit B start).lang=B.lang := by
  have mem (X : N) : X∈(explicit B start).initial ↔ X=start := Finset.mem_singleton
  ext w
  constructor
  · rintro ⟨X,hX,u,hu,rfl⟩
    obtain ⟨p,hp⟩ := binary_of_parse hu
    exact ⟨X,by rw [hStart]; exact (mem X).mp hX,p,by rw [hp]⟩
  · rintro ⟨X,hX,p,rfl⟩
    rw [hStart] at hX
    exact ⟨X,(mem X).mpr hX,_,parse_of_binary p,rfl⟩

private theorem later_parse {r : (explicit B start).RuleName} {V : N} {ss : List (A⊕N)} {t w : List A}
    (ht : (explicit B start).Parse [.inr V] t) (h : Uses (explicit B start) r ss w) :
    Uses (explicit B start) r (.inr V::ss) (t++w) := by
  cases ht with
  | step hR p q =>
    cases q
    rw [List.append_nil]
    exact .later hR p h

private theorem uses_in_context {r : (explicit B start).RuleName} {X Z : N} (c : B.ParseContext X Z)
    {w : List A} (h : Uses (explicit B start) r [.inr X] w) :
    Uses (explicit B start) r [.inr Z] (c.prefixWord++w++c.suffixWord) := by
  induction c with
  | hole => simpa [ParseContext.prefixWord,ParseContext.suffixWord] using h
  | @unit Y Z hr c ih =>
    have hb := Uses.body (ss:=[]) (v:=[]) ((mem_rules B start (Y,[.inr Z])).mpr (.inr (.inl ⟨Z,hr,rfl⟩)))
      ih .nil
    simpa [ParseContext.prefixWord,ParseContext.suffixWord] using hb
  | @left Y Z V hr c t ih =>
    have h1 : Uses (explicit B start) r ([.inr Z]++[.inr V]) ((c.prefixWord++w++c.suffixWord)++t.yield) :=
      Uses.append_parse ih (parse_of_binary t)
    have hb := Uses.body (ss:=[]) (v:=[])
      ((mem_rules B start (Y,[.inr Z,.inr V])).mpr (.inr (.inr ⟨Z,V,hr,rfl⟩))) h1 .nil
    simpa [ParseContext.prefixWord,ParseContext.suffixWord,List.append_assoc] using hb
  | @right Y Z V hr t c ih =>
    have h1 : Uses (explicit B start) r (.inr Z::[.inr V]) (t.yield++(c.prefixWord++w++c.suffixWord)) := by
      exact later_parse (parse_of_binary t) ih
    have hb := Uses.body (ss:=[]) (v:=[])
      ((mem_rules B start (Y,[.inr Z,.inr V])).mpr (.inr (.inr ⟨Z,V,hr,rfl⟩))) h1 .nil
    simpa [ParseContext.prefixWord,ParseContext.suffixWord,List.append_assoc] using hb

theorem explicit_thickness (hStart : B.initial={start}) {T : ℕ} (hT : 0<T)
    (hReach : ∀ X, B.Reach X) (hShort : ∀ X, ∃ p : B.Parse X, p.yield.length≤T) :
    RuleThickness (explicit B start) ((Fintype.card N+2)*T) := by
  classical
  refine ⟨Nat.mul_pos (by omega) hT,?_⟩
  intro r
  choose best hBest using hShort
  let pick : B.ShortChoice T := fun {X} _ => ⟨best X,hBest X⟩
  obtain ⟨Z,hZ,⟨c₀⟩⟩ := hReach r.val.1
  obtain ⟨c,hc⟩ := OneHole.Reaching.simple_short_context c₀ pick
  have body : ∃ u, (explicit B start).Parse r.val.2 u ∧ u.length≤2*T := by
    rcases (mem_rules B start r.val).mp r.property with ⟨a,_,he⟩|⟨Y,_,he⟩|⟨Y,V,_,he⟩
    · exact ⟨[a],he ▸ .letter .nil,by simp only [List.length_singleton]; omega⟩
    · exact ⟨(best Y).yield,he ▸ parse_of_binary _,by have := hBest Y; omega⟩
    · refine ⟨(best Y).yield++(best V).yield,he ▸ (parse_of_binary _).append (parse_of_binary _),?_⟩
      have := hBest Y
      have := hBest V
      rw [List.length_append]
      omega
  obtain ⟨u,hu,hLen⟩ := body
  have hUse := uses_in_context c (uses_at_root r hu)
  refine ⟨Z,?_,_,hUse,?_⟩
  · rw [hStart] at hZ
    exact Finset.mem_singleton.mpr hZ
  · simp only [List.length_append]
    rw [Nat.add_mul]
    omega

theorem explicit_size (B : BinaryCFG N A) (start : N) :
    (explicit B start).presentationSize≤3*(explicit B start).rules.card := by
  unfold GeneralCFG.presentationSize
  rw [Nat.mul_comm]
  apply Finset.sum_le_card_nsmul
  intro r hr
  rcases (mem_rules B start r).mp hr with ⟨_,_,he⟩|⟨_,_,he⟩|⟨_,_,_,he⟩ <;> rw [he] <;> simp

/-- The explicit table as a good counted presentation of fan-out one. -/
noncomputable def presentation (B : BinaryCFG N A) (start : N) : CountedMCFG A N where
  grammar := FanOne.grammar (explicit B start)
  start := start
  rootFan := rfl
  ruleTable := FanOne.ruleTable _ (positive_rules B start)
  exactRules := FanOne.ruleTable_exact _ (positive_rules B start)

theorem presentation_lang (hStart : B.initial={start}) : (presentation B start).lang=B.lang := by
  rw [←explicit_lang hStart]
  exact FanOne.lang_eq (explicit B start) rfl (positive_rules B start)

theorem presentation_size (B : BinaryCFG N A) (start : N) :
    (presentation B start).g≤max 1 (Fintype.card N+6*(explicit B start).rules.card) := by
  have h := FanOne.presentationSize_le (explicit B start) (positive_rules B start)
  have h1 := explicit_size B start
  change max 1 _≤_ at h ⊢
  exact h.trans (max_le_max le_rfl (by omega))

theorem presentation_admitted {S : Type*} [Semigroup S] (s : PosWord A →ₙ* S) {h T : ℕ}
    (hStart : B.initial={start}) (hT : 0<T) (hReach : ∀ X, B.Reach X)
    (hShort : ∀ X, ∃ p : B.Parse X, p.yield.length≤T) (hSub : SubUpTo s B.lang h) :
    Admitted s (presentation B start) ((Fintype.card N+2)*T) 1 h := by
  refine ⟨FanOne.good _,fun _ => le_rfl,?_,Nat.mul_pos (by omega) hT,
    FanOne.thickness _ (positive_rules B start) rfl (explicit_thickness hStart hT hReach hShort),?_⟩
  · intro X
    obtain ⟨p,_⟩ := hShort X
    have head : ∃ rhs, IsRule B (X,rhs) := by
      cases p with
      | @leaf X a h => exact ⟨_,.inl ⟨a,h,rfl⟩⟩
      | @unit X Y h _ => exact ⟨_,.inr (.inl ⟨Y,h,rfl⟩)⟩
      | @fork X Y Z h _ _ => exact ⟨_,.inr (.inr ⟨Y,Z,h,rfl⟩)⟩
    obtain ⟨rhs,hr⟩ := head
    have hm := (mem_rules B start (X,rhs)).mpr hr
    exact ⟨_,FanOne.legal_shape _ hm (positive_rules B start _ hm)⟩
  · rw [presentation_lang hStart]
    exact hSub

end Explicit

section Count
variable {M A : Type*}

/-- The rules of the grammar after omitting nullable children: each old
rule has at most three nonempty variants. -/
private def variant : NullableBinaryCFG.RuleIndex M A×Fin 3 → M×List (A⊕M)
  | (.inl X,_) => (X,[])
  | (.inr (.inl (X,a)),_) => (X,[.inl a])
  | (.inr (.inr (.inl (X,Y))),_) => (X,[.inr Y])
  | (.inr (.inr (.inr (X,Y,Z))),0) => (X,[.inr Y,.inr Z])
  | (.inr (.inr (.inr (X,Y,_))),1) => (X,[.inr Y])
  | (.inr (.inr (.inr (X,_,Z))),2) => (X,[.inr Z])

theorem positive_rule_count [Fintype M] [Fintype A] (R : NullableBinaryCFG M A)
    [Fintype R.Production] [Fintype (Live.Label R.positive)] (start : Live.Label R.positive) :
    (explicit (Live.trim R.positive) start).rules.card≤3*Fintype.card R.Production := by
  classical
  let f : Live.Label R.positive×List (A⊕Live.Label R.positive) → M×List (A⊕M) :=
    fun r => (r.1.val,r.2.map (Sum.map id Subtype.val))
  have hf : Function.Injective f := by
    rintro ⟨X,xs⟩ ⟨Y,ys⟩ h
    have h1 : X=Y := Subtype.ext (congrArg Prod.fst h)
    have h2 : xs=ys := List.map_injective_iff.mpr
      (Function.injective_id.sumMap Subtype.val_injective) (congrArg Prod.snd h)
    rw [h1,h2]
  have hSub : (explicit (Live.trim R.positive) start).rules.image f⊆
      (Finset.univ : Finset (R.Production×Fin 3)).image fun p => variant (p.1.val,p.2) := by
    intro r hr
    obtain ⟨⟨X,xs⟩,hx,rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_image.mpr
    rcases (mem_rules _ start _).mp hx with ⟨a,ha,he⟩|⟨Y,hY,he⟩|⟨Y,Z,hYZ,he⟩
    · change xs=_ at he
      subst he
      exact ⟨(⟨.inr (.inl (X.val,a)),ha⟩,0),Finset.mem_univ _,rfl⟩
    · change xs=_ at he
      subst he
      rcases hY with h|⟨Z,h,_⟩|⟨Z,h,_⟩
      · exact ⟨(⟨.inr (.inr (.inl (X.val,Y.val))),h⟩,0),Finset.mem_univ _,rfl⟩
      · exact ⟨(⟨.inr (.inr (.inr (X.val,Y.val,Z))),h⟩,1),Finset.mem_univ _,rfl⟩
      · exact ⟨(⟨.inr (.inr (.inr (X.val,Z,Y.val))),h⟩,2),Finset.mem_univ _,rfl⟩
    · change xs=_ at he
      subst he
      exact ⟨(⟨.inr (.inr (.inr (X.val,Y.val,Z.val))),hYZ⟩,0),Finset.mem_univ _,rfl⟩
  have h := (Finset.card_le_card hSub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
  omega

end Count

section Source
variable {N A : Type} [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq A]

/-- Lemma "A binary form with short yields": a trim binary CFG with the
same positive sentences, of linear total size, in which every
nonterminal has a yield of length at most the rule thickness. -/
theorem binary_form (G : GeneralCFG N A) {init : N} (hInit : G.initial={init}) {T : ℕ}
    (hT : RuleThickness G T) (hPos : (G.lang\{1}).Nonempty) :
    ∃ (V : Type) (_ : Fintype V) (B : BinaryCFG V A) (start : V),
      B.initial={start} ∧ B.lang=G.lang\{1} ∧ (∀ X, B.Reach X) ∧
      (∀ X, ∃ p : B.Parse X, p.yield.length≤T) ∧
      Fintype.card V≤8*G.presentationSize ∧
      (explicit B start).rules.card≤24*G.presentationSize ∧
      (presentation B start).g≤152*G.presentationSize := by
  classical
  letI : Fintype G.binary.Retained := Fintype.ofFinite _
  letI : Fintype (Live.Label G.binary.retained.positive) := Fintype.ofFinite _
  let B := Live.trim G.binary.retained.positive
  obtain ⟨hLang,hCard,hLive⟩ := positive_binary_form G hT
  have hOne (X Y : Live.Label G.binary.retained.positive) (hX : X∈B.initial) (hY : Y∈B.initial) : X=Y := by
    have hc : G.binaryTable.initial.card≤1 := by
      refine Finset.card_image_le.trans ?_
      rw [hInit,Finset.card_singleton]
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.card_le_one.mp hc _ hX _ hY
  obtain ⟨w,hw⟩ := hPos
  rw [←hLang] at hw
  obtain ⟨start,hs,_,_⟩ := hw
  have hStart : B.initial={start} := Set.eq_singleton_iff_unique_mem.mpr ⟨hs,fun X hX => hOne X start hX hs⟩
  have hProd : Fintype.card G.binary.retained.Production≤8*G.presentationSize := (NullableBinaryCFG.retained_table_counts G.binaryTable).2.trans G.binary_size_bound
  have hRules := positive_rule_count G.binary.retained start
  have hR : (explicit B start).rules.card≤24*G.presentationSize := by
    refine hRules.trans ?_
    omega
  have hG : 1≤G.presentationSize := by
    have h0 : 0<Fintype.card (Live.Label G.binary.retained.positive) := Fintype.card_pos_iff.mpr ⟨start⟩
    omega
  refine ⟨_,inferInstance,B,start,hStart,hLang,fun X => (hLive X).1,fun X => (hLive X).2,hCard,hR,?_⟩
  refine (presentation_size B start).trans (max_le (by omega) ?_)
  omega

variable {S : Type} [Semigroup S] [Fintype S] [DecidableEq S]
local instance binaryPresentationWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [Fintype A] [DecidableEq A] in
private theorem positive_context (L : Set (Word A)) {d : ℕ} (hd : 0<d) (E : TupleContext A d)
    (x : Tuple A d) : E.accepts (L\{1}) x ↔ E.accepts L x := by
  have hp := MCFG.TupleLearning.total_positive hd x
  have hh := E.length_fill x
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro h1
  have h2 : E.fill x=1 := h1
  rw [h2,FreeMonoid.length_one] at hh
  omega

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem positive_promised (s : PosWord A →ₙ* S) {L : Set (Word A)} {h : ℕ} (hL : SubUpTo s L h) :
    SubUpTo s (L\{1}) h := by
  intro d hd hdh x y ht hs
  obtain ⟨E,hX,hY⟩ := hs
  have he := hL d hd hdh ht ⟨E,(positive_context L hd E x).mp hX,(positive_context L hd E y).mp hY⟩
  refine ⟨ht,Set.ext fun F => ?_⟩
  exact (positive_context L hd F x).trans ((accept_of_equiv he F).trans (positive_context L hd F y).symm)

/-- Proposition "One word operator for all hole bounds". The operator
Rec_s is chosen before h, L and G. For CFGs of arbitrary rank it admits
characteristic samples of O(|G|) words and polynomial cost whenever
h≥2 or the one-hole condition holds. -/
theorem one_word_operator (s : PosWord A →ₙ* S) (onto : Function.Surjective s) {h : ℕ} (hh : 0<h)
    (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) :
    ∃ c D : ℕ, ∀ {N : Type} [Fintype N] [DecidableEq N] (G : GeneralCFG N A) (init : N) (T : ℕ),
      G.initial={init} → RuleThickness G T → (G.lang\{1}).Nonempty → SubUpTo s G.lang h →
      ∃ F : Finset (Word A), (F : Set (Word A))⊆G.lang ∧
        (∀ K : Finset (Word A), F⊆K → (K : Set (Word A))⊆G.lang →
          {w | WordOperator.Generates s K w}=G.lang) ∧
        F.card≤c*G.presentationSize ∧
        (∑ w∈F,(w.length+1))≤c*(G.presentationSize+T+1)^D := by
  classical
  obtain ⟨c,D,hSamples⟩ := ordinary_linear_samples s (f:=1) (by decide) hh onto hOK 2
  let q := ordinaryCountConstant S 1 2
  refine ⟨(152*q+1)*(2*1218+2*(c*1371^D)+1),2*D+3,?_⟩
  intro N _ _ G init T hInit hT hPos hSub
  obtain ⟨V,_,B,start,hStart,hLang,hReach,hShort,hV,_,hg⟩ := binary_form G hInit hT hPos
  have hAdm := presentation_admitted s hStart hT.1 hReach hShort (hLang ▸ positive_promised s hSub)
  let e : Bool := decide ((1 : Word A)∈G.lang)
  have hWhole : withEmpty (presentation B start).lang e=G.lang := by
    rw [presentation_lang hStart,hLang]
    ext w
    change ((w∈G.lang ∧ w≠1) ∨ (w=1 ∧ e=true)) ↔ w∈G.lang
    by_cases hw : w=1
    · subst hw
      simp [e]
    · simp [hw]
  obtain ⟨F,hChar,hCard,hCost⟩ := hSamples (presentation B start) _ e hAdm
    (FanOne.grammar_rank _ (rank_two B start))
  rw [hWhole] at hChar
  have hG : 1≤G.presentationSize := by
    have h0 : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨start⟩
    omega
  refine ⟨F,hChar.1,?_,?_,?_⟩
  · intro K hF hK
    ext w
    rw [Set.mem_setOf_eq,WordOperator.word_iff_native (R:=2) le_rfl]
    rw [hChar.2 K hF hK]
  · refine hCard.trans ?_
    have h1 : q*(presentation B start).g≤q*(152*G.presentationSize) := Nat.mul_le_mul_left q hg
    have h2 : q*(152*G.presentationSize)+1≤(152*q+1)*G.presentationSize := by
      calc
        _ ≤ 152*q*G.presentationSize+G.presentationSize := by
          have : q*(152*G.presentationSize)=152*q*G.presentationSize := by ring
          omega
        _ = _ := by ring
    refine (Nat.add_le_add_right h1 1).trans (h2.trans ?_)
    calc
      _ = (152*q+1)*1*G.presentationSize := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  · let m := G.presentationSize+T+1
    have hm : 1≤m := by dsimp only [m]; omega
    have pow1 {k : ℕ} (hk : 0<k) : m≤m^k := Nat.le_self_pow (Nat.ne_of_gt hk) m
    have hτ : (Fintype.card V+2)*T≤1218*m^2 := by
      have h1 : Fintype.card V+2≤1218*m := by dsimp only [m]; omega
      calc
        _ ≤ (1218*m)*m := Nat.mul_le_mul h1 (by dsimp only [m]; omega)
        _ = _ := by ring
    have hm2 : m≤m^2 := pow1 (by decide)
    have hinner : (presentation B start).g+(Fintype.card V+2)*T+1≤1371*m^2 := by
      have h1 : (presentation B start).g≤152*m := hg.trans (Nat.mul_le_mul_left _ (by dsimp only [m]; omega))
      omega
    let W := m^(2*D+2)
    have hW1 : 1≤W := Nat.one_le_pow _ _ hm
    have hW2 : m^2≤W := Nat.pow_le_pow_right hm (by omega)
    have hW3 : (m^2)^D≤W := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right hm (by omega)
    have hpow : c*((presentation B start).g+(Fintype.card V+2)*T+1)^D≤c*1371^D*W := by
      calc
        _ ≤ c*(1371*m^2)^D := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hinner D)
        _ = c*1371^D*(m^2)^D := by rw [mul_pow,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ hW3
    have hsum : 2*((Fintype.card V+2)*T)+
        max 1 2*(c*((presentation B start).g+(Fintype.card V+2)*T+1)^D)+1≤
          (2*1218+2*(c*1371^D)+1)*W := by
      have hmax : max 1 2=2 := rfl
      have he : (2*1218+2*(c*1371^D)+1)*W=2*(1218*W)+2*(c*1371^D*W)+W := by ring
      rw [hmax,he]
      have h1 : (Fintype.card V+2)*T≤1218*W := hτ.trans (Nat.mul_le_mul_left _ hW2)
      omega
    have hg' : (presentation B start).g≤152*m :=
      hg.trans (Nat.mul_le_mul_left _ (by dsimp only [m]; omega))
    refine hCost.trans ?_
    let Q := 2*1218+2*(c*1371^D)+1
    have hQ : 1≤Q := Nat.le_add_left _ _
    calc
      _ ≤ q*(152*m)*(Q*W)+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left q hg') hsum) 1
      _ ≤ q*(152*m)*(Q*W)+Q*(m*W) := Nat.add_le_add_left
        (Nat.mul_pos hQ (Nat.mul_pos hm hW1)) _
      _ = (152*q+1)*Q*(m*W) := by ring
      _ = (152*q+1)*Q*m^(2*D+3) := by
        have he : m*W=m^(2*D+3) := by dsimp only [W]; rw [←pow_succ']
        rw [he]

end Source
end P13.BinaryPresentation
