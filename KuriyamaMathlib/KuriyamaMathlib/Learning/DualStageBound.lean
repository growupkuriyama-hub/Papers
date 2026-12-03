import KuriyamaMathlib.Learning.DualCandidates
import KuriyamaMathlib.Learning.DualRootContexts

/-! Complete the stage-local refutation for the unpruned dual rule
generator. The stable-stage soundness theorem supplies semantic
closedness and equality to the target. The reset sample is explicit. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

theorem Tree.binary_pair {n : Nat} (t : Tree n) (h : binaryOpen ∈ t.serialize) :
    TupleOccurs [[binaryOpen],[],[binaryClose]] t.serialize := by
  induction t with
  | leaf => simp [Tree.serialize] at h
  | unary t ih =>
    have hm : binaryOpen ∈ t.serialize := by simpa [Tree.serialize] using h
    obtain ⟨p,q,he,ht⟩ := ih hm
    refine ⟨[unaryOpen]++p,q++[unaryClose],?_,?_⟩
    · simp only [Tree.serialize,he,List.append_assoc]
    · obtain ⟨u,v,he',hv⟩ := ht
      refine ⟨u,v++[unaryClose],?_,?_⟩
      · simp only [he',List.append_assoc]
      · obtain ⟨x,y,he'',_⟩ := hv
        exact ⟨x,y++[unaryClose],by simp only [he'',List.append_assoc],trivial⟩
  | binary l r =>
    refine ⟨[],l.serialize++r.serialize++[binaryClose],?_,?_⟩
    · simp [Tree.serialize,List.append_assoc]
    · refine ⟨[],l.serialize++r.serialize++[binaryClose],by simp,?_⟩
      exact ⟨l.serialize++r.serialize,[],by simp,trivial⟩

theorem singleton_dual_allowed (D : Set (Word Letter)) (k : Nat)
    (hk : 1 ≤ k) (c : Context Letter) (hc : c ∈ ContextsOf D)
    {M : Type} (m : M) : dualLabelAllowed D k ({c},m) := by
  refine ⟨⟨c,by simp⟩,by simpa using hk,?_⟩
  intro f hf
  have he : f=c := by simpa using hf
  simpa [he] using hc

def dualBinaryRhs {M : Type} (B C : DualLabel Letter M) :
    List (MixedSymbol (DualLabel Letter M) Letter) :=
  [Sum.inr binaryOpen,Sum.inl B,Sum.inl C,Sum.inr binaryClose]

theorem dualBinary_realizes {N : Type} (X : N → Set (Word Letter)) (B C : N)
    (w : Word Letter) :
    RhsRealizes X [Sum.inr binaryOpen,Sum.inl B,Sum.inl C,Sum.inr binaryClose] w ↔
      ∃ x ∈ X B, ∃ y ∈ X C, w=binaryWord x y := by
  constructor
  · rintro ⟨v,he,x,u,hxu,hx,y,z,hyz,hy,t,hzt,ht⟩
    have ht' : t=[] := ht
    subst t
    exact ⟨x,hx,y,hy,by rw [he,hxu,hyz,hzt]; simp [binaryWord,List.append_assoc]⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x++(y++[binaryClose]),by simp [binaryWord,List.append_assoc],
      x,y++[binaryClose],rfl,hx,y,[binaryClose],rfl,hy,[],rfl,rfl⟩

theorem dualBinary_candidate {M : Type} (D : Set (Word Letter)) (r k : Nat)
    (obs : Word Letter → M) (e : M) (mul : M → M → M)
    (A B C : DualLabel Letter M) (hr : 2 ≤ r)
    (hA : dualLabelAllowed D k A) (hB : dualLabelAllowed D k B)
    (hC : dualLabelAllowed D k C)
    (ht : A.2=rhsType obs Prod.snd e mul (dualBinaryRhs B C))
    (hocc : ∃ w ∈ D, TupleOccurs [[binaryOpen],[],[binaryClose]] w) :
    DualCandidate D r k obs e mul A (dualBinaryRhs B C) := by
  refine ⟨hA,?_,ht,⟨[([binaryOpen],B),([],C)],[binaryClose],hr,rfl,hocc⟩⟩
  intro X hX
  simp [dualBinaryRhs] at hX
  rcases hX with rfl | rfl
  · exact hB
  · exact hC

theorem observed_binary_tuple {M : Type} (D E : Set (Word Letter)) (n r k : Nat)
    (hn : 0 < n) (obs : Word Letter → M) (e : M) (mul : M → M → M)
    (hD : D ⊆ deletedLanguage (n+1))
    (hL : grammarLanguage (DualStageRules D E (deletedLanguage (n+1)) r k obs e mul)
      (dualStageInitial D E (deletedLanguage (n+1)) k obs)=deletedLanguage (n+1)) :
    ∃ w ∈ D, TupleOccurs [[binaryOpen],[],[binaryClose]] w := by
  have hu : unaryWord n ∈ deletedLanguage n := by
    apply (deleted_iff_marked (unaryWord_mem n)).mpr
    cases n with
    | zero => omega
    | succ n => simp [unaryWord_succ]
  have hw := (binaryWord_deleted_iff hu.1 (cleanWord_mem n)).mpr (Or.inl hu.2)
  have hg : binaryWord (unaryWord n) (cleanWord n) ∈
      grammarLanguage (DualStageRules D E (deletedLanguage (n+1)) r k obs e mul)
      (dualStageInitial D E (deletedLanguage (n+1)) k obs) := by rw [hL]; exact hw
  obtain ⟨w,hd,ha⟩ := dualStage_terminal_observed D E _ r k obs e mul _ hg binaryOpen
    (by simp [binaryWord])
  obtain ⟨t,ht⟩ := (hD hd).1
  exact ⟨w,hd,ht ▸ t.binary_pair (ht.symm ▸ ha)⟩

theorem empty_root_quotient (L : Set (Word Letter)) :
    exemplars L {(([],[]) : Context Letter)}=L := by
  ext w
  simp [exemplars]

theorem unit_dual_category (L : Set (Word Letter)) (c : Context Letter) :
    dualCategory L (fun _ => ()) ({c},())=exemplars L {c} := by
  ext w
  simp [dualCategory,fiber]

theorem mark_dual_category (L : Set (Word Letter)) (c : Context Letter) (b : Bool) :
    dualCategory L markObs ({c},some b)=exemplars L {c} ∩ fiber markObs (some b) := by
  simp [dualCategory]

theorem untyped_dual_stage_bound (Dt Di : Finset (Word Letter)) (n r k : Nat)
    (hn : 0 < n) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hDt : (↑Dt : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hne : Dt.Nonempty)
    (hL : grammarLanguage
      (DualStageRules (↑Dt) (↑(allSampleFactors Di)) (deletedLanguage (n+1))
        r k (fun _ => ()) () (fun _ _ => ()))
      (dualStageInitial (↑Dt) (↑(allSampleFactors Di)) (deletedLanguage (n+1))
        k (fun _ => ()))=deletedLanguage (n+1))
    (hclosed : GrammarClosed
      (DualStageRules (↑Dt) (↑(allSampleFactors Di)) (deletedLanguage (n+1))
        r k (fun _ => ()) () (fun _ _ => ()))
      (dualCategory (deletedLanguage (n+1)) (fun _ => ()))) :
    ∃ w ∈ Di, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  classical
  let L := deletedLanguage (n+1)
  let E : Set (Word Letter) := ↑(allSampleFactors Di)
  let obs : Word Letter → Unit := fun _ => ()
  let mul : Unit → Unit → Unit := fun _ _ => ()
  obtain ⟨c,hc,hquot⟩ := root_context_of_sample Dt n hne hDt
  obtain ⟨w,hw⟩ := hne
  let c₀ : Context Letter := ([],[])
  have h₀ : c₀ ∈ ContextsOf (↑Dt : Set (Word Letter)) := ⟨w,by simpa [c₀] using hw⟩
  let A : DualLabel Letter Unit := ({c₀},())
  let B : DualLabel Letter Unit := ({c},())
  have hA : dualCategory L obs A=L := by
    rw [show dualCategory L obs A=exemplars L {c₀} from unit_dual_category L c₀]
    exact empty_root_quotient L
  have hB : dualCategory L obs B=fullLanguage n := (unit_dual_category L c).trans hquot
  have hcand := dualBinary_candidate (↑Dt) r k obs () mul A B B hr
    (singleton_dual_allowed (↑Dt) k hk c₀ h₀ ())
    (singleton_dual_allowed (↑Dt) k hk c hc ())
    (singleton_dual_allowed (↑Dt) k hk c hc ()) rfl
    (observed_binary_tuple (↑Dt) E n r k hn obs () mul hDt hL)
  have hbad : ¬ (rhsSet (dualCategory L obs) (dualBinaryRhs B B) ⊆ dualCategory L obs A) := by
    intro hs
    obtain ⟨x,hx,y,hy,hno⟩ := untyped_dual_candidate_invalid n
    have hd : RhsRealizes (dualCategory L obs) (dualBinaryRhs B B) (binaryWord x y) :=
      (dualBinary_realizes _ B B _).mpr ⟨x,hB.symm ▸ hx,y,hB.symm ▸ hy,rfl⟩
    have hh := hs hd
    rw [hA] at hh
    exact hno hh
  have hrej := dual_invalid_candidate_rejected (↑Dt) E L r k obs () mul hclosed A _ hcand hbad
  apply dual_untyped_data_of_rejection Di n
  by_contra hnone
  apply hrej
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := (dualBinary_realizes _ B B z).mp hz
  rw [hB] at hx hy
  rw [hA]
  by_contra hno
  exact hnone ⟨x,hx,y,hy,hno⟩

theorem typed_dual_stage_bound (Dt Di : Finset (Word Letter)) (n r k : Nat)
    (hn : 0 < n) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hDt : (↑Dt : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hne : Dt.Nonempty)
    (hL : grammarLanguage
      (DualStageRules (↑Dt) (↑(allSampleFactors Di)) (deletedLanguage (n+1))
        r k markObs none markMul)
      (dualStageInitial (↑Dt) (↑(allSampleFactors Di)) (deletedLanguage (n+1))
        k markObs)=deletedLanguage (n+1))
    (hclosed : GrammarClosed
      (DualStageRules (↑Dt) (↑(allSampleFactors Di)) (deletedLanguage (n+1))
        r k markObs none markMul)
      (dualCategory (deletedLanguage (n+1)) markObs)) :
    ∃ w ∈ Di, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  classical
  let L := deletedLanguage (n+1)
  let E : Set (Word Letter) := ↑(allSampleFactors Di)
  obtain ⟨c,hc,hquot⟩ := root_context_of_sample Dt n hne hDt
  let A : DualLabel Letter (Option Bool) := ({c},some true)
  let B : DualLabel Letter (Option Bool) := ({c},some false)
  have hA : dualCategory L markObs A=fullLanguage n ∩ fiber markObs (some true) := by
    rw [show dualCategory L markObs A=exemplars L {c} ∩ fiber markObs (some true)
      from mark_dual_category L c true,hquot]
  have hB : dualCategory L markObs B=fullLanguage n ∩ fiber markObs (some false) := by
    rw [show dualCategory L markObs B=exemplars L {c} ∩ fiber markObs (some false)
      from mark_dual_category L c false,hquot]
  have hcand := dualBinary_candidate (↑Dt) r k markObs none markMul A B A hr
    (singleton_dual_allowed (↑Dt) k hk c hc (some true))
    (singleton_dual_allowed (↑Dt) k hk c hc (some false))
    (singleton_dual_allowed (↑Dt) k hk c hc (some true)) rfl
    (observed_binary_tuple (↑Dt) E n r k hn markObs none markMul hDt hL)
  have hbad : ¬ (rhsSet (dualCategory L markObs) (dualBinaryRhs B A) ⊆ dualCategory L markObs A) := by
    intro hs
    obtain ⟨x,hx,y,hy,hno⟩ := typed_dual_candidate_invalid n hn
    have hd : RhsRealizes (dualCategory L markObs) (dualBinaryRhs B A) (binaryWord x y) :=
      (dualBinary_realizes _ B A _).mpr ⟨x,hB.symm ▸ hx,y,hA.symm ▸ hy,rfl⟩
    have hh := hs hd
    rw [hA] at hh
    exact hno hh
  have hrej := dual_invalid_candidate_rejected (↑Dt) E L r k markObs none markMul hclosed A _ hcand hbad
  apply dual_typed_data_of_rejection Di n
  by_contra hnone
  apply hrej
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := (dualBinary_realizes _ B A z).mp hz
  rw [hB] at hx
  rw [hA] at hy ⊢
  by_contra hno
  exact hnone ⟨x,hx,y,hy,hno⟩

end KuriyamaMathlib.BracketedDoubling
