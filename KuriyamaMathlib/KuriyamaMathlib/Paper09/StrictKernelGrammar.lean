import KuriyamaMathlib.Paper09.StrictKernelClosures
import KuriyamaMathlib.CFG.TerminalWrapping

/-! The exact eight-rule grammar of prop:strict-kernel, with both
nonterminals initial and the nonempty-word observer s_0. -/
namespace KuriyamaMathlib.KernelWitness
open LeanCfgProject.TCS1
open Letter

inductive Sign where
  | pos | neg
  deriving DecidableEq, Fintype

def signRules : Sign → Finset (List (MixedSymbol Sign Letter))
  | .pos => {[Sum.inr a],[Sum.inr z],wrapRhs .pos [a] [],wrapRhs .pos [a] [b]}
  | .neg => {[Sum.inr b],[Sum.inr y],wrapRhs .neg [] [b],wrapRhs .neg [a] [b]}

def rules : MixedRules Sign Letter := fun A rhs => rhs ∈ signRules A

def family : Sign → Set (Word Letter)
  | .pos => Lplus
  | .neg => Lminus

theorem rules_finite : FiniteRulePresentation rules := by
  classical
  refine ⟨(Finset.univ : Finset Sign).biUnion
    (fun A => (signRules A).image (fun r => (A,r))),?_⟩
  intro A rhs
  constructor
  · intro h
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hB
    have h₁ : B=A := congrArg Prod.fst he
    have h₂ : r=rhs := congrArg Prod.snd he
    subst B
    subst r
    exact hr
  · intro h
    exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,Finset.mem_image.mpr ⟨rhs,h,rfl⟩⟩

theorem family_shift (A : Sign) (p q : Nat) (h : match A with
    | .pos => q≤p
    | .neg => p≤q) {w : Word Letter} (hw : w ∈ family A) :
    apow p++w++bpow q ∈ family A := by
  cases A with
  | pos =>
    change q≤p at h
    change w ∈ Lplus at hw
    change apow p++w++bpow q ∈ Lplus
    rcases hw with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
    · rw [block_shift]
      exact Or.inl ⟨p+m,n+q,by omega,rfl⟩
    · rw [markedBlock_shift]
      exact Or.inr ⟨p+m,n+q,by omega,rfl⟩
  | neg =>
    change p≤q at h
    change w ∈ Lminus at hw
    change apow p++w++bpow q ∈ Lminus
    rcases hw with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
    · rw [block_shift]
      exact Or.inl ⟨p+m,n+q,by omega,rfl⟩
    · rw [markedBlock_shift]
      exact Or.inr ⟨p+m,n+q,by omega,rfl⟩

theorem family_closed : GrammarClosed rules family := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  cases A with
  | pos =>
    change rhs ∈ signRules .pos at hr
    simp only [signRules,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have he := literal_rhs_unique family [a] w hw
      rw [he]
      exact Or.inl ⟨1,0,by omega,rfl⟩
    · have he := literal_rhs_unique family [z] w hw
      rw [he]
      exact Or.inr ⟨0,0,by omega,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes family .pos [a] [] w).mp hw
      exact family_shift .pos 1 0 (by decide) hx
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes family .pos [a] [b] w).mp hw
      exact family_shift .pos 1 1 (by decide) hx
  | neg =>
    change rhs ∈ signRules .neg at hr
    simp only [signRules,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have he := literal_rhs_unique family [b] w hw
      rw [he]
      exact Or.inl ⟨0,1,by omega,rfl⟩
    · have he := literal_rhs_unique family [y] w hw
      rw [he]
      exact Or.inr ⟨0,0,by omega,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes family .neg [] [b] w).mp hw
      exact family_shift .neg 0 1 (by decide) hx
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes family .neg [a] [b] w).mp hw
      exact family_shift .neg 1 1 (by decide) hx

theorem gen_pos_a : [a] ∈ LeastClosedLanguage rules .pos :=
  derive_literal rules .pos [a] (by simp [rules,signRules])

theorem gen_pos_z : [z] ∈ LeastClosedLanguage rules .pos :=
  derive_literal rules .pos [z] (by simp [rules,signRules])

theorem gen_neg_b : [b] ∈ LeastClosedLanguage rules .neg :=
  derive_literal rules .neg [b] (by simp [rules,signRules])

theorem gen_neg_y : [y] ∈ LeastClosedLanguage rules .neg :=
  derive_literal rules .neg [y] (by simp [rules,signRules])

theorem gen_pos_extra (p : Nat) {x : Word Letter}
    (hx : x ∈ LeastClosedLanguage rules .pos) :
    apow p++x ∈ LeastClosedLanguage rules .pos := by
  induction p with
  | zero => simpa [apow] using hx
  | succ p ih =>
    have h := derive_wrap rules .pos .pos [a] [] (apow p++x)
      (by simp [rules,signRules]) ih
    simpa [apow,List.replicate_succ,List.append_assoc] using h

theorem gen_neg_extra (q : Nat) {x : Word Letter}
    (hx : x ∈ LeastClosedLanguage rules .neg) :
    x++bpow q ∈ LeastClosedLanguage rules .neg := by
  induction q with
  | zero => simpa [bpow] using hx
  | succ q ih =>
    have h := derive_wrap rules .neg .neg [] [b] (x++bpow q)
      (by simp [rules,signRules]) ih
    have he : bpow q++[b]=bpow (q+1) := by
      simpa [bpow] using (replicate_add' b q 1).symm
    simpa only [List.nil_append,List.append_assoc,he] using h

theorem gen_pair (A : Sign) (k : Nat) {x : Word Letter}
    (hx : x ∈ LeastClosedLanguage rules A) :
    apow k++x++bpow k ∈ LeastClosedLanguage rules A := by
  induction k with
  | zero => simpa [apow,bpow] using hx
  | succ k ih =>
    have hr : rules A (wrapRhs A [a] [b]) := by cases A <;> simp [rules,signRules]
    have h := derive_wrap rules A A [a] [b] (apow k++x++bpow k) hr ih
    have hleft : [a]++apow k=apow (k+1) := by rfl
    have hright : bpow k++[b]=bpow (k+1) := by
      simpa [bpow] using (replicate_add' b k 1).symm
    have he : [a]++(apow k++x++bpow k)++[b] =
        apow (k+1)++x++bpow (k+1) := by
      calc
        _ = ([a]++apow k)++x++(bpow k++[b]) := by simp only [List.append_assoc]
        _ = _ := by rw [hleft,hright]
    rw [he] at h
    exact h

theorem family_subset_yield (A : Sign) : family A ⊆ LeastClosedLanguage rules A := by
  intro w hw
  cases A with
  | pos =>
    change w ∈ Lplus at hw
    rcases hw with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
    · have h := gen_pair .pos n (gen_pos_extra (m-n-1) gen_pos_a)
      have he : apow n++(apow (m-n-1)++[a])++bpow n=block m n := by
        have h₁ : apow (m-n-1)++[a]=apow (m-n) := by
          have he := (replicate_add' a (m-n-1) 1).symm
          have hn : m-n-1+1=m-n := by omega
          simpa [apow,hn] using he
        rw [h₁]
        unfold block apow
        rw [← replicate_add',show n+(m-n)=m by omega]
      rwa [he] at h
    · have h := gen_pair .pos n (gen_pos_extra (m-n) gen_pos_z)
      have he : apow n++(apow (m-n)++[z])++bpow n=markedBlock z m n := by
        unfold markedBlock apow
        rw [← List.append_assoc,← replicate_add',show n+(m-n)=m by omega]
      rwa [he] at h
  | neg =>
    change w ∈ Lminus at hw
    rcases hw with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
    · have h := gen_pair .neg m (gen_neg_extra (n-m-1) gen_neg_b)
      have he : [b]++bpow (n-m-1)=bpow (n-m) := by
        rw [show n-m=(n-m-1)+1 by omega]
        rfl
      rw [he] at h
      have he' : apow m++bpow (n-m)++bpow m=block m n := by
        unfold block bpow
        rw [List.append_assoc,← replicate_add',show n-m+m=n by omega]
      rwa [he'] at h
    · have h := gen_pair .neg m (gen_neg_extra (n-m) gen_neg_y)
      have he : apow m++([y]++bpow (n-m))++bpow m=markedBlock y m n := by
        unfold markedBlock bpow
        simp only [List.append_assoc]
        rw [← replicate_add',show n-m+m=n by omega]
      rwa [he] at h

theorem rules_yield (A : Sign) : LeastClosedLanguage rules A = family A :=
  Set.Subset.antisymm (leastClosed_subset rules family_closed A) (family_subset_yield A)

theorem rules_language : grammarLanguage rules Set.univ = LK := by
  ext w
  constructor
  · rintro ⟨A,_,hw⟩
    rw [rules_yield] at hw
    cases A with
    | pos => exact Or.inl hw
    | neg => exact Or.inr hw
  · intro hw
    rcases hw with hp | hn
    · exact ⟨Sign.pos,Set.mem_univ _,by rw [rules_yield]; exact hp⟩
    · exact ⟨Sign.neg,Set.mem_univ _,by rw [rules_yield]; exact hn⟩

def trivialTyping : FiniteSemigroupTyping Letter Unit where
  letter := fun _ => ()
  onto := by intro s; cases s; exact ⟨a,[],rfl⟩

theorem trivial_eval_nonempty {w : Word Letter} (h : w ≠ []) :
    trivialTyping.eval w = some () := by
  cases w with
  | nil => contradiction
  | cons c w =>
    change some (w.foldl (fun acc c => acc * trivialTyping.letter c)
      (trivialTyping.letter c))=some ()
    congr

theorem family_nonempty_word (A : Sign) {w : Word Letter} (hw : w ∈ family A) :
    w ≠ [] := by
  intro he
  cases A <;> rcases hw with ⟨m,n,hm,hw⟩ | ⟨m,n,hm,hw⟩
  all_goals have hh := congrArg List.length (hw.symm.trans he)
  all_goals simp [block,markedBlock,apow,bpow] at hh
  all_goals omega

theorem rules_trivial_typed : RuleFiberConsistent rules trivialTyping.eval (fun _ => some ()) := by
  apply (ruleFiberConsistent_iff_syntactic trivialTyping.observation rules _).mpr
  intro A rhs hr
  cases A <;> change rhs ∈ signRules _ at hr <;>
    simp only [signRules,Finset.mem_insert,Finset.mem_singleton] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl <;> rfl

theorem rules_strong_kernel (k : Nat) (hk : 1≤k) :
    GrammarProperty trivialTyping.observation .strongKernel k rules Set.univ (fun _ => some ()) := by
  intro A
  let e : Word Letter := match A with | .pos => [z] | .neg => [y]
  refine ⟨{e},by simpa using hk,?_,?_⟩
  · intro w hw
    have he : w=e := by simpa using hw
    subst w
    cases A <;> rfl
  · rw [rules_language,rules_yield]
    change family A = closure LK (↑({e} : Finset (Word Letter))) ∩ fiber trivialTyping.eval (some ())
    have hc : closure LK (↑({e} : Finset (Word Letter))) = family A := by
      cases A with
      | pos => simpa [e,family] using singleton_z_closure
      | neg => simpa [e,family] using singleton_y_closure
    rw [hc]
    exact (Set.inter_eq_left.mpr (fun _ hw => trivial_eval_nonempty (family_nonempty_word A hw))).symm

theorem LK_coarse_strong (k : Nat) (hk : 1≤k) :
    LK ∈ LanguageClass trivialTyping.observation .strongKernel k :=
  ⟨Sign,inferInstance,rules,Set.univ,fun _ => some (),rules_finite,
    rules_language,rules_trivial_typed,rules_strong_kernel k hk⟩

theorem LK_coarse_veryWeak (k : Nat) (hk : 1≤k) :
    LK ∈ LanguageClass trivialTyping.observation .veryWeakKernel k := by
  refine ⟨Sign,inferInstance,rules,Set.univ,fun _ => some (),rules_finite,
    rules_language,rules_trivial_typed,?_⟩
  exact ⟨LeastClosedLanguage rules,leastClosed_spp rules _,rules_strong_kernel k hk⟩

def indicatorRefinement : ObservationRefinement trivialTyping.observation indicatorTyping.observation where
  factor := Option.map (fun _ => ())
  factor_eval := by
    intro w
    cases w with
    | nil => rfl
    | cons c w =>
      change some _ = some ()
      congr

theorem kernel_strict (k : Nat) (hk : 1≤k) :
    LanguageClass indicatorTyping.observation .veryWeakKernel k ⊂
      LanguageClass trivialTyping.observation .veryWeakKernel k := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨kernel_class_antitone indicatorRefinement k,?_⟩
  intro he
  have h := LK_coarse_veryWeak k hk
  rw [← he] at h
  exact LK_not_fine_veryWeak k h

end KuriyamaMathlib.KernelWitness
