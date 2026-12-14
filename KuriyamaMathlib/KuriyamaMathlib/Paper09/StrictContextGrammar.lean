import KuriyamaMathlib.Paper09.DualityClasses
import KuriyamaMathlib.Families.MarkSemigroup
import KuriyamaMathlib.CFG.TerminalWrapping

/-! The concrete five-rule grammar in prop:strict-context. The two
initial categories are exactly the two fibres of the target language. -/
namespace KuriyamaMathlib.ContextWitness
open LeanCfgProject.TCS1
open BracketedDoubling (MarkValue)

inductive Letter where
  | a | b | c | d
  deriving DecidableEq, Fintype, Repr

open Letter

def apow (m : Nat) : Word Letter := List.replicate m a
def bpow (n : Nat) : Word Letter := List.replicate n b
def block (e : Letter) (m n : Nat) : Word Letter := apow m ++ [e] ++ bpow n
def LC : Set (Word Letter) := {w | ∃ m : Nat, w = block c m (2*m)}
def LD : Set (Word Letter) := {w | ∃ m n : Nat, n ≤ m ∧ m ≤ 2*n ∧ w = block d m n}
def L : Set (Word Letter) := LC ∪ LD

inductive Part where
  | marked | plain
  deriving DecidableEq, Fintype

def partRules : Part → Finset (List (MixedSymbol Part Letter))
  | .marked => {[Sum.inr c],wrapRhs .marked [a] [b,b]}
  | .plain => {[Sum.inr d],wrapRhs .plain [a] [b],wrapRhs .plain [a,a] [b]}

def rules : MixedRules Part Letter := fun A rhs => rhs ∈ partRules A

def family : Part → Set (Word Letter)
  | .marked => LC
  | .plain => LD

theorem rules_finite : FiniteRulePresentation rules := by
  classical
  refine ⟨(Finset.univ : Finset Part).biUnion
    (fun A => (partRules A).image (fun rhs => (A,rhs))),?_⟩
  intro A rhs
  constructor
  · intro h
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hB
    have hA : B=A := congrArg Prod.fst he
    have hR : r=rhs := congrArg Prod.snd he
    subst B
    subst r
    exact hr
  · intro h
    exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,Finset.mem_image.mpr ⟨rhs,h,rfl⟩⟩

theorem replicate_add_aux {β : Type} (e : β) (m n : Nat) :
    List.replicate (m+n) e = List.replicate m e ++ List.replicate n e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+n=(m+n)+1 by omega]
    change e::List.replicate (m+n) e=e::(List.replicate m e++List.replicate n e)
    rw [ih]

theorem block_wrap (e : Letter) (p m n q : Nat) :
    apow p++block e m n++bpow q = block e (p+m) (n+q) := by
  simp only [block,apow,bpow,replicate_add_aux,List.append_assoc]

theorem family_closed : GrammarClosed rules family := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  cases A with
  | marked =>
    change rhs ∈ partRules .marked at hr
    simp only [partRules,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · have he := literal_rhs_unique family [c] w hw
      exact ⟨0,he⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes family .marked [a] [b,b] w).mp hw
      obtain ⟨m,rfl⟩ := hx
      change apow 1++block c m (2*m)++bpow 2 ∈ LC
      rw [block_wrap,show 2*m+2=2*(1+m) by omega]
      exact ⟨1+m,rfl⟩
  | plain =>
    change rhs ∈ partRules .plain at hr
    simp only [partRules,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · have he := literal_rhs_unique family [d] w hw
      exact ⟨0,0,by omega,by omega,he⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes family .plain [a] [b] w).mp hw
      obtain ⟨m,n,h₁,h₂,rfl⟩ := hx
      change apow 1++block d m n++bpow 1 ∈ LD
      rw [block_wrap]
      exact ⟨1+m,n+1,by omega,by omega,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes family .plain [a,a] [b] w).mp hw
      obtain ⟨m,n,h₁,h₂,rfl⟩ := hx
      change apow 2++block d m n++bpow 1 ∈ LD
      rw [block_wrap]
      exact ⟨2+m,n+1,by omega,by omega,rfl⟩

theorem gen_c (m : Nat) : block c m (2*m) ∈ LeastClosedLanguage rules .marked := by
  induction m with
  | zero => exact derive_literal rules .marked [c] (by simp [rules,partRules])
  | succ m ih =>
    have h := derive_wrap rules .marked .marked [a] [b,b] _ (by simp [rules,partRules]) ih
    change apow 1++block c m (2*m)++bpow 2 ∈ LeastClosedLanguage rules .marked at h
    rw [block_wrap,show 1+m=m+1 by omega,show 2*m+2=2*(m+1) by omega] at h
    exact h

theorem gen_d (n : Nat) : ∀ m, n ≤ m → m ≤ 2*n →
    block d m n ∈ LeastClosedLanguage rules .plain := by
  induction n with
  | zero =>
    intro m h₁ h₂
    have he : m=0 := by omega
    subst m
    exact derive_literal rules .plain [d] (by simp [rules,partRules])
  | succ n ih =>
    intro m h₁ h₂
    by_cases h : m ≤ 2*n+1
    · have hx := ih (m-1) (by omega) (by omega)
      have hw := derive_wrap rules .plain .plain [a] [b] _
        (by simp [rules,partRules]) hx
      change apow 1++block d (m-1) n++bpow 1 ∈ LeastClosedLanguage rules .plain at hw
      rw [block_wrap,show 1+(m-1)=m by omega] at hw
      exact hw
    · have hx := ih (m-2) (by omega) (by omega)
      have hw := derive_wrap rules .plain .plain [a,a] [b] _
        (by simp [rules,partRules]) hx
      change apow 2++block d (m-2) n++bpow 1 ∈ LeastClosedLanguage rules .plain at hw
      rw [block_wrap,show 2+(m-2)=m by omega] at hw
      exact hw

theorem rules_yield (A : Part) : LeastClosedLanguage rules A = family A := by
  apply Set.Subset.antisymm (leastClosed_subset rules family_closed A)
  intro w hw
  cases A with
  | marked =>
    obtain ⟨m,rfl⟩ := hw
    exact gen_c m
  | plain =>
    obtain ⟨m,n,h₁,h₂,rfl⟩ := hw
    exact gen_d n m h₁ h₂

theorem rules_language : grammarLanguage rules Set.univ = L := by
  ext w
  constructor
  · rintro ⟨A,_,hw⟩
    rw [rules_yield] at hw
    cases A with
    | marked => exact Or.inl hw
    | plain => exact Or.inr hw
  · rintro (hc | hd)
    · exact ⟨Part.marked,Set.mem_univ _,by rw [rules_yield]; exact hc⟩
    · exact ⟨Part.plain,Set.mem_univ _,by rw [rules_yield]; exact hd⟩

def indicatorTyping : FiniteSemigroupTyping Letter MarkValue where
  letter := fun e => if e=c then .marked else .plain
  onto := by
    intro s
    cases s with
    | plain => exact ⟨a,[],rfl⟩
    | marked => exact ⟨c,[],rfl⟩

def partType : Part → Option MarkValue
  | .marked => some .marked
  | .plain => some .plain

theorem rules_typed : RuleFiberConsistent rules indicatorTyping.eval partType := by
  apply (ruleFiberConsistent_iff_syntactic indicatorTyping.observation rules partType).mpr
  intro A rhs hr
  cases A with
  | marked =>
    change rhs ∈ partRules .marked at hr
    simp only [partRules,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> rfl
  | plain =>
    change rhs ∈ partRules .plain at hr
    simp only [partRules,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> rfl

theorem family_fibre (A : Part) :
    family A = L ∩ fiber indicatorTyping.eval (partType A) := by
  have ht : ∀ B, family B ⊆ fiber indicatorTyping.eval (partType B) := by
    intro B
    rw [← rules_yield]
    exact leastClosed_typed rules indicatorTyping.eval partType rules_typed B
  apply Set.Subset.antisymm
  · intro w hw
    refine ⟨?_,ht A hw⟩
    cases A with
    | marked => exact Or.inl hw
    | plain => exact Or.inr hw
  · rintro w ⟨hw,hf⟩
    rcases hw with hc | hd
    · cases A with
      | marked => exact hc
      | plain =>
        have h := ht Part.marked hc
        have he : some MarkValue.marked = some MarkValue.plain := h.symm.trans hf
        cases he
    · cases A with
      | marked =>
        have h := ht Part.plain hd
        have he : some MarkValue.plain = some MarkValue.marked := h.symm.trans hf
        cases he
      | plain => exact hd

theorem fine_strong_frame (k : Nat) (hk : 1 ≤ k) :
    StrongFrame rules Set.univ indicatorTyping.eval partType k := by
  intro A
  refine ⟨{([],[])},by simpa using hk,?_⟩
  rw [rules_yield,rules_language,family_fibre]
  have he : exemplars L (↑({([],[])} : Finset (Context Letter)) : Set (Context Letter)) = L := by
    ext w
    simp [exemplars]
  rw [he]

theorem L_fine_strong (k : Nat) (hk : 1 ≤ k) :
    L ∈ LanguageClass indicatorTyping.observation .strongFrame k :=
  ⟨Part,inferInstance,rules,Set.univ,partType,rules_finite,rules_language,rules_typed,
    fine_strong_frame k hk⟩

theorem L_fine_veryWeak (k : Nat) (hk : 1 ≤ k) :
    L ∈ LanguageClass indicatorTyping.observation .veryWeakFrame k :=
  ⟨Part,inferInstance,rules,Set.univ,partType,rules_finite,rules_language,rules_typed,
    ⟨LeastClosedLanguage rules,leastClosed_spp rules _,fine_strong_frame k hk⟩⟩

end KuriyamaMathlib.ContextWitness
