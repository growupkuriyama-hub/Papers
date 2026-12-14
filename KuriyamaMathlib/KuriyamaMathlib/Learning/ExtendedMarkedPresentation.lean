import KuriyamaMathlib.Learning.ExtendedExpressions
import KuriyamaMathlib.Paper09.MarkedKernelUpperBound

/-! The eight-operation expression presentation of H_n and a
short datum covering its *unnormalized* unary-frame atoms.
Global length-lex normalization is a separate obligation. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
open ExtendedExpr

def allExpr : ExtendedExpr Letter := .compl .empty

def hasUnaryExpr : ExtendedExpr Letter :=
  .concat (.concat allExpr (.letter unaryOpen)) allExpr

def markedExpr {n : Nat} (A : MarkNT n) : ExtendedExpr Letter :=
  if A.2 then .inter (.atom (unaryFrame (n-markLevel A))) hasUnaryExpr
  else .atom (unaryFrame (n-markLevel A))

theorem allExpr_denote (L : Set (Word Letter)) :
    denote L allExpr = Set.univ := by
  simp [allExpr,denote]

theorem hasUnaryExpr_denote (L : Set (Word Letter)) :
    denote L hasUnaryExpr = {w | unaryOpen∈w} := by
  ext w
  change w∈wordProduct (wordProduct (denote L allExpr) { [unaryOpen] })
    (denote L allExpr) ↔ unaryOpen∈w
  rw [allExpr_denote]
  constructor
  · rintro ⟨v,hv,q,hq,rfl⟩
    obtain ⟨p,hp,x,hx,rfl⟩ := hv
    have he : x=[unaryOpen] := hx
    subst x
    simp
  · intro h
    obtain ⟨p,q,he⟩ := List.append_of_mem h
    exact ⟨p++[unaryOpen],⟨p,by simp,[unaryOpen],by simp,rfl⟩,q,by simp,
      by simpa only [List.append_assoc,List.singleton_append] using he⟩

theorem markedExpr_count {n : Nat} (A : MarkNT n) :
    opCount (markedExpr A) ≤ 8 := by
  cases hb : A.2 <;> simp [markedExpr,hb,hasUnaryExpr,allExpr,opCount]

theorem markedExpr_guard {n : Nat} (A : MarkNT n) :
    guarded (markedExpr A) := by
  cases hb : A.2 <;> simp [markedExpr,hb,guarded]

theorem markedExpr_denote (k : Nat) (A : MarkNT (k+1)) :
    denote (deletedLanguage (k+1)) (markedExpr A)=
      closure (deletedLanguage (k+1)) (markKernel A) := by
  rw [markedGrammar_kernel_closure]
  have hle := markLevel_le A
  cases hb : A.2 with
  | false =>
    have hlt := markLevel_unmarked_lt A hb
    let d := k+1-markLevel A-1
    have he : markLevel A+(d+1)=k+1 := by dsimp [d]; omega
    have hd : k+1-markLevel A=d+1 := by dsimp [d]; omega
    have hf := deletedLanguage_inner_frame (markLevel A) d
    rw [he] at hf
    simpa only [markedExpr,hb,Bool.false_eq_true,if_false,denote,contextQuotient,hd] using hf
  | true =>
    simp only [markedExpr,hb,if_true,denote]
    change contextQuotient (deletedLanguage (k+1)) (unaryFrame (k+1-markLevel A)) ∩
      denote (deletedLanguage (k+1)) hasUnaryExpr = deletedLanguage (markLevel A)
    rw [hasUnaryExpr_denote]
    by_cases htop : markLevel A=k+1
    · rw [htop,Nat.sub_self]
      change exemplars (deletedLanguage (k+1)) {unaryFrame 0} ∩ _ = _
      rw [deletedLanguage_root_frame]
      ext w
      exact ⟨fun h => h.1,fun h => ⟨h,(deleted_iff_marked h.1).mp h⟩⟩
    · let d := k+1-markLevel A-1
      have he : markLevel A+(d+1)=k+1 := by dsimp [d]; omega
      have hd : k+1-markLevel A=d+1 := by dsimp [d]; omega
      have hf := deletedLanguage_inner_frame (markLevel A) d
      rw [he] at hf
      change exemplars (deletedLanguage (k+1)) {unaryFrame (k+1-markLevel A)} ∩ _ = _
      rw [hd,hf]
      ext w
      exact ⟨fun h => (deleted_iff_marked h.1).mpr h.2,
        fun h => ⟨h.1,(deleted_iff_marked h.1).mp h⟩⟩

theorem markedExpr_spp (k : Nat) :
    SoundPrefixedPoint (markRules (k+1)) {markedStart k}
      (fun A => denote (deletedLanguage (k+1)) (markedExpr A)) := by
  have he : (fun A : MarkNT (k+1) => denote (deletedLanguage (k+1)) (markedExpr A)) =
      (fun A => closure (grammarLanguage (markRules (k+1)) {markedStart k}) (markKernel A)) := by
    funext A
    rw [markRules_initial_language]
    exact markedExpr_denote k A
  rw [he]
  exact markedGrammar_untyped_kernel_spp k

theorem unaryWrap_unaryWord (i d : Nat) :
    unaryWrap d (unaryWord i)=unaryWord (i+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [unaryWrap,ih,show i+(d+1)=i+d+1 by omega,unaryWord_succ]

theorem unaryFrame_occurs_unaryWord (i n : Nat) (hi : i≤n) :
    unaryFrame (n-i)∈ContextsOf ({unaryWord n} : Set (Word Letter)) := by
  refine ⟨unaryWord i,?_⟩
  change (unaryFrame (n-i)).1++unaryWord i++(unaryFrame (n-i)).2=unaryWord n
  rw [← unaryWrap_eq,unaryWrap_unaryWord,show i+(n-i)=n by omega]

theorem unary_atom_cover (n : Nat) (hn : 0<n) :
    ∃ d∈deletedLanguage n, d.length≤(n+1)^2 ∧
      ∀ A : MarkNT n, unaryFrame (n-markLevel A)∈ContextsOf ({d} : Set (Word Letter)) := by
  refine ⟨unaryWord n,(deleted_iff_marked (unaryWord_mem n)).mpr (unaryWord_has_mark n hn),?_,?_⟩
  · rw [unaryWord_length]
    nlinarith
  · intro A
    exact unaryFrame_occurs_unaryWord (markLevel A) n (markLevel_le A)

end KuriyamaMathlib.BracketedDoubling
