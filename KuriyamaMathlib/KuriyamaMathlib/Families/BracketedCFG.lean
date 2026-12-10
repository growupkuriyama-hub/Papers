import KuriyamaMathlib.CFG.LeastSemantics
import KuriyamaMathlib.Families.BracketedEnumeration

/-! Exact finite CFG for the full five-letter language. The levels are
Fin (h+1), with level h as sole initial symbol. The manuscript's extra
start rule S₀ → E_h simply delegates to this initial level. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

def levelRules (h : Nat) : MixedRules (Fin (h + 1)) Letter :=
  fun A rhs =>
    (A.val = 0 ∧ rhs = [Sum.inr Letter.leaf]) ∨
    ∃ B : Fin (h + 1), A.val = B.val + 1 ∧
      (rhs = [Sum.inr unaryOpen, Sum.inl B, Sum.inr unaryClose] ∨
       rhs = [Sum.inr binaryOpen, Sum.inl B, Sum.inl B, Sum.inr binaryClose])

theorem levelRules_closed (h : Nat) :
    GrammarClosed (levelRules h) (fun A => fullLanguage A.val) := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  rcases hr with ⟨hA, rfl⟩ | ⟨B, hAB, hR⟩
  · rcases hw with ⟨tail, rfl, ht⟩
    have ht' : tail = [] := ht
    subst tail
    change [Letter.leaf] ∈ fullLanguage A.val
    rw [hA]
    exact ⟨Tree.leaf, rfl⟩
  · rcases hR with rfl | rfl
    · rcases hw with ⟨tail, rfl, ht⟩
      rcases ht with ⟨x, r, rfl, hx, hr⟩
      rcases hr with ⟨e, rfl, he⟩
      have he' : e = [] := he
      subst e
      obtain ⟨t, rfl⟩ := hx
      change (unaryOpen :: (t.serialize ++ [unaryClose])) ∈ fullLanguage A.val
      rw [hAB]
      exact ⟨Tree.unary t, rfl⟩
    · rcases hw with ⟨tail, rfl, ht⟩
      rcases ht with ⟨x, t, rfl, hx, ht⟩
      rcases ht with ⟨y, r, rfl, hy, hr⟩
      rcases hr with ⟨e, rfl, he⟩
      have he' : e = [] := he
      subst e
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := hy
      change (binaryOpen :: (l.serialize ++ (r.serialize ++ [binaryClose]))) ∈
        fullLanguage A.val
      rw [hAB]
      exact ⟨Tree.binary l r, by simp only [Tree.serialize, List.singleton_append, List.cons_append,
        List.nil_append, List.append_assoc]⟩

theorem tree_mem_levelRules (h : Nat) {n : Nat} (t : Tree n) :
    ∀ A : Fin (h + 1), A.val = n →
      t.serialize ∈ LeastClosedLanguage (levelRules h) A := by
  induction t with
  | leaf =>
    intro A hA
    apply leastClosed_closed (levelRules h) A
    exact ⟨[Sum.inr Letter.leaf], Or.inl ⟨hA, rfl⟩, ⟨[], rfl, rfl⟩⟩
  | @unary n t ih =>
    intro A hA
    let B : Fin (h + 1) := ⟨n, by have ha := A.isLt; omega⟩
    have ht := ih B rfl
    apply leastClosed_closed (levelRules h) A
    refine ⟨[Sum.inr unaryOpen, Sum.inl B, Sum.inr unaryClose],
      Or.inr ⟨B, hA, Or.inl rfl⟩, ?_⟩
    exact ⟨t.serialize ++ [unaryClose], rfl, t.serialize, [unaryClose],
      rfl, ht, [], rfl, rfl⟩
  | @binary n l r ihl ihr =>
    intro A hA
    let B : Fin (h + 1) := ⟨n, by have ha := A.isLt; omega⟩
    have hl := ihl B rfl
    have hr := ihr B rfl
    apply leastClosed_closed (levelRules h) A
    refine ⟨[Sum.inr binaryOpen, Sum.inl B, Sum.inl B, Sum.inr binaryClose],
      Or.inr ⟨B, hA, Or.inr rfl⟩, ?_⟩
    refine ⟨l.serialize ++ r.serialize ++ [binaryClose], rfl,
      l.serialize, r.serialize ++ [binaryClose], ?_, hl,
      r.serialize, [binaryClose], rfl, hr, [], rfl, rfl⟩
    exact List.append_assoc _ _ _

theorem levelRules_language (h : Nat) (A : Fin (h + 1)) :
    LeastClosedLanguage (levelRules h) A = fullLanguage A.val := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (levelRules_closed h) A
  · rintro w ⟨t, rfl⟩
    exact tree_mem_levelRules h t A rfl

theorem levelRules_initial_language (h : Nat) :
    grammarLanguage (levelRules h) ({Fin.last h} : Set (Fin (h + 1))) =
      fullLanguage h := by
  ext w
  constructor
  · rintro ⟨A, hA, hw⟩
    have he : A = Fin.last h := hA
    subst A
    rw [levelRules_language] at hw
    exact hw
  · intro hw
    refine ⟨Fin.last h, by simp, ?_⟩
    rw [levelRules_language]
    exact hw

end KuriyamaMathlib.BracketedDoubling
