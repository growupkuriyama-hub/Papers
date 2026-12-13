import P13.LowerAllGrammar
import P13.OriginalRuleUseTools
import P13.LowerGrammarRank

/-! A marked use of every all-rule fits in a linear-length sentence:
descend by unary rules, use the marked rule once, complete each of
its at most two children by the all-unary history. -/
namespace P13.Lower.WitnessGrammar
open P11.FixedTyping P13.OriginalThickness FreeMonoid

variable {A : Type*}

private def label (n i : ℕ) : Bounded n := cap n (.all i)

private theorem all_key_rule {a b xi : Word A} {n : ℕ} {k : Key}
    (hk : k.legal n) (hHead : (cap n (rule a b xi k).head).1=false) :
    (cap n (rule a b xi k).head,(rule a b xi k).spell n)∈(allGrammar a b xi n).rules := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,rule_mem hk,rfl⟩,hHead⟩

private theorem all_leaf {a b xi : Word A} {n : ℕ} :
    (label n 0, (code a b xi Source.leaf).toList.map Sum.inl)∈(allGrammar a b xi n).rules := by
  simpa only [label,rule,LitRule.spell,List.map_nil,List.append_nil,toList_one] using
    (all_key_rule (a:=a) (b:=b) (xi:=xi) (n:=n) (k:=.leaf) trivial rfl)

private theorem all_reduce {a b xi : Word A} {n i : ℕ} (hi : i<n) :
    (label n (i+1),(code a b xi Source.reduced).toList.map Sum.inl++
      [.inr (label n i)]++(code a b xi Source.closeReduced).toList.map Sum.inl)
      ∈(allGrammar a b xi n).rules := by
  simpa only [label,rule,LitRule.spell,List.map_cons,List.map_nil] using
    (all_key_rule (a:=a) (b:=b) (xi:=xi) (n:=n) (k:=.reduce i) hi rfl)

private theorem wrap_parse {N : Type*} {G : GeneralCFG N A} {X : N} {a b : List A}
    {children : List (A⊕N)} {w : List A}
    (h : (X,a.map Sum.inl++children++b.map Sum.inl)∈G.rules)
    (p : G.Parse children w) :
    G.Parse [.inr X] (a++w++b) :=
  parse_singleton h ((parse_literals a).append p |>.append (parse_literals b))

theorem all_unary_short {a b xi : Word A} {n : ℕ} (he : a.length=b.length) :
    ∀ i  ≤  n, ∃ w, (allGrammar a b xi n).Parse [.inr (label n i)] w ∧
      w.length=(2*i+1)*width a xi := by
  intro i h
  induction i with
  | zero =>
    refine ⟨_,parse_singleton all_leaf (parse_literals _),?_⟩
    change (code a b xi Source.leaf).length=_
    simp only [code_length he,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
  | succ i ih =>
    obtain ⟨w,hw,hlen⟩ := ih (by omega)
    refine ⟨_,wrap_parse (all_reduce (show i<n by omega)) hw,?_⟩
    let k := width a xi
    simp only [List.length_append]
    change (code a b xi Source.reduced).length+w.length+(code a b xi Source.closeReduced).length=_
    rw [code_length he,code_length he,hlen,Nat.mul_succ]
    change k+(2*i+1)*k+k=(2*i+2+1)*k
    simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul]
    omega

private theorem choose_at_rule {a b xi : Word A} {n : ℕ} (he : a.length=b.length)
    (r : (allGrammar a b xi n).RuleName) :
    ∃ i  ≤  n, r.val.1=label n i ∧ ∃ w,
      Uses (allGrammar a b xi n) r [.inr (label n i)] w ∧
      w.length  ≤  (4*i+2)*width a xi := by
  classical
  have hR := Finset.mem_filter.mp r.property
  obtain ⟨body,hbody,hRdef⟩ := Finset.mem_image.mp hR.1
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hbody
  have hLegal := mem_keys.mp hk
  have hHead := congrArg Prod.fst hRdef
  have hRhs := congrArg Prod.snd hRdef
  have hHeadType := hR.2
  rw [←hHead] at hHeadType
  let d := width a xi
  cases k with
  | leaf =>
    refine ⟨0,Nat.zero_le _,hHead.symm,(code a b xi Source.leaf).toList,?_,?_⟩
    · have hh : r.val.1=label n 0 := hHead.symm
      rw [←hh]
      apply uses_at_root r
      rw [←hRhs]
      simpa only [rule,LitRule.spell,List.map_nil,List.append_nil,toList_one] using
        (parse_literals (G:=allGrammar a b xi n) (code a b xi Source.leaf).toList)
    · change (code a b xi Source.leaf).length  ≤  (4*0+2)*d
      rw [code_length he]
      omega
  | full i =>
    have hi : i+1  ≤  n := Nat.succ_le_of_lt hLegal
    obtain ⟨v,hv,hLen⟩ := all_unary_short (n:=n) he i (by omega)
    let W := (code a b xi Source.full).toList++(v++v)++(code a b xi Source.closeFull).toList
    refine ⟨i+1,hi,hHead.symm,W,?_,?_⟩
    · have hh : r.val.1=label n (i+1) := hHead.symm
      rw [←hh]
      apply uses_at_root r
      rw [←hRhs]
      exact ((parse_literals _).append (hv.append hv)).append (parse_literals _)
    · dsimp only [W]
      simp only [List.length_append]
      change (code a b xi Source.full).length+(v.length+v.length)+(code a b xi Source.closeFull).length  ≤  _
      rw [code_length he,code_length he,hLen]
      change d+((2*i+1)*d+(2*i+1)*d)+d ≤ (4*(i+1)+2)*d
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.two_mul,Nat.mul_assoc]
      omega
  | reduce i =>
    have hi : i+1  ≤  n := Nat.succ_le_of_lt hLegal
    obtain ⟨v,hv,hLen⟩ := all_unary_short (n:=n) he i (by omega)
    let W := (code a b xi Source.reduced).toList++v++(code a b xi Source.closeReduced).toList
    refine ⟨i+1,hi,hHead.symm,W,?_,?_⟩
    · have hh : r.val.1=label n (i+1) := hHead.symm
      rw [←hh]
      apply uses_at_root r
      rw [←hRhs]
      exact ((parse_literals _).append hv).append (parse_literals _)
    · dsimp only [W]
      simp only [List.length_append]
      change (code a b xi Source.reduced).length+v.length+(code a b xi Source.closeReduced).length  ≤  _
      rw [code_length he,code_length he,hLen]
      change d+(2*i+1)*d+d ≤ (4*(i+1)+2)*d
      have hh : (2*i)*d ≤ (4*i)*d := by
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_right i (show 2 ≤ 4 by decide)
        exact this
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.two_mul] at hh ⊢
      omega
  | requireReduce i => cases hHeadType
  | requireLeft i => cases hHeadType
  | requireRight i => cases hHeadType

private theorem descend {a b xi : Word A} {n : ℕ} (he : a.length=b.length)
    {r : (allGrammar a b xi n).RuleName} {i : ℕ} {w : List A}
    (p : Uses (allGrammar a b xi n) r [.inr (label n i)] w) :
    ∀ j, i+j ≤ n → ∃ v, Uses (allGrammar a b xi n) r [.inr (label n (i+j))] v ∧
      v.length ≤ w.length+(2*j)*width a xi := by
  intro j
  induction j with
  | zero => intro _; exact ⟨w,p,by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨v,hv,hLen⟩ := ih (by omega)
    let U := (code a b xi Source.reduced).toList
    let V := (code a b xi Source.closeReduced).toList
    refine ⟨U++v++V, Uses.singleton_body (all_reduce (show i+j<n by omega))
      ((hv.prepend_literals U).append_parse (parse_literals V)),?_⟩
    simp only [List.length_append]
    change (code a b xi Source.reduced).length+v.length+(code a b xi Source.closeReduced).length  ≤  _
    rw [code_length he,code_length he]
    have e : (2*(j+1))*width a xi=(2*j)*width a xi+2*width a xi := by
      rw [Nat.mul_succ 2 j,Nat.add_mul]
    rw [e]
    omega

theorem all_rule_thickness {a b xi : Word A} {n : ℕ} (he : a.length=b.length) (hw : 0<width a xi) :
    RuleThickness (allGrammar a b xi n) ((4*n+2)*width a xi) := by
  refine ⟨Nat.mul_pos (by omega) hw,?_⟩
  intro r
  obtain ⟨i,hi,_,w,hw',hlen⟩ := choose_at_rule he r
  obtain ⟨u,hu,hU⟩ := descend he hw' (n-i) (by omega)
  have heq : i+(n-i)=n := Nat.add_sub_of_le hi
  rw [heq] at hu
  refine ⟨label n n,Finset.mem_singleton_self _,u,hu,?_⟩
  let d := width a xi
  have hp : (2*(n-i))*d+(4*i+2)*d  ≤  (4*n+2)*d := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  change u.length ≤ (4*n+2)*d
  change u.length≤w.length+(2*(n-i))*d at hU
  change w.length≤(4*i+2)*d at hlen
  omega

theorem all_grammar_rank (a b xi : Word A) (n : ℕ) :
    RankAtMost (allGrammar a b xi n) 2 := by
  classical
  intro r hR
  obtain ⟨rule',hRule,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hRule
  change rhsRank ((rule a b xi k).spell n) ≤ 2
  rw [LitRule.spell,rhsRank_append,rhsRank_append,rhsRank_lit,rhsRank_children,rhsRank_lit]
  cases k <;> simp [rule]

end P13.Lower.WitnessGrammar
