import P13.LowerFiveGeneralCFG
import P13.OriginalRuleUseTools
import P13.LowerGrammarRank

/-! Add the two fixed external words with a single fresh start rule.
The source nonterminals and rules are otherwise unchanged. -/
namespace P13.Lower.PadGrammar
open P11.FixedTyping P13.OriginalThickness FreeMonoid

variable {N A : Type*} (G : GeneralCFG N A)

private abbrev Label (N : Type*) := Unit ⊕ N
private def head : Label N := .inl ()

private def liftSym : A⊕N → A⊕Label N := Sum.map id Sum.inr

private def dropSym (fallback : N) : A⊕Label N→A⊕N
  | .inl a => .inl a
  | .inr (.inr X) => .inr X
  | .inr (.inl _) => .inr fallback

private def startRhs (P Q : Word A) (start : N) : List (A⊕Label N) :=
  P.toList.map .inl++[.inr (.inr start)]++Q.toList.map .inl

noncomputable def grammar (P Q : Word A) (start : N) : GeneralCFG (Label N) A := by
  classical
  exact ⟨{head},insert (head,startRhs P Q start)
    (G.rules.image fun r => (.inr r.1,r.2.map liftSym))⟩

private theorem rule_right {P Q : Word A} {start X : N} {rhs : List (A⊕Label N)}
    (h : (Sum.inr X,rhs)∈(grammar G P Q start).rules) :
    ∃ r, (X,r)∈G.rules ∧ rhs=r.map liftSym := by
  classical
  rcases Finset.mem_insert.mp h with hEq|hOld
  · cases congrArg Prod.fst hEq
  · obtain ⟨⟨Y,r⟩,hr,eq⟩ := Finset.mem_image.mp hOld
    have hY : Y=X := Sum.inr.inj (congrArg Prod.fst eq)
    subst Y
    exact ⟨r,hr,(congrArg Prod.snd eq).symm⟩

private theorem rule_left {P Q : Word A} {start : N} {rhs : List (A⊕Label N)}
    (h : (head,rhs)∈(grammar G P Q start).rules) : rhs=startRhs P Q start := by
  classical
  rcases Finset.mem_insert.mp h with hEq|hOld
  · exact congrArg Prod.snd hEq
  · obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hOld
    cases congrArg Prod.fst eq

theorem lift_parse {P Q : Word A} {start : N} {xs : List (A⊕N)} {w : List A}
    (p : G.Parse xs w) : (grammar G P Q start).Parse (xs.map liftSym) w := by
  classical
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter ih
  | step h _ _ ih₁ ih₂ =>
    exact .step (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,h,rfl⟩)) ih₁ ih₂

private theorem drop_map (X : N) (xs : List (A⊕N)) :
    (xs.map liftSym).map (dropSym X)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> exact congrArg (_ :: ·) ih

theorem drop_parse {P Q : Word A} {start : N} {xs : List (A⊕Label N)} {w : List A}
    (p : (grammar G P Q start).Parse xs w) :
    Sum.inr head∉xs → G.Parse (xs.map (dropSym start)) w := by
  intro hNo
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter (ih (fun h => hNo (List.mem_cons_of_mem _ h)))
  | @step X rhs rs u v h _ _ ih₁ ih₂ =>
    cases X with
    | inl x =>
      cases x
      exact (hNo List.mem_cons_self).elim
    | inr X =>
      obtain ⟨orig,ho,rfl⟩ := rule_right G h
      have hn : Sum.inr head∉orig.map liftSym := by
        intro h
        obtain ⟨a,_,ha⟩ := List.mem_map.mp h
        cases a <;> cases ha
      have ih := ih₁ hn
      rw [drop_map] at ih
      exact .step ho ih (ih₂ (fun hx => hNo (List.mem_cons_of_mem _ hx)))

private theorem leading_literals {N : Type*} {G : GeneralCFG N A} (pre : List A)
    {ss : List (A⊕N)} {w : List A} (h : G.Parse (pre.map .inl++ss) w) :
    ∃ u, G.Parse ss u ∧ w=pre++u := by
  induction pre generalizing w with
  | nil => exact ⟨w,h,rfl⟩
  | cons a pre ih =>
    cases h with
    | letter h =>
      obtain ⟨u,hu,he⟩ := ih h
      exact ⟨u,hu,congrArg (a::·) he⟩

private theorem literal_parse {N : Type*} {G : GeneralCFG N A} (w : List A) :
    G.Parse (w.map .inl) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .letter ih

theorem parse_padded {P Q : Word A} {start : N} {w : List A}
    (hp : G.Parse [.inr start] w) :
    (grammar G P Q start).Parse [.inr head] ((P.toList++w)++Q.toList) := by
  classical
  have hl := literal_parse (G:=grammar G P Q start) P.toList
  have hr := literal_parse (G:=grammar G P Q start) Q.toList
  have hm := lift_parse G (P:=P) (Q:=Q) (start:=start) hp
  have hR : (grammar G P Q start).Parse (startRhs P Q start) ((P.toList++w)++Q.toList) :=
    (hl.append hm).append hr
  simpa only [List.append_nil] using
    (GeneralCFG.Parse.step (Finset.mem_insert_self _ _) hR (GeneralCFG.Parse.nil (G:=grammar G P Q start)))

private theorem literal_yield {N : Type*} {G : GeneralCFG N A}
    {p w : List A} (h : G.Parse (p.map Sum.inl) w) : w=p := by
  have h' : G.Parse (p.map Sum.inl++[]) w := by simpa using h
  obtain ⟨u,hu,he⟩ := leading_literals p h'
  cases hu
  simpa only [List.append_nil] using he

theorem parse_unpad {P Q : Word A} {start : N} {w : List A}
    (hp : (grammar G P Q start).Parse [.inr head] w) :
    ∃ u, G.Parse [.inr start] u ∧ w=P.toList++u++Q.toList := by
  cases hp with
  | step h p q =>
    have he := rule_left G h
    rw [he] at p
    cases q
    obtain ⟨v,r,hv,hr,hspell⟩ := split_parse p
    obtain ⟨l,u,hl,hu,hw⟩ := split_parse hv
    have hU : G.Parse [.inr start] u := drop_parse G hu (by simp [head])
    exact ⟨u,hU,by simp only [List.append_nil,hspell,hw,literal_yield hl,literal_yield hr]⟩

theorem grammar_lang {P Q : Word A} {start : N} (hInit : G.initial={start}) :
    (grammar G P Q start).lang={z | ∃ w∈G.lang, P*w*Q=z} := by
  ext z
  constructor
  · rintro ⟨X,hX,w,hw,rfl⟩
    have he : X=head := Finset.mem_singleton.mp hX
    subst X
    obtain ⟨u,hu,hSpell⟩ := parse_unpad G hw
    refine ⟨ofList u,⟨start,by rw [hInit]; exact Finset.mem_singleton_self _,u,hu,rfl⟩,?_⟩
    have h := congrArg FreeMonoid.ofList hSpell
    simp only [ofList_append,ofList_toList] at h
    exact h.symm
  · rintro ⟨w,⟨X,hX,u,hu,rfl⟩,rfl⟩
    rw [hInit] at hX
    obtain rfl := Finset.mem_singleton.mp hX
    exact ⟨head,Finset.mem_singleton_self _,_,parse_padded G hu,by simp only [ofList_append,ofList_toList]⟩

theorem grammar_size (P Q : Word A) (start : N) :
    (grammar G P Q start).presentationSize≤G.presentationSize+P.length+Q.length+2 := by
  classical
  let f (r : N × List (A⊕N)) : Label N × List (A⊕Label N) :=
    (.inr r.1,r.2.map liftSym)
  have hn : (head,startRhs P Q start)∉G.rules.image f := by
    intro h
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp h
    cases congrArg Prod.fst he
  unfold GeneralCFG.presentationSize
  change (∑ r ∈ insert (head,startRhs P Q start) (G.rules.image f), (r.2.length+1))≤_
  rw [Finset.sum_insert hn]
  have hm : (∑ r ∈ G.rules.image f, (r.2.length+1))≤∑ r ∈ G.rules, (r.2.length+1) := by
    calc
      _ ≤ ∑ r ∈ G.rules, ((f r).2.length+1) :=
        Finset.sum_image_le_of_nonneg (g:=f) (f:=fun r : Label N × List (A⊕Label N) => r.2.length+1) (fun _ _ => Nat.zero_le _)
      _ = _ := Finset.sum_congr rfl (fun _ _ => by simp only [f,List.length_map])
  simp only [startRhs,List.length_append,List.length_map,List.length_singleton] at *
  change _≤G.presentationSize+P.toList.length+Q.toList.length+2
  exact (Nat.add_le_add_left hm _).trans_eq (by unfold GeneralCFG.presentationSize; omega)

theorem grammar_rule_thickness {P Q : Word A} {start : N} {T : ℕ}
    (hInit : G.initial={start}) (hTG : RuleThickness G T)
    (hShort : ∃ w, G.Parse [.inr start] w ∧ w.length ≤ T) :
    RuleThickness (grammar G P Q start) (P.length+T+Q.length) := by
  classical
  let J := grammar G P Q start
  let startKey : J.RuleName := ⟨(head,startRhs P Q start),Finset.mem_insert_self _ _⟩
  have hPos : 0<P.length+T+Q.length := by have := hTG.1; omega
  refine ⟨hPos,?_⟩
  intro r
  refine ⟨head,Finset.mem_singleton_self _,?_⟩
  have hp (u : List A) (hLen : u.length ≤ T) :
      ((P.toList++u)++Q.toList).length ≤ P.length+T+Q.length := by
    simp only [List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add_left hLen _) _
  rcases Finset.mem_insert.mp r.property with hEq|hOld
  · have er : r=startKey := Subtype.ext hEq
    subst r
    obtain ⟨u,hu,hU⟩ := hShort
    have hR : J.Parse (startRhs P Q start) ((P.toList++u)++Q.toList) := by
      exact ((parse_literals P.toList).append (lift_parse G (P:=P) (Q:=Q) (start:=start) hu)).append
        (parse_literals Q.toList)
    exact ⟨_,uses_at_root startKey hR,hp u hU⟩
  · obtain ⟨old,hOld,hName⟩ := Finset.mem_image.mp hOld
    let origin : G.RuleName := ⟨old,hOld⟩
    obtain ⟨X,hX,u,hU,hLen⟩ := hTG.2 origin
    have hX' : X=start := Finset.mem_singleton.mp (hInit ▸ hX)
    subst X
    have hRule {X rhs} (h : (X,rhs)∈G.rules) :
        (Sum.inr X,rhs.map (Sum.map id Sum.inr))∈J.rules :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,h,rfl⟩)
    have hMark : Uses J r [.inr (.inr start)] u :=
      Uses.map Sum.inr hRule hName.symm hU
    have hR : Uses J r (startRhs P Q start) ((P.toList++u)++Q.toList) :=
      (hMark.prepend_literals P.toList).append_parse (parse_literals Q.toList)
    exact ⟨_,hR.singleton_body startKey.property,hp u hLen⟩

theorem grammar_rank {P Q : Word A} {start : N} {k : ℕ}
    (hK : 1 ≤ k) (hRank : RankAtMost G k) :
    RankAtMost (grammar G P Q start) k := by
  classical
  intro r h
  rcases Finset.mem_insert.mp h with hNew|hOld
  · rw [hNew]
    simpa only [startRhs,rhsRank_append,rhsRank_lit,rhsRank,Nat.add_zero,Nat.zero_add] using hK
  · obtain ⟨old,hMem,rfl⟩ := Finset.mem_image.mp hOld
    simpa only [liftSym,rhsRank_map] using hRank old hMem

theorem grammar_positive_rhs {P Q : Word A} {start : N}
    (h : ∀ r∈G.rules, r.2≠[]) : ∀ r∈(grammar G P Q start).rules, r.2≠[] := by
  classical
  intro r hR
  rcases Finset.mem_insert.mp hR with hNew|hOld
  · rw [hNew]
    simp [startRhs]
  · obtain ⟨r,hMem,rfl⟩ := Finset.mem_image.mp hOld
    exact fun he => h _ hMem (List.map_eq_nil_iff.mp he)

theorem grammar_each_head {P Q : Word A} {start : N}
    (h : ∀ X, ∃ rhs, (X,rhs)∈G.rules) :
    ∀ X, ∃ rhs, (X,rhs)∈(grammar G P Q start).rules := by
  classical
  intro X
  cases X with
  | inl x =>
    cases x
    exact ⟨startRhs P Q start,Finset.mem_insert_self _ _⟩
  | inr X =>
    obtain ⟨r,hr⟩ := h X
    exact ⟨r.map liftSym,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hr,rfl⟩)⟩

end P13.Lower.PadGrammar
