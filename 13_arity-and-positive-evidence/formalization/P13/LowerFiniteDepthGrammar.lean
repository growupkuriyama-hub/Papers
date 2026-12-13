import P13.LowerAllRuleThickness
import P13.LowerPadGrammar

/-! Remove unused Boolean-labelled nonterminals entirely before
the positive good-MCFG translation. The remaining labels are
exactly the n+1 depths; every depth has a rule and a short yield. -/
namespace P13.Lower.WitnessGrammar
open P11.FixedTyping P13.OriginalThickness

variable {A : Type*}

private def eraseTag (n : ℕ) (r : Bounded n × List (A⊕Bounded n)) :
    Fin (n+1) × List (A⊕Fin (n+1)) :=
  (r.1.2,r.2.map (Sum.map id Prod.snd))

private def insertTag {n : ℕ} (i : Fin (n+1)) : Bounded n := (false,i)

def rootDepth (n : ℕ) : Fin (n+1) := ⟨n,by omega⟩

noncomputable def depthGrammar (a b xi : Word A) (n : ℕ) : GeneralCFG (Fin (n+1)) A := by
  classical
  exact ⟨{rootDepth n},(allGrammar a b xi n).rules.image (eraseTag n)⟩

private theorem drop_rule {a b xi : Word A} {n : ℕ} {X : Bounded n} {rhs : List (A⊕Bounded n)}
    (hr : (X,rhs)∈(allGrammar a b xi n).rules) :
    (X.2,rhs.map (Sum.map id Prod.snd))∈(depthGrammar a b xi n).rules := by
  classical
  exact Finset.mem_image.mpr ⟨_,hr,rfl⟩

private theorem all_body {a b xi : Word A} {n : ℕ} {X : Bounded n} {rhs : List (A⊕Bounded n)}
    (hr : (X,rhs)∈(allGrammar a b xi n).rules) :
    X.1=false ∧ ∀ Y, Sum.inr Y∈rhs → Y.1=false := by
  classical
  obtain ⟨hR,hTag⟩ := Finset.mem_filter.mp hr
  refine ⟨hTag,?_⟩
  obtain ⟨body,hbody,hB⟩ := Finset.mem_image.mp hR
  obtain ⟨hHead,hRhs⟩ := Prod.mk.inj hB
  subst X
  subst rhs
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hbody
  cases k <;> simp_all [rule,LitRule.spell,cap]

private theorem cancelTag {n : ℕ} (rhs : List (A⊕Bounded n))
    (h : ∀ Y, Sum.inr Y∈rhs → Y.1=false) :
    (rhs.map (Sum.map id Prod.snd)).map (Sum.map id insertTag)=rhs := by
  induction rhs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun Y hy => h Y (List.mem_cons_of_mem _ hy))
    cases x with
    | inl a => exact congrArg (Sum.inl a::·) ht
    | inr X =>
      have hX := h X List.mem_cons_self
      obtain ⟨tag,i⟩ := X
      change tag=false at hX
      subst tag
      exact congrArg (Sum.inr (false,i)::·) ht

private theorem raise_rule {a b xi : Word A} {n : ℕ} {X : Fin (n+1)}
    {rhs : List (A⊕Fin (n+1))} (hr : (X,rhs)∈(depthGrammar a b xi n).rules) :
    (insertTag X,rhs.map (Sum.map id insertTag))∈(allGrammar a b xi n).rules := by
  classical
  obtain ⟨⟨head,orig⟩,hOrig,he⟩ := Finset.mem_image.mp hr
  have ⟨hX,hRhs⟩ := Prod.mk.inj he
  have hb := all_body hOrig
  obtain ⟨tag,i⟩ := head
  have hh : tag=false := hb.1
  subst tag
  change i=X at hX
  subst X
  rw [←hRhs,cancelTag _ hb.2]
  exact hOrig

theorem depth_lang (a b xi : Word A) (n : ℕ) :
    (depthGrammar a b xi n).lang=(allGrammar a b xi n).lang := by
  ext w
  constructor
  · rintro ⟨X,hX,u,hU,rfl⟩
    have he : X=rootDepth n := Finset.mem_singleton.mp hX
    subst X
    have h0 : insertTag (rootDepth n)=cap n (.all n) := by simp [insertTag,rootDepth,cap]
    refine ⟨cap n (.all n),Finset.mem_singleton_self _,u,?_ ,rfl⟩
    simpa only [←h0] using parse_map insertTag raise_rule hU
  · rintro ⟨X,hX,u,hU,rfl⟩
    have he : X=cap n (.all n) := Finset.mem_singleton.mp hX
    subst X
    have h0 : (cap n (.all n)).2=rootDepth n := by simp [rootDepth,cap]
    refine ⟨rootDepth n,Finset.mem_singleton_self _,u,?_,rfl⟩
    simpa only [←h0] using parse_map Prod.snd drop_rule hU

theorem depth_size (a b xi : Word A) (n : ℕ) :
    (depthGrammar a b xi n).presentationSize ≤ (allGrammar a b xi n).presentationSize := by
  classical
  unfold GeneralCFG.presentationSize
  change (∑ r∈(allGrammar a b xi n).rules.image (eraseTag n),(r.2.length+1)) ≤ _
  calc
    _  ≤  ∑ r∈(allGrammar a b xi n).rules, ((eraseTag n r).2.length+1) :=
      Finset.sum_image_le_of_nonneg (f:=fun r : Fin (n+1) × List (A⊕Fin (n+1)) => r.2.length+1)
        (fun _ _ => Nat.zero_le _)
    _ = _ := Finset.sum_congr rfl (fun _ _ => by simp [eraseTag])

theorem depth_rank (a b xi : Word A) (n : ℕ) : RankAtMost (depthGrammar a b xi n) 2 := by
  classical
  intro r hr
  obtain ⟨old,hO,rfl⟩ := Finset.mem_image.mp hr
  simpa only [eraseTag,rhsRank_map] using all_grammar_rank a b xi n old hO

theorem depth_rule_thickness {a b xi : Word A} {n : ℕ} (he : a.length=b.length)
    (hw : 0<width a xi) :
    RuleThickness (depthGrammar a b xi n) ((4*n+2)*width a xi) := by
  classical
  refine ⟨(all_rule_thickness (n:=n) he hw).1,?_⟩
  intro r
  obtain ⟨old,hOld,hR⟩ := Finset.mem_image.mp r.property
  obtain ⟨X,hX,w,hw',hLen⟩ := (all_rule_thickness (n:=n) he hw).2 ⟨old,hOld⟩
  have h0 : X=cap n (.all n) := Finset.mem_singleton.mp hX
  subst X
  have h1 : (cap n (.all n)).2=rootDepth n := by simp [rootDepth,cap]
  refine ⟨rootDepth n,Finset.mem_singleton_self _,w,?_,hLen⟩
  simpa only [←h1] using Uses.map Prod.snd drop_rule hR.symm hw'

theorem depth_nonempty_rhs {a b xi : Word A} {n : ℕ} (he : a.length=b.length)
    (hw : 0<width a xi) (r : (depthGrammar a b xi n).RuleName) : r.val.2≠[] := by
  classical
  obtain ⟨old,hOld,hR⟩ := Finset.mem_image.mp r.property
  obtain ⟨body,hB,heB⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hOld).1
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hB
  rw [←hR,eraseTag,←heB]
  intro h
  have he0 := List.map_eq_nil_iff.mp h
  change (rule a b xi k).pre.toList.map Sum.inl++_++_=[] at he0
  have he1 := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he0).1).1
  have he2 : (rule a b xi k).pre.length=0 :=
    List.length_eq_zero_iff.mpr (List.map_eq_nil_iff.mp he1)
  cases k <;> simp only [rule,code_length he] at he2 <;> omega

theorem depth_each_head (a b xi : Word A) (n : ℕ) (X : Fin (n+1)) :
    ∃ rhs, (X,rhs)∈(depthGrammar a b xi n).rules := by
  classical
  have hI : X.val ≤ n := by omega
  have hKey (k : Key) (hk : k.legal n)
      (hTag : (cap n (rule a b xi k).head).1=false)
      (hX : (cap n (rule a b xi k).head).2=X) :
      ∃ rhs, (X,rhs)∈(depthGrammar a b xi n).rules := by
    have hR : (cap n (rule a b xi k).head,(rule a b xi k).spell n)∈(allGrammar a b xi n).rules :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,rule_mem hk,rfl⟩,hTag⟩
    exact ⟨_, hX ▸ drop_rule hR⟩
  obtain ⟨i,hi⟩ := X
  cases i with
  | zero => exact hKey .leaf trivial rfl (Fin.ext (by simp [rule,cap]))
  | succ i =>
    have hi' : i<n := by omega
    apply hKey (.reduce i) hi' rfl
    apply Fin.ext
    simp only [rule,cap,Fin.val_mk]
    exact min_eq_left hI

end P13.Lower.WitnessGrammar
