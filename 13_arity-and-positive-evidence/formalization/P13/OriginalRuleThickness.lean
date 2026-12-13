import P11.GeneralPositiveThickness

/-! A rule-use thickness bound supplies the ordinary positive
thickness required after binarization and empty-yield elimination.
A single selected letter is enough: when a short candidate is
empty, all other components can keep their empty yields. -/
namespace P13.OriginalThickness
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

variable {N A : Type*} {G : GeneralCFG N A}

inductive Uses (G : GeneralCFG N A) (r : G.RuleName) : List (A⊕N) → List A → Prop where
  | here {ss u v} : G.Parse r.val.2 u → G.Parse ss v →
      Uses G r (.inr r.val.1::ss) (u++v)
  | letter {a ss u} : Uses G r ss u → Uses G r (.inl a::ss) (a::u)
  | body {X rhs ss u v} : (X,rhs)∈G.rules → Uses G r rhs u → G.Parse ss v →
      Uses G r (.inr X::ss) (u++v)
  | later {X rhs ss u v} : (X,rhs)∈G.rules → G.Parse rhs u → Uses G r ss v →
      Uses G r (.inr X::ss) (u++v)

def RuleThickness (G : GeneralCFG N A) (T : ℕ) : Prop :=
  0<T ∧ ∀ r : G.RuleName, ∃ X∈G.initial, ∃ w, Uses G r [.inr X] w ∧ w.length≤T

def LocalRuleCap (G : GeneralCFG N A) (T : ℕ) : Prop :=
  ∀ r : G.RuleName, ∃ w, G.Parse r.val.2 w ∧ w.length≤T

theorem Uses.rule_yield {r : G.RuleName} {ss : List (A⊕N)} {w : List A}
    (h : Uses G r ss w) : ∃ v, G.Parse r.val.2 v ∧ v.length≤w.length := by
  induction h with
  | here hr _ => exact ⟨_,hr,by rw [List.length_append]; exact Nat.le_add_right ..⟩
  | letter _ ih =>
    obtain ⟨u,hu,hL⟩ := ih
    exact ⟨u,hu,hL.trans (Nat.le_succ _)⟩
  | body _ _ _ ih =>
    obtain ⟨u,hu,hL⟩ := ih
    exact ⟨u,hu,hL.trans (by rw [List.length_append]; exact Nat.le_add_right ..)⟩
  | later _ _ _ ih =>
    obtain ⟨u,hu,hL⟩ := ih
    exact ⟨u,hu,hL.trans (by rw [List.length_append]; exact Nat.le_add_left ..)⟩

theorem RuleThickness.local_rule {T : ℕ} (h : RuleThickness G T) : LocalRuleCap G T := by
  intro r
  obtain ⟨_,_,_,hUse,hu⟩ := h.2 r
  obtain ⟨w,hw,hlen⟩ := hUse.rule_yield
  exact ⟨w,hw,hlen.trans hu⟩

theorem split_parse {l r : List (A⊕N)} {w : List A} (h : G.Parse (l++r) w) :
    ∃ u v, G.Parse l u ∧ G.Parse r v ∧ w=u++v := by
  induction l generalizing w with
  | nil => exact ⟨[],w,.nil,h,rfl⟩
  | cons x l ih =>
    cases x with
    | inl a =>
      cases h with
      | letter p =>
        obtain ⟨u,v,hu,hv,he⟩ := ih p
        exact ⟨a::u,v,.letter hu,hv,congrArg (a::·) he⟩
    | inr X =>
      cases h with
      | step hr p q =>
        obtain ⟨u,v,hu,hv,he⟩ := ih q
        exact ⟨_,v,.step hr p hu,hv,by rw [he,List.append_assoc]⟩

theorem positive_of_bounded_candidate {T : ℕ} (cap : LocalRuleCap G T)
    {ss : List (A⊕N)} {v : List A} (p : G.Parse ss v) :
    v≠[] → ∀ w, G.Parse ss w → w.length≤T →
      ∃ z, G.Parse ss z ∧ z≠[] ∧ z.length≤T := by
  induction p with
  | nil => intro h; exact (h rfl).elim
  | letter p ih => intro _ w hw hL; cases hw; exact ⟨_,.letter ‹_›,by simp,hL⟩
  | @step X rhs rs u v hr pu pv ihu ihv =>
    intro h w hw hL
    by_cases h0 : w=[]
    · cases hw with
      | @step _ rs' _ u0 v0 hr' p0 q0 =>
        obtain ⟨heL,heR⟩ := List.append_eq_nil_iff.mp h0
        subst u0
        subst v0
        by_cases hu : u=[]
        · have hv : v≠[] := by simpa [hu] using h
          obtain ⟨z,hz,hPos,hLen⟩ := ihv hv [] q0 (Nat.zero_le _)
          exact ⟨z,by simpa only [List.nil_append] using GeneralCFG.Parse.step hr' p0 hz,hPos,hLen⟩
        · obtain ⟨w0,hw0,hT⟩ := cap ⟨(X,rhs),hr⟩
          obtain ⟨z,hz,hPos,hLen⟩ := ihu hu w0 hw0 hT
          exact ⟨z,by simpa only [List.append_nil] using GeneralCFG.Parse.step hr hz q0,hPos,hLen⟩
    · exact ⟨w,hw,h0,hL⟩

variable [DecidableEq N] [DecidableEq A]

omit [DecidableEq N] [DecidableEq A] in
theorem candidate_old {T : ℕ} (cap : LocalRuleCap G T) {X : N} {w : List A}
    (p : G.Parse [.inr X] w) :
    ∃ v, G.Parse [.inr X] v ∧ v.length≤T := by
  cases p with
  | step hr _ _ =>
    obtain ⟨v,hv,hlen⟩ := cap ⟨_,hr⟩
    exact ⟨v,by simpa only [List.append_nil] using GeneralCFG.Parse.step hr hv .nil,hlen⟩

theorem candidate_binary {T : ℕ} (hT : 0<T) (cap : LocalRuleCap G T)
    {X : G.Label} (p : G.binary.Parse X) :
    ∃ w, G.Parse (G.spelling X) w ∧ w.length≤T := by
  rcases X with X|a|⟨r,rs,hs⟩
  · have hp := G.decode p
    change G.Parse [.inr X] p.yield at hp
    exact candidate_old cap hp
  · exact ⟨[a],.letter .nil,hT⟩
  · obtain ⟨v,hv,hlen⟩ := cap r
    obtain ⟨pre,hPre⟩ := hs
    rw [←hPre] at hv
    obtain ⟨u,w,hu,hw,he⟩ := split_parse hv
    rw [he,List.length_append] at hlen
    exact ⟨w,hw,(Nat.le_add_left ..).trans hlen⟩

theorem positive_binary_short {T : ℕ} (hT : 0<T) (cap : LocalRuleCap G T) :
    BinaryCFG.HasShort G.binary.positive T := by
  intro X p
  obtain ⟨q,hq⟩ := positive_parse_lift p
  obtain ⟨w,hw,hLen⟩ := candidate_binary hT cap q
  obtain ⟨z,hz,hPos,hSize⟩ := positive_of_bounded_candidate cap (G.decode q)
    (hq.symm ▸ p.yield_ne_nil) w hw hLen
  have hEnc : ∃ v : G.binary.Parse X, v.yield=z := by
    rcases X with X|a|⟨r,rs,hs⟩
    · exact G.encode_old hz
    · have he := G.singleton_letter_yield hz
      exact ⟨q,(G.singleton_letter_yield (G.decode q)).trans he.symm⟩
    · exact G.encode hz r hs
  obtain ⟨v,hv⟩ := hEnc
  obtain ⟨u,hu⟩ := v.toPositive (hv.symm ▸ hPos)
  exact ⟨u,by simpa only [hu,hv] using hSize⟩

theorem retained_positive_rule_thickness {T : ℕ} (h : RuleThickness G T) :
    BinaryCFG.HasShort G.binary.retained.positive T := by
  intro X p
  obtain ⟨q,hq⟩ := positive_parse_lift p
  let q' := q.forgetRetained
  have hn : q'.yield≠[] := by simpa [q',hq] using p.yield_ne_nil
  obtain ⟨w,_⟩ := q'.toPositive hn
  obtain ⟨w',hlen⟩ := positive_binary_short h.1 h.local_rule w
  obtain ⟨v,hv⟩ := positive_parse_lift w'
  let v' := v.retain X.property.2
  have hn' : v'.yield≠[] := by simpa [v',hv] using w'.yield_ne_nil
  obtain ⟨r,hr⟩ := v'.toPositive hn'
  exact ⟨r,by simpa [hr,v',hv] using hlen⟩

end P13.OriginalThickness
