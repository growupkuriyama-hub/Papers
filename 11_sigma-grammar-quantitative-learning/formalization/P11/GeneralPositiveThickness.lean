import P11.GeneralCFG
import P11.TypedNullableCFG
import P11.PolynomialWordEvidence

/-! Positive normalization charges a path in the original grammar,
not in the larger binary grammar. This avoids multiplying the
thickness once for binarization and again for nullable elimination. -/

namespace P11.FixedTyping.GeneralCFG

open FreeMonoid

variable {N A : Type*} {G : GeneralCFG N A}

/-- A path leading to one literal occurrence. Each selected rule
comes with complete parses for the two lists beside the marked
position, so it never follows a branch of an unproductive rule. -/
inductive PositivePath (G : GeneralCFG N A) : N → Type _ where
  | literal {X : N} {a : A} {l r : List (A ⊕ N)} {u v : List A} :
      (X, l ++ .inl a :: r) ∈ G.rules →
      G.Parse l u → G.Parse r v → PositivePath G X
  | descend {X Y : N} {l r : List (A ⊕ N)} {u v : List A} :
      (X, l ++ .inr Y :: r) ∈ G.rules →
      G.Parse l u → G.Parse r v → PositivePath G Y → PositivePath G X

private def Spot (G : GeneralCFG N A) (ss : List (A ⊕ N)) : Prop :=
  ∃ l x r, ss = l ++ x :: r ∧
    (∃ u, G.Parse l u) ∧ (∃ v, G.Parse r v) ∧
    match x with
    | .inl _ => True
    | .inr Y => Nonempty (PositivePath G Y)

private theorem constructive_spot {ss : List (A ⊕ N)} {w : List A}
    (p : G.Parse ss w) (hw : w ≠ []) : Spot G ss := by
  induction p with
  | nil => exact (hw rfl).elim
  | @letter a rs v h _ =>
    exact ⟨[],.inl a,rs,rfl,⟨[],.nil⟩,⟨v,h⟩,trivial⟩
  | @step X rhs rs u v hr p q ihp ihq =>
    by_cases hu : u = []
    · have hv : v ≠ [] := by intro he; exact hw (by simp [hu, he])
      obtain ⟨l,x,r,rfl,⟨v₁,p₁⟩,h₂,hit⟩ := ihq hv
      exact ⟨.inr X :: l,x,r,rfl,⟨u++v₁,.step hr p p₁⟩,h₂,hit⟩
    · obtain ⟨l,x,r,rfl,⟨v₁,p₁⟩,⟨v₂,p₂⟩,hit⟩ := ihp hu
      refine ⟨[],.inr X,rs,rfl,⟨[],.nil⟩,⟨v,q⟩,?_⟩
      cases x with
      | inl a => exact ⟨.literal hr p₁ p₂⟩
      | inr Y =>
        obtain ⟨s⟩ := hit
        exact ⟨.descend hr p₁ p₂ s⟩

namespace PositivePath

private def steps : {X : N} → PositivePath G X → List G.RuleName
  | X, .literal (l := l) (r := r) (a := a) h _ _ => [⟨(X,l ++ .inl a :: r),h⟩]
  | X, .descend (l := l) (r := r) (Y := Y) h _ _ q => ⟨(X,l ++ .inr Y :: r),h⟩ :: q.steps

private def heads {X : N} (p : PositivePath G X) : List N :=
  p.steps.map (fun r => r.val.1)

private theorem depth_pos {X : N} (p : PositivePath G X) : 0 < p.steps.length := by
  cases p <;> simp [steps]

private theorem truncate {X Y : N} (p : PositivePath G X) (hy : Y ∈ p.heads) :
    ∃ q : PositivePath G Y, q.steps.length ≤ p.steps.length := by
  induction p with
  | @literal Z a l r u v hr p q =>
    have h : Y = Z := by simpa [heads, steps] using hy
    subst Y
    exact ⟨.literal hr p q,le_rfl⟩
  | descend hr l r p ih =>
    simp only [heads, steps, List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨.descend hr l r p,le_rfl⟩
    · obtain ⟨q,hq⟩ := ih hy
      exact ⟨q,hq.trans (Nat.le_succ _)⟩

private theorem heads_nodup {X : N} (p : PositivePath G X)
    (hmin : ∀ q : PositivePath G X, p.steps.length ≤ q.steps.length) :
    p.heads.Nodup := by
  induction p with
  | literal => simp [heads, steps]
  | descend hr l r p ih =>
    rw [heads,steps,List.map_cons,List.nodup_cons]
    refine ⟨?_, ih (fun q => Nat.le_of_succ_le_succ (hmin (.descend hr l r q)))⟩
    intro h
    obtain ⟨q,hq⟩ := p.truncate h
    have hmax := (hmin q).trans hq
    simp [steps] at hmax

private theorem steps_size {X : N} (p : PositivePath G X) (hp : p.heads.Nodup) :
    (p.steps.map (fun r => r.val.2.length+1)).sum ≤ G.presentationSize := by
  classical
  have hn : p.steps.Nodup := List.Nodup.of_map (fun r : G.RuleName => r.val.1) hp
  have hsub : p.steps.toFinset ⊆ G.rules.attach := by
    intro a _
    exact Finset.mem_attach _ _
  rw [← List.sum_toFinset _ hn]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_eq
    (Finset.sum_attach G.rules (fun r => r.2.length+1))

/-- All ordinary shortest yields are allowed as siblings. In
particular, a nullable sibling can still be empty. -/
private theorem fill_short {X : N} (p : PositivePath G X) {T : ℕ} (hT : G.HasShort T) :
    ∃ v, G.Parse [.inr X] v ∧ v ≠ [] ∧
      v.length ≤ (p.steps.map (fun r => r.val.2.length+1)).sum * max 1 T := by
  induction p with
  | @literal X a l r u v hr p q =>
    obtain ⟨u',hu',hu⟩ := G.shorten_list hT p
    obtain ⟨v',hv',hv⟩ := G.shorten_list hT q
    refine ⟨u' ++ a :: v', ?_, ?_, ?_⟩
    · simpa only [List.append_nil] using GeneralCFG.Parse.step hr (hu'.append (.letter hv')) .nil
    · simp
    · simp only [steps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, Nat.add_zero,
        List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have h1 := le_max_left 1 T
      omega
  | @descend X Y l r u v hr p q s ih =>
    obtain ⟨u',hu',hu⟩ := G.shorten_list hT p
    obtain ⟨v',hv',hv⟩ := G.shorten_list hT q
    obtain ⟨z,hz,hne,hlen⟩ := ih
    refine ⟨u' ++ z ++ v', ?_, ?_, ?_⟩
    · simpa only [List.append_nil,List.append_assoc] using
        GeneralCFG.Parse.step hr (hu'.append (hz.append hv')) .nil
    · simp [hne]
    · simp only [steps,List.map_cons,List.sum_cons,List.length_append,List.length_cons,
        Nat.add_mul,Nat.one_mul]
      omega

theorem short {X : N} (p : PositivePath G X) {T : ℕ} (hT : G.HasShort T) :
    ∃ v, G.Parse [.inr X] v ∧ v ≠ [] ∧ v.length ≤ G.presentationSize * max 1 T := by
  classical
  let D (n : ℕ) := ∃ q : PositivePath G X, q.steps.length = n
  have hD : ∃ n, D n := ⟨p.steps.length,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hD
  have hmin (r : PositivePath G X) : q.steps.length ≤ r.steps.length :=
    hq.trans_le (Nat.find_min' hD ⟨r,rfl⟩)
  obtain ⟨w,hw,hn,hl⟩ := q.fill_short hT
  exact ⟨w,hw,hn,hl.trans (Nat.mul_le_mul_right _ (q.steps_size (q.heads_nodup hmin)))⟩

end PositivePath

/-- For an old nonterminal, one simple path in the original grammar
is enough, independently of the number of binary suffix labels. -/
theorem short_nonempty {T : ℕ} (hT : G.HasShort T) {X : N} {w : List A}
    (p : G.Parse [.inr X] w) (hw : w ≠ []) :
    ∃ v, G.Parse [.inr X] v ∧ v ≠ [] ∧ v.length ≤ G.presentationSize * max 1 T := by
  obtain ⟨l,x,r,he,_,_,hit⟩ := constructive_spot p hw
  have hl : l = [] := by
    have h := congrArg List.length he
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    exact List.length_eq_zero_iff.mp (by omega)
  subst l
  have hx := (List.cons.inj he).1
  subst x
  obtain ⟨p⟩ := hit
  exact p.short hT


/-- If a sentential list can yield a nonempty word, keep one position
whose yield is nonempty and shorten the surrounding positions. -/
theorem short_nonempty_list {T : ℕ} (hT : G.HasShort T) {ss : List (A ⊕ N)} {w : List A}
    (p : G.Parse ss w) (hw : w ≠ []) :
    ∃ v, G.Parse ss v ∧ v ≠ [] ∧
      v.length ≤ (G.presentationSize+ss.length)*max 1 T := by
  obtain ⟨l,x,r,rfl,⟨u,pu⟩,⟨v,pv⟩,hit⟩ := constructive_spot p hw
  obtain ⟨u',hu',hu⟩ := G.shorten_list hT pu
  obtain ⟨v',hv',hv⟩ := G.shorten_list hT pv
  have hmid : ∃ z, G.Parse [x] z ∧ z ≠ [] ∧
      z.length ≤ (G.presentationSize+1)*max 1 T := by
    cases x with
    | inl a =>
      refine ⟨[a],.letter .nil,by simp,?_⟩
      have h := Nat.mul_le_mul (Nat.succ_pos G.presentationSize) (le_max_left 1 T)
      simpa using h
    | inr Y =>
      obtain ⟨q⟩ := hit
      obtain ⟨z,hz,hn,hbound⟩ := q.short hT
      exact ⟨z,hz,hn,hbound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  obtain ⟨z,hz,hne,hlen⟩ := hmid
  refine ⟨u' ++ (z ++ v'), hu'.append (hz.append hv'), by simp [hne],?_⟩
  simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at hlen ⊢
  omega

section Binary
variable [DecidableEq N] [DecidableEq A]

open NullableBinaryCFG

/-- The thickness estimate after both binarization and empty-rule
elimination is quadratic in size plus ordinary thickness, not cubic. -/
theorem binary_positive_hasShort (G : GeneralCFG N A) {T : ℕ} (hL : G.lang.Nonempty)
    (hT : G.HasShort T) :
    G.binary.positive.HasShort (2*G.presentationSize*max 1 T) := by
  intro X p
  obtain ⟨q,hq⟩ := positive_parse_lift p
  have hn : q.yield ≠ [] := hq.symm ▸ p.yield_ne_nil
  have hgoal : ∃ v : G.binary.Parse X, v.yield ≠ [] ∧
      v.yield.length ≤ 2*G.presentationSize*max 1 T := by
    rcases X with X | a | ⟨r, rs, hs⟩
    · obtain ⟨z,hz,hne,hlen⟩ := short_nonempty hT (G.decode q) hn
      obtain ⟨v,hv⟩ := G.encode_old hz
      refine ⟨v, by rwa [hv], ?_⟩
      rw [hv]
      exact hlen.trans (Nat.mul_le_mul_right _ (by omega))
    · refine ⟨q, hn, ?_⟩
      rw [G.singleton_letter_yield (G.decode q)]
      have ha : 1 ≤ 2*G.presentationSize := by have := G.size_pos hL; omega
      simpa using Nat.mul_le_mul ha (le_max_left 1 T)
    · obtain ⟨z,hz,hne,hlen⟩ := short_nonempty_list hT (G.decode q) hn
      obtain ⟨v,hv⟩ := G.encode hz r hs
      refine ⟨v, by rwa [hv], ?_⟩
      rw [hv]
      have hr := hs.length_le.trans ((Nat.le_succ _).trans (G.rhs_length_bound r))
      have hzlen : z.length ≤ (G.presentationSize+rs.length)*max 1 T := hlen
      exact hzlen.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨v,hv,hlen⟩ := hgoal
  obtain ⟨v',hv'⟩ := v.toPositive hv
  exact ⟨v', by rwa [hv']⟩

/-- Removing unproductive/unreachable labels does not invalidate
either the positive thickness budget or the original input alphabet. -/
theorem retained_positive_hasShort (G : GeneralCFG N A) {T : ℕ} (hL : G.lang.Nonempty)
    (hT : G.HasShort T) :
    G.binary.retained.positive.HasShort (2*G.presentationSize*max 1 T) := by
  intro X p
  obtain ⟨q,hq⟩ := positive_parse_lift p
  let q' := q.forgetRetained
  have hn : q'.yield ≠ [] := by simpa [q', hq] using p.yield_ne_nil
  obtain ⟨w,_⟩ := q'.toPositive hn
  obtain ⟨w',hlen⟩ := G.binary_positive_hasShort hL hT w
  obtain ⟨v,hv⟩ := positive_parse_lift w'
  let v' := v.retain X.property.2
  have hn' : v'.yield ≠ [] := by simpa [v',hv] using w'.yield_ne_nil
  obtain ⟨r,hr⟩ := v'.toPositive hn'
  exact ⟨r, by simpa [hr,v',hv] using hlen⟩

theorem retained_positive_lang (G : GeneralCFG N A) :
    G.binary.retained.positive.lang = G.lang \ {1} := by
  ext w
  rw [positive_lang_iff,G.binary.retained_lang,G.binary_lang]
  rfl

theorem normalized_size_and_thickness [Fintype N] [Fintype A]
    (G : GeneralCFG N A) {T : ℕ} (hL : G.lang.Nonempty) (hT : G.HasShort T) :
    letI : Fintype G.binary.Retained := Fintype.ofFinite _
    (G.binaryTable.positiveSize ≤ 24*G.presentationSize) ∧
    Fintype.card G.binary.Retained ≤ 8*G.presentationSize ∧
    G.binary.retained.positive.HasShort (2*G.presentationSize*max 1 T) := by
  classical
  letI : Fintype G.binary.Retained := Fintype.ofFinite _
  have hb := G.binary_size_bound
  have hp := G.binaryTable.positiveSize_bound
  have hpc : 3*G.binaryTable.pair.card ≤ G.binaryTable.presentationSize := by
    unfold RuleTable.presentationSize
    omega
  exact ⟨by omega, (retained_table_counts G.binaryTable).1.trans hb,
    G.retained_positive_hasShort hL hT⟩

end Binary

end P11.FixedTyping.GeneralCFG
