import P13.NativeLearnerExecution

/-! Every derivation in a compiled native tuple grammar stays inside
the typed distribution of its label. The fresh start converts the
invariant into membership in the comparison language. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.TupleContext P13.Lower FreeMonoid
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))
variable {L : Set (Word A)} {h : ℕ}

def Invariant : (X : Label B f)→Tuple A (fan B X)→Prop
  | .inl _, t => (t (show Fin (fan B (.inl ())) from (0 : Fin 1))).val∈L
  | .inr q, t => typedEquiv s L q.2.val t

set_option maxHeartbeats 2000000 in
private theorem use_test (hL : SubUpTo s L h) (hf : f≤h)
    (hK : (K : Set (Word A))⊆L) (hC : ∀ w,c w∈L ↔ w∈L)
    (a : Case A f) (hA : a.2.2.2.2∈namesTable B s c K a.2.2.2.1) :
    let p := testedRule B s c K a hA
    ∀ xs : (i : Fin p.2.rank)→Tuple A (fan B (p.2.child i)),
      (∀ i, Invariant (L:=L) B s (p.2.child i) (xs i)) →
      Invariant (L:=L) B s p.1 (p.2.template.eval xs) := by
  rcases a with ⟨r,src,dst,p,u,ys⟩
  dsimp only
  intro xs hx
  change typedEquiv s L u (p.val.eval xs)
  have he := tested_names_equiv B s c K p u ys hf hL hK hC hA
  have hZ := same_language_under_used_names s p hx
  exact ⟨he.1.trans hZ.1,he.2.trans hZ.2⟩

omit [DecidableEq S] in
private theorem use_literal (x : PosWord A) (hx : x.val∈L) :
    let p := dataLiteral B (f:=f) x
    ∀ xs : (i : Fin p.2.rank)→Tuple A (fan B (p.2.child i)),
      Invariant (L:=L) B s p.1 (p.2.template.eval xs) := by
  dsimp only
  intro xs
  change spell xs (x.val.toList.map Sum.inl)∈L
  have he (zs : List A) : spell xs (zs.map Sum.inl)=ofList zs := by
    induction zs with
    | nil => rfl
    | cons a zs ih =>
      change of a*spell xs (zs.map Sum.inl)=of a*ofList zs
      rw [ih]
  rw [he,ofList_toList]
  exact hx

omit [DecidableEq S] in
private theorem use_start (hf : 0<f) (x : Tuple A 1) (hX : ∀ j,(x j).val∈B)
    (hx : (x 0).val∈L) :
    let p := startLink B hf x hX
    ∀ xs : (i : Fin p.2.rank)→Tuple A (fan B (p.2.child i)),
      (∀ i, Invariant (L:=L) B s (p.2.child i) (xs i)) →
      Invariant (L:=L) B s p.1 (p.2.template.eval xs) := by
  dsimp only
  intro xs hI
  let i : Fin 1 := 0
  have hD : typedEquiv s L x (xs i) := hI i
  let E : TupleContext A 1 := ⟨1,Fin.elim0,1⟩
  have hx' : E.accepts L x := by
    change E.fill x∈L
    rw [fill_one,show E.left=1 from rfl,show E.right=1 from rfl,one_mul,mul_one]
    exact hx
  have hr := (accept_of_equiv hD E).mp hx'
  change E.fill (xs i)∈L at hr
  rw [fill_one,show E.left=1 from rfl,show E.right=1 from rfl,one_mul,mul_one] at hr
  change ((xs i) (0 : Fin 1)).val*1∈L
  rw [mul_one]
  exact hr

set_option maxHeartbeats 2000000 in
theorem rule_invariant (hf : 0<f) (M : RowSource A f) (R : ℕ)
    (hL : SubUpTo s L h) (hAr : f≤h) (hK : (K : Set (Word A))⊆L) (hC : ∀ w,c w∈L ↔ w∈L)
    {p : TaggedRule B f} (hP : p∈compiledTable B s c K hf M R) :
    ∀ xs : (i : Fin p.2.rank)→Tuple A (fan B (p.2.child i)),
      (∀ i, Invariant (L:=L) B s (p.2.child i) (xs i)) →
      Invariant (L:=L) B s p.1 (p.2.template.eval xs) := by
  rw [compiledTable,Finset.mem_union,Finset.mem_union] at hP
  rcases hP with (hP|hP)|hP
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hP
    exact use_test B s c K hL hAr hK hC a.val (catalogue_sound B s c K M R a.val a.property).2.2
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hP
    have ha : a.val∈(K : Set (Word A)) := (Finset.mem_filter.mp a.property).1
    let x : PosWord A := ⟨a.val,(Finset.mem_filter.mp a.property).2⟩
    exact fun xs _ => use_literal B s x (hK ha) xs
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hP
    exact use_start B s hf a.val ((tuple_exact B _).mp (Finset.mem_filter.mp a.property).1)
      ((hC _).mp (hK (Finset.mem_filter.mp a.property).2))

theorem trees_invariant (hf : 0<f) (M : RowSource A f) (R : ℕ)
    (hL : SubUpTo s L h) (hAr : f≤h) (hK : (K : Set (Word A))⊆L) (hC : ∀ w,c w∈L ↔ w∈L)
    {X : Label B f} (t : Tree (compiled B s c K hf M R).grammar X) :
    Invariant (L:=L) B s X t.eval := by
  induction t with
  | @node X r legal kids ih =>
    exact rule_invariant B s c K hf M R hL hAr hK hC (p:=⟨X,r⟩) legal
      (fun i => (kids i).eval) ih

theorem native_sound (hf : 0<f) (M : RowSource A f) (R : ℕ)
    (hL : SubUpTo s L h) (hAr : f≤h) (hK : (K : Set (Word A))⊆L) (hC : ∀ w,c w∈L ↔ w∈L) :
    (compiled B s c K hf M R).lang⊆L := by
  rintro w ⟨t,rfl⟩
  exact trees_invariant B s c K hf M R hL hAr hK hC t

end P13.MCFG.TupleLearning.NativeLearner
