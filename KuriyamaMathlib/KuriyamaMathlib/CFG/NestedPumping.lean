import KuriyamaMathlib.CFG.PositionOgden

/-! Reusable nested pumping: each successive application of Ogden
may choose a fresh derivation of the inner yield. Previously extracted
contexts remain valid because substitution depends only on the label.
The resulting contexts can be iterated independently. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem localContext_iterate (R : MixedRules N α) {A B : N}
    {l r p q : Word α}
    (loop : LocalContext R A A l r) (inner : LocalContext R A B p q)
    (n : Nat) :
    LocalContext R A B (pumpWord l [] p n) (pumpWord [] r q n) := by
  induction n with
  | zero => exact inner
  | succ n ih =>
    have h := reachingContext_compose R {A} loop ih
    simpa only [LocalContext,pumpWord,List.append_nil,List.nil_append] using h

theorem nested_loops_reach (R : MixedRules N α) (I : Set N)
    {A B D : N} {p q l r s t u v a b : Word α}
    (outer : ReachingContext R I A p q)
    (loopA : LocalContext R A A l r)
    (middle : LocalContext R A B s t)
    (loopB : LocalContext R B B u v)
    (inner : LocalContext R B D a b)
    (i j : Nat) :
    ReachingContext R I D
      (p++pumpWord l [] s i++pumpWord u [] a j)
      (pumpWord [] v b j++pumpWord [] r t i++q) := by
  have ha := reachingContext_compose R I outer (localContext_iterate R loopA middle i)
  have hb := reachingContext_compose R I ha (localContext_iterate R loopB inner j)
  simpa only [List.append_assoc] using hb

theorem nested_loops_yield (R : MixedRules N α) (I : Set N)
    {A B D : N} {p q l r s t u v a b y : Word α}
    (outer : ReachingContext R I A p q)
    (loopA : LocalContext R A A l r)
    (middle : LocalContext R A B s t)
    (loopB : LocalContext R B B u v)
    (inner : LocalContext R B D a b)
    (hy : y ∈ LeastClosedLanguage R D)
    (i j : Nat) :
    p++pumpWord l r (s++pumpWord u v (a++y++b) j++t) i++q
      ∈ grammarLanguage R I := by
  exact reaching_context_sound R I _ (leastClosed_spp R I) outer _
    (localContext_pump R loopA
      (localContext_plug R middle (localContext_pump R loopB
        (localContext_plug R inner hy) j)) i)

theorem position_ogden_local [Fintype N] (R : MixedRules N α)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (A : N) (z : Word (α × Bool))
    (hz : z.map Prod.fst ∈ LeastClosedLanguage R A)
    (hlen : (max ρ 1)^(Fintype.card N) < wordWeight tagWeight z) :
    ∃ (B : N) (p q l r y : Word (α × Bool)),
      z=p++(l++y++r)++q ∧
      0 < wordWeight tagWeight l + wordWeight tagWeight r ∧
      wordWeight tagWeight (l++y++r) ≤ (max ρ 1)^(Fintype.card N+1) ∧
      LocalContext R A B (p.map Prod.fst) (q.map Prod.fst) ∧
      LocalContext R B B (l.map Prod.fst) (r.map Prod.fst) ∧
      y.map Prod.fst ∈ LeastClosedLanguage R B := by
  have h : z.map Prod.fst ∈ grammarLanguage R {A} := ⟨A,by simp,hz⟩
  obtain ⟨B,p,q,l,r,y,he,hpos,hbound,ho,hi,hy,_⟩ :=
    position_ogden R {A} ρ hρ z h hlen
  exact ⟨B,p,q,l,r,y,he,hpos,hbound,ho,hi,hy⟩

def markBlock (p x q : Word α) : Word (α × Bool) :=
  p.map (fun a => (a,false)) ++ x.map (fun a => (a,true)) ++ q.map (fun a => (a,false))

theorem markBlock_erase (p x q : Word α) :
    (markBlock p x q).map Prod.fst=p++x++q := by
  simp [markBlock,List.map_append,List.map_map,Function.comp_def]

theorem tagWeight_map_false (w : Word α) :
    wordWeight tagWeight (w.map (fun a => (a,false)))=0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [tagWeight,ih]

theorem tagWeight_map_true (w : Word α) :
    wordWeight tagWeight (w.map (fun a => (a,true)))=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [tagWeight,ih,Nat.add_comm]

theorem markBlock_weight (p x q : Word α) :
    wordWeight tagWeight (markBlock p x q)=x.length := by
  simp only [markBlock,wordWeight_append,tagWeight_map_false,tagWeight_map_true,
    Nat.zero_add,Nat.add_zero]

/-- A whole chosen block can be marked without marking any occurrences
of the same letters outside that block. -/
theorem block_ogden_local [Fintype N] (R : MixedRules N α)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (A : N) (p x q : Word α)
    (hw : p++x++q ∈ LeastClosedLanguage R A)
    (hlen : (max ρ 1)^(Fintype.card N) < x.length) :
    ∃ (B : N) (s t l r y : Word (α × Bool)),
      markBlock p x q=s++(l++y++r)++t ∧
      0 < wordWeight tagWeight l + wordWeight tagWeight r ∧
      wordWeight tagWeight (l++y++r) ≤ (max ρ 1)^(Fintype.card N+1) ∧
      LocalContext R A B (s.map Prod.fst) (t.map Prod.fst) ∧
      LocalContext R B B (l.map Prod.fst) (r.map Prod.fst) ∧
      y.map Prod.fst ∈ LeastClosedLanguage R B := by
  apply position_ogden_local R ρ hρ A (markBlock p x q)
  · rw [markBlock_erase]
    exact hw
  · rw [markBlock_weight]
    exact hlen

end KuriyamaMathlib
