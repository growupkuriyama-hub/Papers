import P11.BinaryCFG
import P13.Arity
import P13.CompletionWeight

/-! The printed long-typed-yield example, using the literal
positive binary CFG. False is the unmarked letter a; true is b. -/
namespace P13.Examples.ShortRepresentative
open P11.FixedTyping
open BinaryCFG

inductive Label (n : ℕ) where
  | start
  | all
  | line (i : Fin (n+1))
  deriving DecidableEq

def grammar (n : ℕ) : BinaryCFG (Label n) Bool where
  initial := {.start}
  terminal X a :=
    X=.all ∨ (∃ i : Fin (n+1), X=.line i ∧ (a=true ∨ i.val=0))
  single X Y := X=.start ∧ (Y=.all ∨ Y=.line (Fin.last n))
  pair X Y Z :=
    (X=.all ∧ Y=.all ∧ Z=.all) ∨
      ∃ i : Fin n, X=.line i.succ ∧ Y=.line i.castSucc ∧ Z=.line i.castSucc

variable {n : ℕ}

private def aLeaf : (grammar n).Parse (.line 0) :=
  .leaf (a:=false) (.inr ⟨0,rfl,.inr rfl⟩)

def bLeaf (i : Fin (n+1)) : (grammar n).Parse (.line i) :=
  .leaf (a:=true) (.inr ⟨i,rfl,.inl rfl⟩)

def doubled (i : Fin (n+1)) : (grammar n).Parse (.line i) :=
  Fin.induction (motive := fun j => (grammar n).Parse (.line j)) aLeaf
    (fun j p => .fork (.inr ⟨j,rfl,rfl,rfl⟩) p p) i

theorem unmarked_line_exact {X : Label n} (p : (grammar n).Parse X)
    {i : Fin (n+1)} (hX : X=.line i) (hUnmarked : true∉p.yield) :
    p.yield=List.replicate (2^i.val) false := by
  induction p generalizing i with
  | leaf ht =>
    rcases ht with hAll|⟨j,hJ,haj⟩
    · rw [hX] at hAll
      cases hAll
    · have hji : j=i := by rw [hX] at hJ; exact (Label.line.inj hJ).symm
      subst j
      cases haj with
      | inl hm => simp [Parse.yield,hm] at hUnmarked
      | inr hi =>
        have hU : _ = false := Bool.eq_false_of_not_eq_true (by simpa [Parse.yield] using hUnmarked)
        simp [Parse.yield,hU,hi]
  | unit hu _ _ =>
    have h := hu.1
    rw [hX] at h
    cases h
  | fork hf p q ihp ihq =>
    rcases hf with ⟨hAll,_,_⟩|⟨j,hJ,hY,hZ⟩
    · rw [hX] at hAll
      cases hAll
    · have hi : i=j.succ := by rw [hX] at hJ; exact Label.line.inj hJ
      subst i
      simp only [Parse.yield,List.mem_append,not_or] at hUnmarked
      rw [Parse.yield,ihp hY hUnmarked.1,ihq hZ hUnmarked.2,←List.replicate_add]
      congr 1
      simp [Nat.pow_succ,Nat.mul_two]

theorem doubled_yield (i : Fin (n+1)) :
    (doubled i).yield=List.replicate (2^i.val) false := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [doubled,Fin.induction_succ,Parse.yield] at *
    rw [ih,←List.replicate_add]
    change List.replicate (2^j.val+2^j.val) false=List.replicate (2^(j.val+1)) false
    rw [Nat.pow_succ,Nat.mul_two]

private def allParse (a : Bool) (xs : List Bool) : (grammar n).Parse .all :=
  match xs with
  | [] => .leaf (a:=a) (.inl rfl)
  | b::bs => .fork (.inl ⟨rfl,rfl,rfl⟩) (.leaf (a:=a) (.inl rfl)) (allParse b bs)

private theorem all_parse_yield (a : Bool) (xs : List Bool) :
    (allParse (n:=n) a xs).yield=a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [allParse,Parse.yield,ih]

theorem exact_positive_target (n : ℕ) :
    (grammar n).lang = {w : Word Bool | w≠1} := by
  ext w
  constructor
  · rintro ⟨_,_,p,rfl⟩
    exact fun h => p.yield_ne_nil (congrArg FreeMonoid.toList h)
  · intro hw
    have hn : w.toList≠[] := by
      intro h
      exact hw (FreeMonoid.toList.injective h)
    obtain ⟨a,xs,hx⟩ := List.exists_cons_of_ne_nil hn
    let p : (grammar n).Parse .start := .unit ⟨rfl,.inl rfl⟩ (allParse a xs)
    refine ⟨.start,Set.mem_singleton _,p,FreeMonoid.toList.injective ?_⟩
    exact (all_parse_yield a xs).trans hx.symm

/-- Outside of the marked rule, each preceding line contributes only
one short right sibling, even if that line has exponentially long
unmarked derivations. -/
def lineWalk (i : Fin (n+1)) :
    (k : ℕ) → (hk : i.val+k≤n) →
      {c : (grammar n).ParseContext (.line i) (.line ⟨i.val+k,by omega⟩) //
        c.prefixWord.length+c.suffixWord.length=k}
  | 0, _ => ⟨.hole,rfl⟩
  | k+1, hk => by
    let j : Fin n := ⟨i.val+k,by omega⟩
    let u := lineWalk i k (by omega)
    let c : (grammar n).ParseContext (.line i) (.line j.succ) :=
      .left (.inr ⟨j,rfl,rfl,rfl⟩) u.val (bLeaf j.castSucc)
    refine ⟨c,?_⟩
    change u.val.prefixWord.length+(u.val.suffixWord++[true]).length=k+1
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc]
      using congrArg (fun t => t+1) u.property

private def castLineContext {i a b : Fin (n+1)} (h : a=b)
    (c : (grammar n).ParseContext (.line i) (.line a)) :
    (grammar n).ParseContext (.line i) (.line b) := h ▸ c

private theorem cast_line_context_cost {i a b : Fin (n+1)} (h : a=b)
    (c : (grammar n).ParseContext (.line i) (.line a)) :
    (castLineContext h c).prefixWord.length+(castLineContext h c).suffixWord.length =
      c.prefixWord.length+c.suffixWord.length := by
  subst b
  rfl

theorem every_label_has_short_context (X : Label n) :
    ∃ c : (grammar n).ParseContext X .start,
      c.prefixWord.length+c.suffixWord.length≤n := by
  cases X with
  | start => exact ⟨.hole,Nat.zero_le _⟩
  | all => exact ⟨.unit ⟨rfl,.inl rfl⟩ .hole,Nat.zero_le _⟩
  | line i =>
    have hi := i.isLt
    obtain ⟨c,hc⟩ := lineWalk i (n-i.val) (by omega)
    have he : (⟨i.val+(n-i.val),by omega⟩ : Fin (n+1))=Fin.last n :=
      Fin.ext (by simp; omega)
    refine ⟨.unit ⟨rfl,.inr rfl⟩ (castLineContext he c),?_⟩
    rw [ParseContext.prefixWord,ParseContext.suffixWord,cast_line_context_cost,hc]
    exact Nat.sub_le ..

theorem every_rule_short_witness :
    (∀ X a (hr : (grammar n).terminal X a),
      ∃ c : (grammar n).ParseContext X .start, (c.plug (.leaf hr)).yield.length≤n+2) ∧
    (∀ X Y (hr : (grammar n).single X Y),
      ∃ (c : (grammar n).ParseContext X .start) (p : (grammar n).Parse Y),
        (c.plug (.unit hr p)).yield.length≤n+2) ∧
    (∀ X Y Z (hr : (grammar n).pair X Y Z),
      ∃ (c : (grammar n).ParseContext X .start) (p : (grammar n).Parse Y)
        (q : (grammar n).Parse Z), (c.plug (.fork hr p q)).yield.length≤n+2) := by
  have one (X : Label n) : ∃ p : (grammar n).Parse X,p.yield.length=1 := by
    cases X with
    | all => exact ⟨allParse false [],rfl⟩
    | line i => exact ⟨bLeaf i,rfl⟩
    | start => exact ⟨.unit ⟨rfl,.inl rfl⟩ (allParse false []),rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro X a hr
    obtain ⟨c,hc⟩ := every_label_has_short_context X
    refine ⟨c,?_⟩
    simp only [ParseContext.plug_yield,List.length_append,Parse.yield,List.length_singleton]
    omega
  · intro X Y hr
    obtain ⟨c,hc⟩ := every_label_has_short_context X
    obtain ⟨p,hp⟩ := one Y
    refine ⟨c,p,?_⟩
    simp only [ParseContext.plug_yield,List.length_append,Parse.yield,hp]
    omega
  · intro X Y Z hr
    obtain ⟨c,hc⟩ := every_label_has_short_context X
    obtain ⟨p,hp⟩ := one Y
    obtain ⟨q,hq⟩ := one Z
    refine ⟨c,p,q,?_⟩
    simp only [ParseContext.plug_yield,List.length_append,Parse.yield,hp,hq]
    omega

theorem positive_target_all_rectangles {S : Type*} [Semigroup S] (s : PosWord Bool →ₙ* S)
    (n d : ℕ) (hd : 0<d) : TupleContext.SubAt s (grammar n).lang d := by
  intro x y hTy _
  refine ⟨hTy,?_⟩
  have accepted (E : TupleContext Bool d) (z : Tuple Bool d) : E.accepts (grammar n).lang z := by
    rw [TupleContext.accepts,exact_positive_target]
    intro he
    have hz := congrArg FreeMonoid.length he
    rw [TupleContext.length_fill,FreeMonoid.length_one] at hz
    have hLen : 0<(z ⟨0,hd⟩).val.length := Nat.pos_of_ne_zero
      (fun h => (z ⟨0,hd⟩).property (FreeMonoid.length_eq_zero.mp h))
    have hm : (z ⟨0,hd⟩).val.length≤TupleContext.totalLength z := by
      unfold TupleContext.totalLength
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_ofFn.mpr ⟨⟨0,hd⟩,rfl⟩)
    omega
  ext E
  exact iff_of_true (accepted E x) (accepted E y)

theorem shortest_unmarked_yield_and_rep (n : ℕ) :
    (∃ p : (grammar n).Parse (.line (Fin.last n)),
      p.yield=List.replicate (2^n) false) ∧
    (∀ p : (grammar n).Parse (.line (Fin.last n)), true∉p.yield → p.yield.length=2^n) ∧
    WordDist (grammar n).lang (FreeMonoid.ofList (List.replicate (2^n) false)) (FreeMonoid.of false) := by
  refine ⟨⟨doubled (Fin.last n),doubled_yield _⟩,?_,?_⟩
  · intro p hp
    rw [unmarked_line_exact p rfl hp,List.length_replicate,Fin.val_last]
  · intro l r
    rw [exact_positive_target]
    have hl : 0<2^n := Nat.two_pow_pos _
    simp only [Set.mem_setOf_eq]
    have hpos₁ : 0<(l*FreeMonoid.ofList (List.replicate (2^n) false)*r).length := by
      simp only [FreeMonoid.length_mul]
      change 0<l.length+(List.replicate (2^n) false).length+r.length
      rw [List.length_replicate]
      omega
    have hpos₂ : 0<(l*FreeMonoid.of false*r).length := by
      simp only [FreeMonoid.length_mul,FreeMonoid.length_of]; omega
    exact iff_of_true (fun h => Nat.ne_of_gt hpos₁ (congrArg FreeMonoid.length h))
      (fun h => Nat.ne_of_gt hpos₂ (congrArg FreeMonoid.length h))

def markerValue (w : Word Bool) : Bool := w.toList.any id

theorem representative_has_same_type (n : ℕ) :
    markerValue (FreeMonoid.ofList (List.replicate (2^n) false))=
      markerValue (FreeMonoid.of false) := by
  have rep (k : ℕ) : (List.replicate k false).any id=false := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]
  exact rep _

end P13.Examples.ShortRepresentative
