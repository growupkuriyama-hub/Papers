import P13.MCFGPostorder

/-! A shared sequence of literal and replacement spans, computed
from the actual aligned MCFG trees. Expansion in the old and new
directions recovers the two yields with exactly the same ordering
of span positions, even when different children interleave. -/
namespace P13.MCFG

open P11.FixedTyping

universe u v
variable {A : Type u} {N : Type v}

structure ComponentKey where
  path : List ℕ
  component : ℕ
  deriving DecidableEq, Repr

inductive Span (A : Type u) where
  | literal (a : A)
  | replaced (key : ComponentKey) (old new : PosWord A)

namespace Span

def word (revised : Bool) : Span A → Word A
  | .literal a => FreeMonoid.of a
  | .replaced _ x y => (if revised then y else x).val

def inserted : Span A → ℕ
  | .literal _ => 0
  | .replaced _ _ y => y.val.length

def isReplacement : Span A → Bool
  | .literal _ => false
  | .replaced _ _ _ => true

def key? : Span A → Option ComponentKey
  | .literal _ => none
  | .replaced k _ _ => some k

theorem word_positive (revised : Bool) (x : Span A) : 0<(x.word revised).length := by
  cases x with
  | literal a => simp [word]
  | replaced k old new =>
    exact Nat.pos_of_ne_zero
      (fun h => (if revised then new else old).property (FreeMonoid.length_eq_zero.mp h))

theorem replacement_le_inserted (x : Span A) : (if x.isReplacement then 1 else 0) ≤ x.inserted := by
  cases x with
  | literal => simp [isReplacement,inserted]
  | replaced _ _ y =>
    exact Nat.pos_of_ne_zero (fun h => y.property (FreeMonoid.length_eq_zero.mp h))

def render (revised : Bool) (xs : List (Span A)) : Word A :=
  (xs.map (word revised)).prod

theorem render_append (revised : Bool) (xs ys : List (Span A)) :
    render revised (xs++ys) = render revised xs * render revised ys := by
  simp only [render,List.map_append,List.prod_append]

theorem render_literal (revised : Bool) (w : List A) :
    render revised (w.map literal)=FreeMonoid.ofList w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change FreeMonoid.of a * render revised (w.map literal)=FreeMonoid.ofList (a::w)
    rw [ih]
    rfl

end Span

section Templates
variable {rank : ℕ} {arity : Fin rank → ℕ}

def spanFor (vs : (i : Fin rank) → Fin (arity i) → List (Span A)) :
    Symbol A arity → List (Span A)
  | .inl a => [.literal a]
  | .inr v => vs v.1 v.2

def spans (vs : (i : Fin rank) → Fin (arity i) → List (Span A))
    (row : List (Symbol A arity)) : List (Span A) :=
  row.flatMap (spanFor vs)

theorem spans_render (revised : Bool)
    (vs : (i : Fin rank) → Fin (arity i) → List (Span A))
    (xs : (i : Fin rank) → Tuple A (arity i))
    (hr : ∀ i j, Span.render revised (vs i j)=(xs i j).val)
    (row : List (Symbol A arity)) :
    Span.render revised (spans vs row)=spell xs row := by
  induction row with
  | nil => rfl
  | cons a row ih =>
    simp only [spans,List.flatMap_cons,Span.render_append,spell_cons]
    change Span.render revised (spanFor vs a) * Span.render revised (spans vs row) =
      Symbol.render xs a * spell xs row
    rw [ih]
    cases a with
    | inl a => simp [spanFor,Span.render,Span.word,Symbol.render]
    | inr v => exact congrArg (·*spell xs row) (hr v.1 v.2)

theorem spans_append
    (vs : (i : Fin rank) → Fin (arity i) → List (Span A)) (r s : List (Symbol A arity)) :
    spans vs (r++s)=spans vs r++spans vs s := List.flatMap_append

theorem spans_flatten (vs : (i : Fin rank) → Fin (arity i) → List (Span A))
    (rows : List (List (Symbol A arity))) :
    spans vs rows.flatten=(rows.map (spans vs)).flatten := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons,spans_append,List.map_cons,ih]

def spanMass (xs : List (Span A)) : ℕ := (xs.map Span.inserted).sum

theorem spanMass_append (xs ys : List (Span A)) :
    spanMass (xs++ys)=spanMass xs+spanMass ys := by
  simp only [spanMass,List.map_append,List.sum_append]

theorem spanMass_flatten (rs : List (List (Span A))) :
    spanMass rs.flatten=(rs.map spanMass).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons,spanMass_append,List.map_cons,List.sum_cons,ih]

theorem spans_mass (vs : (i : Fin rank) → Fin (arity i) → List (Span A))
    (row : List (Symbol A arity)) :
    spanMass (spans vs row) = ((readVars row).map fun v => spanMass (vs v.1 v.2)).sum := by
  induction row with
  | nil => rfl
  | cons a row ih =>
    simp only [spans,List.flatMap_cons,spanMass_append]
    change spanMass (spanFor vs a) + spanMass (spans vs row) = _
    rw [ih]
    cases a with
    | inl b => simp [spanFor,spanMass,Span.inserted,readVars]
    | inr v => simp only [spanFor,readVars,List.map_cons,List.sum_cons]

private theorem flattened_enumerated_sum (f : Var arity → ℕ) :
    ((enumerate arity).map f).sum =
      (List.ofFn fun i => (List.ofFn fun j : Fin (arity i) => f ⟨i,j⟩).sum).sum := by
  simp only [enumerate,List.sum_ofFn]
  have h : ∀ rs : List (List (Var arity)),
      (rs.flatten.map f).sum=(rs.map ((List.sum : List ℕ → ℕ) ∘ List.map f)).sum := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,
        List.sum_cons,ih,Function.comp_def]
  rw [h,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,List.map_ofFn,List.sum_ofFn]

theorem rule_spans_mass {d : ℕ} (r : Rule A d arity)
    (vs : (i : Fin rank) → Fin (arity i) → List (Span A)) :
    (List.ofFn fun i => spanMass (spans vs (r.body i))).sum =
      (List.ofFn fun i => (List.ofFn fun j => spanMass (vs i j)).sum).sum := by
  have hm : (List.ofFn fun i => spanMass (spans vs (r.body i))).sum =
      spanMass (spans vs (List.ofFn r.body).flatten) := by
    rw [spans_flatten,spanMass_flatten,List.map_ofFn,List.map_ofFn]
    rfl
  rw [hm,spans_mass]
  have hp := (r.linear.map fun v => spanMass (vs v.1 v.2)).sum_eq
  rw [hp,flattened_enumerated_sum]

end Templates

namespace Overlay.Aligned

variable {G : Grammar A N}

def compile (P : ShortPlan G) :
    {X : N} → {t : Tree G X} → {o : Overlay G X} → Aligned G t o →
      List ℕ → Fin (G.fan X) → List (Span A)
  | _, _, _, .untouched t, _, i => (t.eval i).val.toList.map Span.literal
  | X, t, _, .replaced _, path, i =>
    [.replaced ⟨path,i.val⟩ (t.eval i) ((P.tree X).eval i)]
  | _, _, _, @branch _ _ _ _ r _ _ _ aligned, path, i =>
    spans (fun j => (aligned j).compile P (path++[j.val])) (r.template.body i)

theorem render_original (P : ShortPlan G) {X : N} {t : Tree G X} {o : Overlay G X}
    (h : Aligned G t o) (path : List ℕ) (i : Fin (G.fan X)) :
    Span.render false (h.compile P path i)=(t.eval i).val := by
  induction h generalizing path with
  | untouched t =>
    change Span.render false ((t.eval i).val.toList.map Span.literal)=(t.eval i).val
    rw [Span.render_literal,FreeMonoid.ofList_toList]
  | replaced t =>
    simp [compile,Span.render,Span.word]
  | @branch X r hr ks os aligned ih =>
    change Span.render false (spans (fun j => (aligned j).compile P (path++[j.val])) (r.template.body i)) =
      spell (fun j => (ks j).eval) (r.template.body i)
    exact spans_render false _ _ (fun j k => ih j _ k) _

theorem render_material (P : ShortPlan G) {X : N} {t : Tree G X} {o : Overlay G X}
    (h : Aligned G t o) (path : List ℕ) (i : Fin (G.fan X)) :
    Span.render true (h.compile P path i)=((o.material P).eval i).val := by
  induction h generalizing path with
  | untouched t =>
    change Span.render true ((t.eval i).val.toList.map Span.literal)=(t.eval i).val
    rw [Span.render_literal,FreeMonoid.ofList_toList]
  | replaced t =>
    simp [compile,Span.render,Span.word,Overlay.material]
  | @branch X r hr ks os aligned ih =>
    change Span.render true (spans (fun j => (aligned j).compile P (path++[j.val])) (r.template.body i)) =
      spell (fun j => ((os j).material P).eval) (r.template.body i)
    exact spans_render true _ _ (fun j k => ih j _ k) _

private theorem zero_literal_mass (w : List A) : spanMass (w.map Span.literal)=0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change 0 + spanMass (w.map Span.literal)=0
    rw [ih]

theorem compile_mass (P : ShortPlan G) {X : N} {t : Tree G X} {o : Overlay G X}
    (h : Aligned G t o) (path : List ℕ) :
    (List.ofFn fun i => spanMass (h.compile P path i)).sum = o.mass P := by
  induction h generalizing path with
  | untouched t =>
    simp only [compile,zero_literal_mass,Overlay.mass,List.sum_ofFn,Finset.sum_const_zero]
  | replaced t =>
    simp only [compile,spanMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Span.inserted,Nat.add_zero,Overlay.mass,ShortPlan.τ,Tree.weight,P13.TupleContext.totalLength]
  | @branch X r hr ks os aligned ih =>
    change (List.ofFn fun i => spanMass (spans (fun j => (aligned j).compile P (path++[j.val])) (r.template.body i))).sum =
      (List.ofFn fun i => (os i).mass P).sum
    rw [rule_spans_mass]
    congr 2
    funext i
    exact ih i _

end Overlay.Aligned
end P13.MCFG
