import P13.MCFGSpanPositions

/-! Maximal old stretches separated by positive inserted components.
Counting stretches is independent of the interleaving of children. -/
namespace P13.MCFG

open P11.FixedTyping

variable {A : Type*}

inductive Chunk (A : Type*) where
  | original (letters : List A)
  | replacement (key : ComponentKey) (old new : PosWord A)

namespace Chunk

def word (revised : Bool) : Chunk A → Word A
  | .original xs => FreeMonoid.ofList xs
  | .replacement _ u v => (if revised then v else u).val

def render (revised : Bool) (cs : List (Chunk A)) : Word A :=
  (cs.map (word revised)).prod

def prepend (a : A) : List (Chunk A) → List (Chunk A)
  | .original xs::cs => .original (a::xs)::cs
  | cs => .original [a]::cs

def group : List (Span A) → List (Chunk A)
  | [] => []
  | .literal a::xs => prepend a (group xs)
  | .replaced k u v::xs => .replacement k u v::group xs

private theorem render_prepend (revised : Bool) (a : A) (cs : List (Chunk A)) :
    render revised (prepend a cs) = FreeMonoid.of a * render revised cs := by
  cases cs with
  | nil => simp [prepend,render,word]
  | cons c cs => cases c <;> simp [prepend,render,word,mul_assoc]

theorem render_group (revised : Bool) (xs : List (Span A)) :
    render revised (group xs)=Span.render revised xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | literal a =>
      change render revised (prepend a (group xs))=FreeMonoid.of a * Span.render revised xs
      rw [render_prepend,ih]
    | replaced k u v =>
      change (if revised then v else u).val * render revised (group xs)=
        (if revised then v else u).val * Span.render revised xs
      rw [ih]

def oldCount : List (Chunk A) → ℕ
  | [] => 0
  | .original _ :: cs => 1+oldCount cs
  | .replacement _ _ _ :: cs => oldCount cs

def newCount : List (Chunk A) → ℕ
  | [] => 0
  | .original _ :: cs => newCount cs
  | .replacement _ _ _ :: cs => 1+newCount cs

def mass : List (Chunk A) → ℕ
  | [] => 0
  | .original _ :: cs => mass cs
  | .replacement _ _ v :: cs => v.val.length+mass cs

def startsOld : List (Chunk A) → ℕ
  | .original _ :: _ => 1
  | _ => 0

private theorem prepend_invariant (a : A) (cs : List (Chunk A))
    (h : oldCount cs ≤ newCount cs + startsOld cs) :
    oldCount (prepend a cs) ≤ newCount (prepend a cs) + startsOld (prepend a cs) := by
  cases cs with
  | nil => simp [prepend,oldCount,newCount,startsOld]
  | cons c cs =>
    cases c <;> simp only [prepend,oldCount,newCount,startsOld] at h ⊢ <;> omega

theorem group_alternates (xs : List (Span A)) :
    oldCount (group xs) ≤ newCount (group xs)+startsOld (group xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | literal a => exact prepend_invariant a (group xs) ih
    | replaced k u v =>
      change oldCount (group xs) ≤ (1+newCount (group xs))+0
      have hs : startsOld (group xs)≤1 := by
        cases group xs with
        | nil => simp [prepend,oldCount,newCount,startsOld]
        | cons c cs => cases c <;> simp [startsOld]
      omega

private theorem prepend_mass (a : A) (cs : List (Chunk A)) : mass (prepend a cs)=mass cs := by
  cases cs with
  | nil => rfl
  | cons c cs => cases c <;> rfl

theorem mass_group (xs : List (Span A)) : mass (group xs)=spanMass xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | literal a =>
      change mass (prepend a (group xs))=0+spanMass xs
      rw [prepend_mass,ih,Nat.zero_add]
    | replaced k u v =>
      change v.val.length+mass (group xs)=v.val.length+spanMass xs
      rw [ih]

theorem newCount_le_mass (cs : List (Chunk A)) : newCount cs≤mass cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | original xs => exact ih
    | replacement k u v =>
      exact Nat.add_le_add
        (Nat.pos_of_ne_zero (fun h => v.property (FreeMonoid.length_eq_zero.mp h))) ih

theorem oldCount_bound (xs : List (Span A)) :
    oldCount (group xs)≤spanMass xs+1 := by
  have hm := newCount_le_mass (group xs)
  have hr := group_alternates xs
  have hf : startsOld (group xs)≤1 := by
    cases group xs with
    | nil => simp [prepend,oldCount,newCount,startsOld]
    | cons c cs => cases c <;> simp [startsOld]
  rw [mass_group] at hm
  omega

/-- Bounded retained material for an original stretch, with inserted
pieces left intact. This relation does not itself justify which
concrete copies a collection trace has moved. -/
inductive Pack (D : ℕ) : List (Chunk A) → List (Word A) → Prop
  | nil : Pack D [] []
  | old {xs : List A} {r : PosWord A} {cs : List (Chunk A)} {rs : List (Word A)} :
      r.val.length≤3*D → Pack D cs rs → Pack D (.original xs::cs) (r.val::rs)
  | keep {k : ComponentKey} {u v : PosWord A} {cs : List (Chunk A)} {rs : List (Word A)} :
      Pack D cs rs → Pack D (.replacement k u v::cs) (v.val::rs)

theorem Pack.length_bound {D : ℕ} {cs : List (Chunk A)} {rs : List (Word A)}
    (h : Pack D cs rs) : rs.prod.length≤mass cs+3*D*oldCount cs := by
  induction h with
  | nil => simp [mass,oldCount]
  | old hLen _ ih =>
    simp only [List.prod_cons,FreeMonoid.length_mul,mass,oldCount,Nat.mul_add,Nat.mul_one]
    omega
  | keep _ ih =>
    simp only [List.prod_cons,FreeMonoid.length_mul,mass,oldCount]
    omega

end Chunk

namespace Overlay.Aligned

variable {N : Type*} {G : Grammar A N} {X : N} {t : Tree G X} {o : Overlay G X}

/-- At most one extra old stretch per component, independently
of the positions occupied by distinct child yields. -/
theorem old_stretches_le (h : Aligned G t o) (P : ShortPlan G) (path : List ℕ) :
    (∑ i, Chunk.oldCount (Chunk.group (h.compile P path i))) ≤ o.mass P + G.fan X := by
  have hm := h.compile_mass P path
  rw [List.sum_ofFn] at hm
  calc
    _ ≤ ∑ i, (spanMass (h.compile P path i)+1) :=
      Finset.sum_le_sum (fun i _ => Chunk.oldCount_bound (h.compile P path i))
    _ = _ := by rw [Finset.sum_add_distrib,hm]; simp

/-- Once each retained old stretch has length at most 3D, the exact
residual bound follows for all components combined. The existence
and membership preservation of such a packing is separate. -/
theorem packed_residue_bound (h : Aligned G t o) (P : ShortPlan G) (path : List ℕ)
    (D : ℕ) (rs : Fin (G.fan X) → List (Word A))
    (pack : ∀ i, Chunk.Pack D (Chunk.group (h.compile P path i)) (rs i)) {M : ℕ}
    (hM : o.mass P≤M) :
    (∑ i, (rs i).prod.length) ≤ M+3*D*(M+G.fan X) := by
  have hm := h.compile_mass P path
  rw [List.sum_ofFn] at hm
  calc
    _ ≤ ∑ i, (spanMass (h.compile P path i)+3*D*Chunk.oldCount (Chunk.group (h.compile P path i))) :=
      Finset.sum_le_sum (fun i _ => by
        simpa only [Chunk.mass_group] using (pack i).length_bound)
    _ = o.mass P+3*D*(∑ i, Chunk.oldCount (Chunk.group (h.compile P path i))) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,hm]
    _ ≤ _ := Nat.add_le_add hM
      (Nat.mul_le_mul_left _ ((h.old_stretches_le P path).trans (Nat.add_le_add_right hM _)))

end Overlay.Aligned
end P13.MCFG
