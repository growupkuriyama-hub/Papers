import P13.CappedProductDomain

/-! The factor budget in the fixed-cap characteristic-sample construction.
The component token lists already have singleton terminal blocks. This
lemma counts their displayed factors; it does not transform a grammar. -/
namespace P13.CappedDisplayBound

inductive Token (A I : Type) where
  | letter : A → Token A I
  | slot : I → Token A I

variable {A I : Type}

def solitary : List (Token A I) → Prop
  | .letter _ :: .letter _ :: _ => False
  | _ :: ts => solitary ts
  | [] => True

def slots : List (Token A I) → Nat
  | [] => 0
  | .slot _ :: ts => 1 + slots ts
  | .letter _ :: ts => slots ts

theorem component_bound (ts : List (Token A I)) (h : solitary ts) :
    ts.length ≤ 2 * slots ts + 1 := by
  match ts with
  | [] => simp [slots]
  | .slot i :: ts =>
    have hb := component_bound ts (show solitary ts from h)
    simp only [List.length_cons,slots]
    omega
  | .letter a :: [] => simp [slots]
  | .letter _ :: .letter _ :: _ => exact False.elim h
  | .letter _ :: .slot _ :: ts =>
    have hb := component_bound ts (show solitary ts from h)
    simp only [List.length_cons,slots]
    omega
termination_by ts.length

def render (name : I → List A) : Token A I → List A
  | .letter a => [a]
  | .slot i => name i

/-- One left context piece paired with each output component. -/
def body (name : I → List A) (parts : List (List A × List (Token A I))) :
    List (List A) :=
  parts.flatMap fun p => p.1 :: p.2.map (render name)

def totalSlots (parts : List (List A × List (Token A I))) : Nat :=
  (parts.map fun p => slots p.2).sum

theorem body_bound (name : I → List A) (parts : List (List A × List (Token A I)))
    (h : ∀ p ∈ parts, solitary p.2) :
    (body name parts).length ≤ 2 * totalSlots parts + 2 * parts.length := by
  induction parts with
  | nil => simp [body,totalSlots]
  | cons p parts ih =>
    have hp := component_bound p.2 (h p (List.mem_cons_self ..))
    have htail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [body,List.flatMap_cons,List.length_append,List.length_cons,List.length_map,
      totalSlots,List.map_cons,List.sum_cons] at htail ⊢
    omega

def displayed (name : I → List A) (parts : List (List A × List (Token A I)))
    (last : List A) : List A := (body name parts ++ [last]).flatten

private theorem filter_nonempty_flatten (xs : List (List A)) :
    (xs.filter fun w => !w.isEmpty).flatten = xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [ih]

/-- A sample formed by filling a normalized rule has at most 2fc+2f+1
basis or singleton factors if the rule uses at most fc slot occurrences. -/
theorem capped_display (B : List A → Prop) (name : I → List A)
    (parts : List (List A × List (Token A I))) (last : List A) (f c : Nat)
    (hParts : parts.length ≤ f) (hSlots : totalSlots parts ≤ f*c)
    (hSol : ∀ p ∈ parts, solitary p.2)
    (hFixed : ∀ p ∈ parts, B p.1 ∨ p.1 = []) (hLast : B last ∨ last = [])
    (hNames : ∀ i, B (name i) ∨ name i = []) :
    P13.CappedProductDomain.AtMost (fun w => B w ∨ ∃ a, w = [a])
      (2*f*c+2*f+1) (displayed name parts last) := by
  let raw := body name parts ++ [last]
  refine ⟨raw.filter (fun w => !w.isEmpty), ?_, ?_, filter_nonempty_flatten raw⟩
  · apply Nat.le_trans (List.length_filter_le _ _)
    have hb := body_bound name parts hSol
    simp only [raw,List.length_append,List.length_cons,List.length_nil,Nat.mul_assoc]
    omega
  · intro x hx
    have hxne : x ≠ [] := by
      intro e
      subst x
      simpa using (List.mem_filter.mp hx).2
    rcases List.mem_append.mp (List.mem_filter.mp hx).1 with hbody | ht
    · obtain ⟨p,hp,hp'⟩ := List.mem_flatMap.mp hbody
      rcases List.mem_cons.mp hp' with rfl | he
      · exact Or.inl ((hFixed p hp).resolve_right hxne)
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
        cases t with
        | slot i => exact Or.inl ((hNames i).resolve_right hxne)
        | letter a => exact Or.inr ⟨a,rfl⟩
    · obtain rfl : x = last := List.mem_singleton.mp ht
      exact Or.inl (hLast.resolve_right hxne)

end P13.CappedDisplayBound
