import P13.WordRuntime.ListWorkChart
import P13.WordRuntime.MeteredWordLanguage

/-! Meter the construction of span clauses from the spelled grammar.
Empty spans and both endpoint splits are included in the actual
enumeration, not handled by a separate membership oracle. -/
namespace P11.WordWork.Span

open P11.FixedTyping.NullableBinaryCFG
open P11.WordWork.Factors
variable {A : Type*}

abbrev Boundary (w : List A) := Fin (w.length+1)
abbrev Cell (w : List A) := List A × Boundary w × Boundary w

def slice (w : List A) (i j : Boundary w) : List A :=
  (w.drop i.val).take (j.val-i.val)

def pos (w : List A) : Work (List (Boundary w)) :=
  ⟨List.finRange (w.length+1),w.length+2⟩

def cross {α β : Type*} (xs : List α) (ys : List β) : Work (List (α×β)) :=
  flatMap (fun x => map (fun y => Work.ret (x,y)) ys) xs

theorem cross_mem {α β : Type*} (xs : List α) (ys : List β) (x : α) (y : β) :
    (x,y) ∈ (cross xs ys).value ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cross,flatMap_value,map_value,Work.ret]

theorem cross_bounds {α β : Type*} (xs : List α) (ys : List β) :
    (cross xs ys).steps≤1+xs.length*(3*ys.length+2) ∧
      (cross xs ys).value.length≤xs.length*ys.length := by
  obtain ⟨h,hl⟩ := flatMap_bounds
    (fun x => map (fun y => Work.ret (x,y)) ys) xs (1+ys.length*2) ys.length
    (fun x _ => ⟨map_steps _ ys 1 (fun _ _ => Nat.le_refl 1),by rw [map_value,List.length_map]⟩)
  exact ⟨h.trans (by rw [show 1+ys.length*2+ys.length+1=3*ys.length+2 by ring]),hl⟩

def posPairs (w : List A) : Work (List (Boundary w × Boundary w)) :=
  (pos w).thenDo (fun is => cross is is)

def posTriples (w : List A) : Work (List (Boundary w × Boundary w × Boundary w)) :=
  (pos w).thenDo (fun is => (cross is is).thenDo (cross is))

private theorem in_pos (w : List A) (i : Boundary w) : i ∈ (pos w).value := by simp [pos]
theorem in_posPairs (w : List A) (i j : Boundary w) :
    (i,j) ∈ (posPairs w).value :=
  (cross_mem _ _ _ _).mpr ⟨in_pos w i,in_pos w j⟩
private theorem in_posTriples (w : List A) (i j k : Boundary w) :
    (i,k,j) ∈ (posTriples w).value :=
  (cross_mem _ _ _ _).mpr ⟨in_pos w i,(cross_mem _ _ _ _).mpr ⟨in_pos w k,in_pos w j⟩⟩

variable [DecidableEq A]

def sliced (w : List A) (i j : Boundary w) : Work (List A) :=
  ⟨slice w i j,i.val+(j.val-i.val)+2⟩

def terminalTest (w : List A) (a : A) (i j : Boundary w) : Work Bool :=
  (sliced w i j).thenDo (fun x =>
    both (eqAtom (i.val+1) j.val) (eqWord x [a]))

/-- Produce one clause or no clause, with the tested guard's cost. -/
def emit {C : Type*} (p : Work Bool) (r : Chart.Rule C) : Work (List (Chart.Rule C)) :=
  p.thenDo (fun b => Work.ret (if b then [r] else []))

private theorem emit_mem {C : Type*} (p : Work Bool) (r q : Chart.Rule C) :
    q ∈ (emit p r).value ↔ p.value=true ∧ q=r := by
  cases h : p.value <;> simp [emit,Work.thenDo,Work.ret,h]

def nullRules (G : SpelledRules A) (w : List A) : Work (List (Chart.Rule (Cell w))) :=
  (pos w).thenDo (fun is => (cross G.empty is).thenDo (fun xs =>
    map (fun p => Work.ret ((p.1,p.2,p.2),[])) xs))

def termRules (G : SpelledRules A) (w : List A) : Work (List (Chart.Rule (Cell w))) :=
  (posPairs w).thenDo (fun ij => (cross G.letter ij).thenDo (fun xs =>
    flatMap (fun p => emit (terminalTest w p.1.2 p.2.1 p.2.2) ((p.1.1,p.2.1,p.2.2),[])) xs))

def unitRules (G : SpelledRules A) (w : List A) : Work (List (Chart.Rule (Cell w))) :=
  (posPairs w).thenDo (fun ij => (cross G.unit ij).thenDo (fun xs =>
    flatMap (fun p => emit ⟨decide (p.2.1≤p.2.2),1⟩
      ((p.1.1,p.2.1,p.2.2),[(p.1.2,p.2.1,p.2.2)])) xs))

def forkRules (G : SpelledRules A) (w : List A) : Work (List (Chart.Rule (Cell w))) :=
  (posTriples w).thenDo (fun ijk => (cross G.pair ijk).thenDo (fun xs =>
    flatMap (fun p => emit ⟨decide (p.2.1≤p.2.2.1 ∧ p.2.2.1≤p.2.2.2),1⟩
      ((p.1.1,p.2.1,p.2.2.2),[(p.1.2.1,p.2.1,p.2.2.1),(p.1.2.2,p.2.2.1,p.2.2.2)])) xs))

def combined (G : SpelledRules A) (w : List A) : Work (List (Chart.Rule (Cell w))) :=
  let n := nullRules G w
  let a := termRules G w
  let u := unitRules G w
  let p := forkRules G w
  ⟨n.value++(a.value++(u.value++p.value)),
    n.steps+a.steps+u.steps+p.steps+n.value.length+a.value.length+u.value.length+3⟩

inductive Shape (G : SpelledRules A) (w : List A) : Chart.Rule (Cell w) → Prop
  | empty {X i} : X ∈ G.empty → Shape G w ((X,i,i),[])
  | letter {X a i j} : (X,a) ∈ G.letter → i.val+1=j.val → slice w i j=[a] →
      Shape G w ((X,i,j),[])
  | single {X Y i j} : (X,Y) ∈ G.unit → i≤j → Shape G w ((X,i,j),[(Y,i,j)])
  | pair {X Y Z i k j} : (X,Y,Z) ∈ G.pair → i≤k → k≤j →
      Shape G w ((X,i,j),[(Y,i,k),(Z,k,j)])

theorem combined_mem (G : SpelledRules A) (w : List A) (q : Chart.Rule (Cell w)) :
    q ∈ (combined G w).value ↔ Shape G w q := by
  have ht {a : A} {i j : Boundary w} :
      (terminalTest w a i j).value=true ↔ i.val+1=j.val ∧ slice w i j=[a] := by
    simp [terminalTest,Work.thenDo,sliced,both,eqAtom,eqWord_spec]
  constructor
  · intro h
    simp only [combined,List.mem_append] at h
    rcases h with h | h | h | h
    · simp only [nullRules,Work.thenDo,map_value,Work.ret,List.mem_map,Prod.exists,cross_mem] at h
      obtain ⟨X,i,⟨hx,_⟩,rfl⟩ := h
      exact .empty hx
    · simp only [termRules,Work.thenDo,flatMap_value,List.mem_flatMap,Prod.exists,cross_mem,emit_mem] at h
      obtain ⟨X,a,i,j,⟨hx,_⟩,h,rfl⟩ := h
      exact .letter hx (ht.mp h).1 (ht.mp h).2
    · simp only [unitRules,Work.thenDo,flatMap_value,List.mem_flatMap,Prod.exists,cross_mem,emit_mem,
        decide_eq_true_eq] at h
      obtain ⟨X,Y,i,j,⟨hx,_⟩,h,rfl⟩ := h
      exact .single hx h
    · simp only [forkRules,Work.thenDo,flatMap_value,List.mem_flatMap,Prod.exists,cross_mem,emit_mem,
        decide_eq_true_eq] at h
      obtain ⟨X,Y,Z,i,k,j,⟨hx,_⟩,⟨h₁,h₂⟩,rfl⟩ := h
      exact .pair hx h₁ h₂
  · intro h
    simp only [combined,List.mem_append]
    cases h with
    | @empty X i hx =>
      left
      simp only [nullRules,Work.thenDo,map_value,Work.ret,List.mem_map,Prod.exists,cross_mem]
      exact ⟨X,i,⟨hx,in_pos _ _⟩,rfl⟩
    | @letter X a i j hx hij hs =>
      right; left
      simp only [termRules,Work.thenDo,flatMap_value,List.mem_flatMap,Prod.exists,cross_mem,emit_mem]
      exact ⟨X,a,i,j,⟨hx,in_posPairs _ _ _⟩,ht.mpr ⟨hij,hs⟩,rfl⟩
    | @single X Y i j hx hs =>
      right; right; left
      simp only [unitRules,Work.thenDo,flatMap_value,List.mem_flatMap,Prod.exists,cross_mem,emit_mem,
        decide_eq_true_eq]
      exact ⟨X,Y,i,j,⟨hx,in_posPairs _ _ _⟩,hs,rfl⟩
    | @pair X Y Z i k j hx h₁ h₂ =>
      right; right; right
      simp only [forkRules,Work.thenDo,flatMap_value,List.mem_flatMap,Prod.exists,cross_mem,emit_mem,
        decide_eq_true_eq]
      exact ⟨X,Y,Z,i,k,j,⟨hx,in_posTriples _ _ _ _⟩,⟨h₁,h₂⟩,rfl⟩

end P11.WordWork.Span
