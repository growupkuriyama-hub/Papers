import P13.MCFGRunFrame
import P13.MCFGSpanPositions

/-! Expose a fixed subtree's components as distinct holes in the
actual surrounding derivation. Only other subtrees are expanded
to letters, and the production orders the holes in the same way
as it orders the ordinary yield. -/
namespace P13.MCFG.TreeFrame

open P11.FixedTyping P13.Completion

variable {A N : Type*} {G : Grammar A N}

private def rowTokens {rank : ℕ} {arity : Fin rank → ℕ} {d : ℕ}
    (insert : ∀ i, Fin (arity i) → List (Token A d)) :
    List (Symbol A arity) → List (Token A d) :=
  List.flatMap (fun x => match x with
    | .inl c => [.letter c]
    | .inr v => insert v.1 v.2)

def tape : {X Y : N} → TreeFrame G X Y → Fin (G.fan X) → List (Token A (G.fan Y))
  | _, _, .hole _, i => [.hole i]
  | _, _, .node r _ kids j inner, k =>
    rowTokens (Function.update (fun i k => ((kids i).eval k).val.toList.map Token.letter) j
      inner.tape) (r.template.body k)

private theorem text_spells {d : ℕ} (x : Tuple A d) (letters : List A) :
    spelling x (letters.map Token.letter)=FreeMonoid.ofList letters := by
  induction letters with
  | nil => rfl
  | cons c cs ih =>
    change FreeMonoid.of c * spelling x (cs.map Token.letter) = FreeMonoid.ofList (c::cs)
    rw [ih]
    rfl

private theorem row_spells {rank : ℕ} {arity : Fin rank → ℕ} {d : ℕ}
    (x : Tuple A d) (children : (i : Fin rank) → Tuple A (arity i))
    (insert : ∀ i, Fin (arity i) → List (Token A d))
    (sound : ∀ i k, spelling x (insert i k)=(children i k).val)
    (row : List (Symbol A arity)) :
    spelling x (rowTokens insert row)=spell children row := by
  induction row with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | inl c =>
      change FreeMonoid.of c*spelling x (rowTokens insert zs)=
        FreeMonoid.of c*spell children zs
      rw [ih]
    | inr v =>
      change spelling x (insert v.1 v.2++rowTokens insert zs)=
        (children v.1 v.2).val*spell children zs
      rw [spelling_append,sound,ih]

/-- Using the exact same sequence of literals and component markers
recovers the entire word before and after any reset inside the
distinguished subtree. -/
theorem tape_spells {X Y : N} (F : TreeFrame G X Y) (t : Tree G Y) (k : Fin (G.fan X)) :
    spelling t.eval (F.tape k)=((F.plug t).eval k).val := by
  induction F with
  | hole X => change (t.eval k).val * 1 = _; simp [plug]
  | node r legal kids j inner ih =>
    change spelling t.eval
      (rowTokens (Function.update (fun i k => ((kids i).eval k).val.toList.map Token.letter)
        j inner.tape) (r.template.body k)) =
      spell (fun i => (Function.update kids j (inner.plug t) i).eval) (r.template.body k)
    apply row_spells
    intro i l
    by_cases he : i=j
    · subst i
      simpa only [Function.update_self] using ih t l
    · rw [Function.update_of_ne he,Function.update_of_ne he,text_spells,FreeMonoid.ofList_toList]


def holeCount {d : ℕ} (j : Fin d) (ps : List (Token A d)) : ℕ :=
  (ps.filterMap fun p => match p with | .letter _ => none | .hole k => some k).count j

private theorem holeCount_append {d : ℕ} (j : Fin d) (p q : List (Token A d)) :
    holeCount j (p++q)=holeCount j p+holeCount j q := by
  simp only [holeCount,List.filterMap_append,List.count_append]

private theorem holeCount_text {d : ℕ} (j : Fin d) (cs : List A) :
    holeCount j (cs.map Token.letter)=0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa only [holeCount,List.map_cons,List.filterMap_cons_none] using ih

private theorem read_append {rank : ℕ} {arity : Fin rank → ℕ} (p q : List (Symbol A arity)) :
    readVars (p++q)=readVars p++readVars q := by
  induction p with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [readVars,ih]

private theorem count_row {rank : ℕ} {arity : Fin rank → ℕ} {d : ℕ}
    (j : Fin d) (ins : ∀ i, Fin (arity i) → List (Token A d)) (xs : List (Symbol A arity)) :
    holeCount j (rowTokens ins xs)=((readVars xs).map fun v => holeCount j (ins v.1 v.2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl a =>
      change holeCount j (Token.letter a::rowTokens ins xs)=_
      exact ih
    | inr v =>
      change holeCount j (ins v.1 v.2++rowTokens ins xs)=
        holeCount j (ins v.1 v.2)+((readVars xs).map fun v => holeCount j (ins v.1 v.2)).sum
      rw [holeCount_append,ih]

private theorem count_rows {rank : ℕ} {arity : Fin rank → ℕ} {d : ℕ}
    (j : Fin d) (ins : ∀ i, Fin (arity i) → List (Token A d))
    (xs : List (List (Symbol A arity))) :
    (xs.map fun row => holeCount j (rowTokens ins row)).sum=
      ((readVars xs.flatten).map fun v => holeCount j (ins v.1 v.2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,read_append,List.map_append,
      List.sum_append]
    rw [count_row,ih]

private theorem enum_sum {rank : ℕ} {arity : Fin rank → ℕ} (q : Var arity → ℕ) :
    ((enumerate arity).map q).sum=∑ i, ∑ k, q ⟨i,k⟩ := by
  have h : ∀ xs : List (List (Var arity)),
      (xs.flatten.map q).sum=(xs.map fun x => (x.map q).sum).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  simp only [enumerate,h,List.map_ofFn,List.sum_ofFn,Function.comp_def]

private theorem count_linear {rank d e : ℕ} {arity : Fin rank → ℕ}
    (r : Rule A d arity) (j : Fin e) (ins : ∀ i, Fin (arity i) → List (Token A e)) :
    (∑ i, holeCount j (rowTokens ins (r.body i)))=∑ i, ∑ k, holeCount j (ins i k) := by
  have h := count_rows j ins (List.ofFn r.body)
  rw [List.map_ofFn,List.sum_ofFn] at h
  exact h.trans (((r.linear.map fun v => holeCount j (ins v.1 v.2)).sum_eq).trans (enum_sum _))

/-- Linearity and nondeletion ensure that every exposed component
has one position in the entire output tuple. This assertion does
not require that the components from different subtrees stay
together or that the nonterminal occurs only once. -/
theorem tape_one {X Y : N} (F : TreeFrame G X Y) (j : Fin (G.fan Y)) :
    (∑ k, holeCount j (F.tape k))=1 := by
  induction F with
  | hole X =>
    change (∑ k, holeCount (A:=A) j [Token.hole k])=1
    have h : ∀ k : Fin (G.fan X), holeCount (A:=A) j [Token.hole k]=if k=j then 1 else 0 := by
      intro k
      by_cases he : k=j
      · subst k; simp [holeCount]
      · simp [holeCount,he,Ne.symm he]
    simp [h]
  | node r legal kids b inner ih =>
    let ins := Function.update (fun i k => ((kids i).eval k).val.toList.map Token.letter) b
      inner.tape
    change (∑ k, holeCount j (rowTokens ins (r.template.body k)))=1
    rw [count_linear]
    have he : ∀ i : Fin r.rank, (∑ k, holeCount j (ins i k))=if i=b then 1 else 0 := by
      intro i
      by_cases h : i=b
      · subst i
        simpa only [ins,Function.update_self,if_true] using ih j
      · rw [if_neg h]
        have hu : ins i = fun k => ((kids i).eval k).val.toList.map Token.letter :=
          Function.update_of_ne h _ _
        simp only [hu,holeCount_text,Finset.sum_const_zero]
    simp [he]


theorem mem_root_tape {X Y : N} (F : TreeFrame G X Y) (h : G.fan X=1)
    (j : Fin (G.fan Y)) :
    Token.hole j∈F.tape ⟨0,h.symm ▸ Nat.zero_lt_one⟩ := by
  have ht := F.tape_one j
  have aux : ∀ k : Fin (G.fan X), k=⟨0,h.symm ▸ Nat.zero_lt_one⟩ := fun k =>
    Fin.ext (by have hk := k.isLt; omega)
  have ho := Finset.sum_congr rfl (fun k (_ : k∈Finset.univ) =>
    congrArg (fun u => holeCount j (F.tape u)) (aux k))
  have hc : Fintype.card (Fin (G.fan X))=1 := (Fintype.card_fin _).trans h
  rw [Finset.sum_const,Finset.card_univ,hc,one_nsmul,ht] at ho
  change 1=holeCount j (F.tape ⟨0,h.symm ▸ Nat.zero_lt_one⟩) at ho
  have hm : 0<holeCount j (F.tape ⟨0,h.symm ▸ Nat.zero_lt_one⟩) := by rw [←ho]; decide
  rw [holeCount,List.count_pos_iff,List.mem_filterMap] at hm
  obtain ⟨i,hi,he⟩ := hm
  cases i with
  | letter => simp at he
  | hole z =>
    cases Option.some.inj he
    exact hi

def tapeSpan {d : ℕ} (x y : Tuple A d) : Token A d → Span A
  | .letter c => .literal c
  | .hole i => .replaced ⟨[],i.val⟩ (x i) (y i)

theorem render_tapeSpan {d : ℕ} (x y : Tuple A d) (ps : List (Token A d)) (revised : Bool) :
    Span.render revised (ps.map (tapeSpan x y))=spelling (if revised then y else x) ps := by
  induction ps with
  | nil => rfl
  | cons z zs ih =>
    change (tapeSpan x y z).word revised * Span.render revised (zs.map (tapeSpan x y)) =
      z.at (if revised then y else x) * spelling (if revised then y else x) zs
    rw [ih]
    cases revised <;> cases z <;> rfl

/-- Each component has an actual old and revised start offset in
the start word. All old offsets are read from a single nonoverlapping
span list; the same list also dictates every intermediate ordering. -/
theorem root_spans {X Y : N} (F : TreeFrame G X Y) (h : G.fan X=1)
    (t u : Tree G Y) (j : Fin (G.fan Y)) :
    let k : Fin (G.fan X) := ⟨0,h.symm ▸ Nat.zero_lt_one⟩
    let ps := (F.tape k).map (tapeSpan t.eval u.eval)
    let z : Span A := .replaced ⟨[],j.val⟩ (t.eval j) (u.eval j)
    (∃ i, (i,z)∈Span.positions false 0 ps ∧
      ((((F.plug t).eval k).val.toList.drop i).take (t.eval j).val.length)=(t.eval j).val.toList) ∧
    (∃ i, (i,z)∈Span.positions true 0 ps ∧
      ((((F.plug u).eval k).val.toList.drop i).take (u.eval j).val.length)=(u.eval j).val.toList) := by
  dsimp only
  have hs := F.mem_root_tape h j
  have get (b : Bool) : ∃ i,
      (i,tapeSpan t.eval u.eval (Token.hole j))∈Span.positions b 0
        ((F.tape ⟨0,h.symm ▸ Nat.zero_lt_one⟩).map (tapeSpan t.eval u.eval)) := by
    have hm : tapeSpan t.eval u.eval (Token.hole j)∈
        (F.tape ⟨0,h.symm ▸ Nat.zero_lt_one⟩).map (tapeSpan t.eval u.eval) :=
      List.mem_map.mpr ⟨_,hs,rfl⟩
    rw [←Span.positions_keep_order b 0
      ((F.tape ⟨0,h.symm ▸ Nat.zero_lt_one⟩).map (tapeSpan t.eval u.eval))] at hm
    obtain ⟨⟨i,z⟩,hz,he⟩ := List.mem_map.mp hm
    dsimp only at he
    subst z
    exact ⟨i,hz⟩
  obtain ⟨i,hi⟩ := get false
  obtain ⟨l,hl⟩ := get true
  refine ⟨⟨i,hi,?_⟩,⟨l,hl,?_⟩⟩
  · have hh := Span.positions_interval hi
    rw [render_tapeSpan] at hh
    simpa only [tapeSpan,Span.word,Bool.false_eq_true,if_false,F.tape_spells] using hh.2.2
  · have hh := Span.positions_interval hl
    rw [render_tapeSpan] at hh
    simpa only [tapeSpan,Span.word,if_true,F.tape_spells] using hh.2.2

end P13.MCFG.TreeFrame
