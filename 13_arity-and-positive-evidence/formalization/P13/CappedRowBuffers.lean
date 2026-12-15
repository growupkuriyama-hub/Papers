import P13.CappedRowAdjacency
import P13.CappedUnaryAdapter

/-! An occurrence-indexed buffer plan for a native MCFG row. The plan
specifies the prefixes and suffixes that must be supplied by the private
child chains. Literal-only rows instead require a head suffix. -/
namespace P13.MCFG.CappedRowAlignment
open P13.CappedComponentNormalize
variable {A : Type} {r : ℕ} {ar : Fin r → ℕ}

abbrev Buffer (A : Type) {r : ℕ} (ar : Fin r → ℕ) := Var ar × List A × List A

def buffers : Word A → List (Var ar × Word A) → List (Buffer A ar)
  | _, [] => []
  | h, [(v,w)] => [(v,h.toList.drop 1,w.toList.dropLast)]
  | h, (v,w)::b::vs => (v,h.toList.drop 1,[]) :: buffers w (b::vs)

theorem buffer_slots (h : Word A) (vs : List (Var ar × Word A)) :
    (buffers h vs).map Prod.fst = vs.map Prod.fst := by
  match vs with
  | [] => rfl
  | [(v,w)] => rfl
  | (v,w)::b::vs => simp only [buffers,List.map_cons,buffer_slots w (b::vs)]

private def readRow (get : Var ar → List A) (xs : List (Symbol A ar)) : List A :=
  xs.flatMap fun a => a.elim (fun a => [a]) get

private theorem readRow_lit (get : Var ar → List A) (w : List A) :
    readRow get (w.map Sum.inl) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (a::·) ih

private theorem readRow_append (get : Var ar → List A) (u v : List (Symbol A ar)) :
    readRow get (u ++ v) = readRow get u ++ readRow get v := List.flatMap_append ..

private theorem with_head (get : Var ar → List A) (w : List A)
    (v : Var ar) (ys : List (Symbol A ar)) :
    readRow get (w.head?.toList.map Sum.inl ++ .inr v :: ys) =
      kept w ++ get v ++ readRow get ys := by
  rw [readRow_append,readRow_lit]
  have h : w.head?.toList = kept w := by cases w <;> rfl
  rw [h]
  exact (List.append_assoc ..).symm

def keptSymbols (h : Word A) (vs : List (Var ar × Word A)) : List (Symbol A ar) :=
  (before h vs).flatMap (fun (w,v) => w.head?.toList.map Sum.inl ++ [Sum.inr v]) ++
    (trailing h vs).getLast?.toList.map Sum.inl

private theorem read_buffered (get old : Var ar → List A) (h : Word A)
    (vs : List (Var ar × Word A)) (hne : vs ≠ [])
    (hbuf : ∀ p ∈ buffers h vs, get p.1 = (p.2.1 ++ old p.1) ++ p.2.2) :
    readRow get (keptSymbols h vs) = adapted old (trailing h vs) (before h vs) := by
  match vs with
  | [] => exact False.elim (hne rfl)
  | [(v,w)] =>
    have hv := hbuf (v,h.toList.drop 1,w.toList.dropLast) (by simp [buffers])
    have he : keptSymbols h [(v,w)] =
        h.toList.head?.toList.map Sum.inl ++ .inr v :: w.toList.getLast?.toList.map Sum.inl := by
      simp [keptSymbols,before,trailing,List.append_assoc]
    rw [he,with_head,readRow_lit,hv]
    simp [adapted,before,trailing,List.append_assoc]
  | (v,w)::b::vs =>
    have hv := hbuf (v,h.toList.drop 1,[]) (by simp [buffers])
    have hh (p) (hp : p ∈ buffers w (b::vs)) : get p.1 = (p.2.1 ++ old p.1) ++ p.2.2 :=
      hbuf p (List.mem_cons_of_mem _ hp)
    have he : keptSymbols h ((v,w)::b::vs) =
        h.toList.head?.toList.map Sum.inl ++ .inr v :: keptSymbols w (b::vs) := by
      simp only [keptSymbols,before,trailing,List.flatMap_cons,List.append_assoc,List.singleton_append,
        List.cons_append,List.nil_append]
    rw [he,with_head,hv,read_buffered get old w (b::vs) (by simp) hh]
    simp [before,trailing,adapted,List.append_assoc]

private theorem read_spell (x : (i : Fin r) → Tuple A (ar i)) (row : List (Symbol A ar)) :
    readRow (fun v => (x v.1 v.2).val.toList) row = (spell x row).toList := by
  induction row with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [readRow,Symbol.render,FreeMonoid.toList_mul] at ih ⊢ <;> exact ih

theorem core_with_child_buffers
    (row : List (Symbol A ar)) (x x' : (i : Fin r) → Tuple A (ar i))
    (hbuf : ∀ p ∈ buffers (LiteralBlocks.encode row).first (LiteralBlocks.encode row).following,
      (x' p.1.1 p.1.2).val.toList = (p.2.1 ++ (x p.1.1 p.1.2).val.toList) ++ p.2.2) :
    let b := LiteralBlocks.encode row
    (spell x' (core row)).toList ++
      (if b.following.isEmpty then b.first.toList.drop 1 else []) = (spell x row).toList := by
  dsimp only [core]
  split
  · rename_i he
    have hz := (LiteralBlocks.encode row).following
    have hs : (LiteralBlocks.encode row).following = [] := List.isEmpty_iff.mp he
    have rEq := LiteralBlocks.decode_encode row
    rw [LiteralBlocks.decode,hs,List.flatMap_nil,List.append_nil] at rEq
    rw [←rEq] at ⊢
    have hspell (xx : (i : Fin r) → Tuple A (ar i)) (l : List A) :
        (spell xx (l.map Sum.inl)).toList = l :=
      (read_spell xx _).symm.trans (readRow_lit _ _)
    -- Rewriting the original spelling globally also changes its decomposition.
    rw [rEq] at ⊢
    rw [hspell]
    conv_rhs => rw [←rEq,hspell]
    have he (w : List A) : w.head?.toList = kept w := by cases w <;> rfl
    rw [he,variable_free_split]
  · rename_i he
    rw [List.append_nil,←read_spell]
    change readRow _ (keptSymbols (LiteralBlocks.encode row).first _) = _
    rw [read_buffered _ (fun v => (x v.1 v.2).val.toList) _ _ (fun eq => he (List.isEmpty_iff.mpr eq)) hbuf]
    exact adapted_literal_row x row

end P13.MCFG.CappedRowAlignment
