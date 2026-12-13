import P13.MCFGTrees

open P13 P13.MCFG P11.FixedTyping

private abbrev arity (_ : Fin 2) : ℕ := 2
private def v (i : Fin 2) (j : Fin (arity i)) : Var arity := ⟨i,j⟩

private def cross : Rule Char 1 arity where
  body _ := [.inr (v 0 0),.inr (v 1 0),.inl '#',.inr (v 0 1),.inr (v 1 1)]
  positive _ := by simp
  linear := by
    change [v 0 0,v 1 0,v 0 1,v 1 1].Perm [v 0 0,v 0 1,v 1 0,v 1 1]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)

private def letter (a : Char) : PosWord Char :=
  ⟨FreeMonoid.ofList [a],by intro h; exact List.cons_ne_nil a [] (FreeMonoid.ofList.injective h)⟩

private def words (i : Fin 2) (j : Fin (arity i)) : PosWord Char :=
  if i=0 then
    if j=0 then letter 'a' else letter 'c'
  else if j=0 then letter 'b' else letter 'd'

private def edge (p : Fin 6) (a : Char) (q : Fin 6) : Prop :=
  q.val=p.val+1 ∧ (['a','b','#','c','d'] : List Char)[p.val]?=some a

example : (cross.eval words 0).val.toList="ab#cd".toList := by decide

example : TupleContext.totalLength (cross.eval words) = 5 := by decide

private theorem row_path : Path edge 0 (cross.eval words 0).val.toList 5 := by
  change Path edge 0 ['a','b','#','c','d'] 5
  refine .cons (r:=1) ?_ (.cons (r:=2) ?_ (.cons (r:=3) ?_ (.cons (r:=4) ?_ (.cons (r:=5) ?_ (.nil 5))))) <;>
    exact ⟨rfl,rfl⟩

example : ∃ jump : Var arity → Fin 6×Fin 6,
    LocalRun edge jump 0 (cross.body 0) 5 ∧
      ∀ v, Path edge (jump v).1 (words v.1 v.2).val.toList (jump v).2 := by
  have hp : ∀ i : Fin 1, Path edge 0 (cross.eval words i).val.toList 5 := by
    intro i
    rw [Subsingleton.elim i 0]
    exact row_path
  obtain ⟨jump,hrows,hchild⟩ := (cross.annotation_iff edge words (fun _ => (0,5))).mp hp
  exact ⟨jump,hrows 0,hchild⟩

example : ¬ edge 0 'b' 1 := by
  rintro ⟨_,h⟩
  cases h
