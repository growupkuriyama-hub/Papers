import P13.FrameHoleOrder

/-! A real root tape is a tuple context, including when its final
hole is at the very end of the word. The temporary final literal
below is cancelled; it is not a grammar symbol added to the target. -/
namespace P13.MCFG.TreeFrame
open P11.FixedTyping P13.Completion P13.TupleContext

variable {A N : Type*} {G : Grammar A N}
variable {d : ℕ}

private theorem followed_snoc (a : A) (ps : List (Token A d)) (hs : Separated ps) :
    Followed (ps++[.letter a]) := by
  induction ps with
  | nil => trivial
  | cons z ps ih =>
    have hRest := (List.chain'_cons'.mp hs).2
    cases z with
    | letter c => exact ih hRest
    | hole i =>
      refine ⟨?_,ih hRest⟩
      cases ps with
      | nil => exact ⟨a,[],rfl⟩
      | cons q qs =>
        have hh := (List.chain'_cons'.mp hs).1 q (by simp)
        cases q with
        | letter c => exact ⟨c,qs++[.letter a],rfl⟩
        | hole k =>
          rcases hh with ⟨b,hb⟩|⟨b,hb⟩ <;> cases hb

private theorem last_hole_split {h : ℕ} (E : TupleContext A (h+1)) :
    ∃ p, contextTokens E=p++[.hole (Fin.last h)]++E.right.toList.map Token.letter := by
  let body (i : Fin (h+1)) := Token.hole i::(E.afterHole i).toList.map Token.letter
  refine ⟨E.left.toList.map Token.letter ++ (List.ofFn fun i : Fin h => body i.castSucc).flatten,?_⟩
  unfold contextTokens
  change E.left.toList.map Token.letter ++ (List.ofFn body).flatten ++ _=_
  rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.flatten_singleton]
  have hLast : E.afterHole (Fin.last h)=1 := by
    unfold TupleContext.afterHole
    rw [dif_neg (by simp)]
  simp only [body,hLast,List.append_assoc]
  rfl

theorem context_of_separated {d : ℕ} (hd : 0<d) (a : A) (ps : List (Token A d))
    (ho : headIds ps=List.finRange d) (hs : Separated ps) :
    ∃ E : TupleContext A d, ps=contextTokens E := by
  cases d with
  | zero => omega
  | succ h =>
    have hOrd : headIds (ps++[.letter a])=List.finRange (h+1) := by
      simp only [hole_ids_append,headIds,List.append_nil]
      exact ho
    obtain ⟨E,he⟩ := context_of_ordered _ hOrd (followed_snoc a ps hs)
    have hRight : E.right.toList≠[] := by
      intro hr
      obtain ⟨p,hp⟩ := last_hole_split E
      rw [hr,List.map_nil,List.append_nil] at hp
      have hLast := congrArg List.getLast? (he.trans hp)
      simp at hLast
    let E' : TupleContext A (h+1) := ⟨E.left,E.gaps,FreeMonoid.ofList E.right.toList.dropLast⟩
    refine ⟨E',?_⟩
    have hRightMap : E.right.toList.map (Token.letter : A→Token A (h+1))≠[] :=
      List.map_eq_nil_iff.not.mpr hRight
    have hCut := congrArg List.dropLast he
    simp only [List.dropLast_concat,contextTokens,List.dropLast_append_of_ne_nil hRightMap,
      ←List.map_dropLast] at hCut
    simpa only [contextTokens,E',FreeMonoid.toList_ofList,TupleContext.afterHole] using hCut

private theorem root_tape_singleton {X Y : N} (F : TreeFrame G X Y) (h : G.fan X=1) :
    (List.ofFn F.tape).flatten=F.tape (Fin.cast h.symm 0) := by
  have hL : List.ofFn F.tape=[F.tape (Fin.cast h.symm 0)] := by
    apply List.ext_getElem
    · simp [h]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_singleton]
      apply congrArg F.tape
      apply Fin.ext
      change i=0
      simp only [List.length_ofFn,h] at h₁
      omega
  simp [hL]

theorem root_context (good : G.Good) {X Y : N} (F : TreeFrame G X Y)
    (h : G.fan X=1) (a : A) :
    ∃ E : TupleContext A (G.fan Y),
      ∀ t : Tree G Y, E.fill t.eval=((F.plug t).eval (Fin.cast h.symm 0)).val := by
  have hO := frame_holes_in_order good F
  rw [root_tape_singleton F h] at hO
  obtain ⟨E,hE⟩ := context_of_separated (G.fan_pos Y) a _ hO (frame_tape_separated good F _)
  refine ⟨E,fun t => ?_⟩
  rw [←tokens_spell_fill,←hE,tape_spells]

end P13.MCFG.TreeFrame
