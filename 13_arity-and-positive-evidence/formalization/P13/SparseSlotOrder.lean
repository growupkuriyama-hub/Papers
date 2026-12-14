import P13.SparseSlotLinearity
import P13.MCFGPureUnary

/-! The new rule does not reorder existing components. For a fresh
child the sole component occurs at its unique tagged position. -/
namespace P13.MCFG.LiteralBlocks

variable {A : Type*} {r k : ℕ} {ar : Fin r→ℕ}

theorem old_child_eq_iff (v : Var ar) (i : Fin r) :
    (oldSlot k v).1=Fin.castAdd k i ↔ v.1=i := by
  constructor
  · intro h
    exact Fin.ext (congrArg (fun x : Fin (r+k) => x.val) h)
  · intro h
    exact congrArg (Fin.castAdd k) h

theorem fresh_child_eq_iff (ar : Fin r→ℕ) (a b : Fin k) :
    (freshSlot ar a).1=Fin.natAdd r b ↔ a=b := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change r+a.val=r+b.val at he
    exact Fin.ext (Nat.add_left_cancel he)
  · rintro rfl
    rfl

theorem expandTag_old_filter (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z) (i : Fin r) :
    (readVars (expandTag (A:=A) k ts h)).filter (fun v => decide (v.1=Fin.castAdd k i)) =
      ((taggedVars ts).filter (fun v => decide (v.1=i))).map (oldSlot k) := by
  induction ts with
  | nil => rfl
  | cons z ts ih =>
    have hTail : ∀ a∈ts,fitsTag k a := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hZ := h z (List.mem_cons_self ..)
    cases z with
    | inl j =>
      let v := freshSlot ar (⟨j,hZ⟩ : Fin k)
      have hv : v.1≠Fin.castAdd k i := by
        intro he
        have h' := congrArg Fin.val he
        change r+j=i.val at h'
        have hi := i.isLt
        omega
      change (v::readVars (expandTag (A:=A) k ts hTail)).filter _=
        ((taggedVars ts).filter _).map (oldSlot k)
      simpa only [List.filter_cons,decide_eq_false hv,Bool.false_eq_true,if_false] using ih hTail
    | inr v =>
      change (oldSlot k v::readVars (expandTag (A:=A) k ts hTail)).filter _=
        ((v::taggedVars ts).filter _).map (oldSlot k)
      by_cases he : v.1=i
      · have hh := (old_child_eq_iff (k:=k) v i).mpr he
        simp only [List.filter_cons,decide_eq_true he,decide_eq_true hh,if_true,List.map_cons,ih hTail]
      · have hh := (old_child_eq_iff (k:=k) v i).not.mpr he
        simp only [List.filter_cons,decide_eq_false he,decide_eq_false hh,Bool.false_eq_true,if_false,ih hTail]

private theorem only_one {B : Type*} {l : List B} {v : B}
    (hn : l.Nodup) (hm : v∈l) (hall : ∀ w∈l,w=v) : l=[v] := by
  cases l with
  | nil => contradiction
  | cons z l =>
    have he := hall z (List.mem_cons_self ..)
    subst z
    cases l with
    | nil => rfl
    | cons y l =>
      have he := hall y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      subst y
      exact ((List.nodup_cons.mp hn).1 (List.mem_cons_self ..)).elim

theorem filter_fresh_index (i : Fin k) :
    (List.ofFn (freshSlot ar (k:=k))).filter (fun v => decide (v.1=Fin.natAdd r i)) =
      [freshSlot ar i] := by
  apply only_one
  · exact (List.nodup_ofFn_ofInjective freshSlot_injective).filter _
  · exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true rfl⟩
  · intro w hw
    obtain ⟨hMem,hEq⟩ := List.mem_filter.mp hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hMem
    rw [(fresh_child_eq_iff ar j i).mp (of_decide_eq_true hEq)]

theorem expandTag_fresh_filter (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z)
    (hOld : (taggedVars ts).Perm (enumerate ar)) (hFresh : blockIds ts=List.range' 0 k) (i : Fin k) :
    (readVars (expandTag (A:=A) k ts h)).filter (fun v => decide (v.1=Fin.natAdd r i)) =
      [freshSlot ar i] := by
  let filter := fun v : Var (augmented ar k) => decide (v.1=Fin.natAdd r i)
  have he := (expandTag_linear (A:=A) ts h hOld hFresh).filter filter
  have hOldNone : ((enumerate ar).map (oldSlot k)).filter filter=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hM,hE⟩ := List.mem_filter.mp hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hM
    exact old_fresh_children_ne v i (of_decide_eq_true hE)
  rw [enumerate_augmented,List.filter_append,hOldNone,List.nil_append] at he
  change List.Perm _ ((List.ofFn (freshSlot ar (k:=k))).filter (fun v => decide (v.1=Fin.natAdd r i))) at he
  rw [filter_fresh_index] at he
  exact he.eq_singleton

theorem expandTag_ordered_list (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z)
    (hOld : (taggedVars ts).Perm (enumerate ar)) (hFresh : blockIds ts=List.range' 0 k)
    (hOrder : ∀ i : Fin r,
      (taggedVars ts).filter (fun v => decide (v.1=i))=List.ofFn (fun j : Fin (ar i) => (⟨i,j⟩ : Var ar)))
    (i : Fin (r+k)) :
    (readVars (expandTag (A:=A) k ts h)).filter (fun v => decide (v.1=i))=
      List.ofFn (fun j : Fin (augmented ar k i) => (⟨i,j⟩ : Var (augmented ar k))) := by
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [expandTag_old_filter,hOrder]
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_map]
      rfl
  · intro i
    rw [expandTag_fresh_filter _ _ hOld hFresh]
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_singleton]
      have hj : j=0 := by simpa only [List.length_singleton,Nat.lt_one_iff] using h₁
      subst j
      rfl

end P13.MCFG.LiteralBlocks
