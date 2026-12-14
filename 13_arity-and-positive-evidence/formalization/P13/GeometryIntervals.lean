import P13.InternalClasses
import P13.MCFGOriginTape

/-! Exact half-open positions of a tuple occurrence. The positions
come from the symbolic tape of the actual derivation frame. Equality
of the filled word alone is not used to find an occurrence. -/
namespace P13.TupleContext
open P11.FixedTyping

variable {A : Type*} {d : ℕ}

def slotBlocks (E : TupleContext A d) (x : Tuple A d) : List (Word A) :=
  List.ofFn fun i => (x i).val*E.afterHole i

def slotOffset (E : TupleContext A d) (x : Tuple A d) (k : ℕ) : ℕ :=
  (E.left*((E.slotBlocks x).take k).prod).length

theorem slot_offset_succ (E : TupleContext A d) (x : Tuple A d) (i : Fin d) :
    E.slotOffset x (i.val+1)=E.slotOffset x i.val+(x i).val.length+(E.afterHole i).length := by
  have hi : i.val<(E.slotBlocks x).length := by simp [slotBlocks]
  unfold slotOffset
  rw [List.take_succ_eq_append_getElem hi,List.prod_append,List.prod_singleton]
  simp [slotBlocks,FreeMonoid.length_mul,Nat.add_assoc]

theorem slot_offset_mono (E : TupleContext A d) (x : Tuple A d) : Monotone (E.slotOffset x) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k<d
  · let i : Fin d := ⟨k,hk⟩
    have he := E.slot_offset_succ x i
    change E.slotOffset x (k+1)=E.slotOffset x k+_+_ at he
    omega
  · have hb : (E.slotBlocks x).length≤k := by simpa [slotBlocks] using Nat.le_of_not_gt hk
    simp [slotOffset,List.take_of_length_le hb,List.take_of_length_le (Nat.le_succ_of_le hb)]

theorem slot_exact_factor (E : TupleContext A d) (x : Tuple A d) (i : Fin d) :
    ∃ pre post : Word A, E.fill x=pre*(x i).val*post ∧ pre.length=E.slotOffset x i.val := by
  let bs := E.slotBlocks x
  have hi : i.val<bs.length := by simp [bs,slotBlocks]
  have he : bs[i.val]=(x i).val*E.afterHole i := by simp [bs,slotBlocks]
  have hs := (List.take_append_drop i.val bs).symm
  rw [List.drop_eq_getElem_cons hi,he] at hs
  refine ⟨E.left*(bs.take i.val).prod,E.afterHole i*(bs.drop (i.val+1)).prod*E.right,?_,rfl⟩
  change E.left*bs.prod*E.right=_
  conv_lhs => rw [hs]
  simp only [List.prod_append,List.prod_cons,mul_assoc]

theorem slot_position_exact (E : TupleContext A d) (x : Tuple A d) (i : Fin d) :
    let k := E.slotOffset x i.val
    let ℓ := (x i).val.length
    0<ℓ ∧ k+ℓ≤(E.fill x).length ∧
      ((E.fill x).toList.drop k).take ℓ=(x i).val.toList := by
  obtain ⟨pre,post,hFill,hK⟩ := E.slot_exact_factor x i
  refine ⟨Nat.pos_of_ne_zero (fun h => (x i).property (FreeMonoid.length_eq_zero.mp h)),?_,?_⟩
  · rw [←hK,hFill]
    simp [FreeMonoid.length_mul]
  · rw [←hK,hFill]
    simp only [FreeMonoid.toList_mul,List.append_assoc,FreeMonoid.length,List.drop_left,List.take_left]

theorem slots_strictly_separated (E : TupleContext A d) (x : Tuple A d) {i j : Fin d} (h : i.val<j.val) :
    E.slotOffset x i.val+(x i).val.length<E.slotOffset x j.val := by
  have hi : i.val<d-1 := by have := j.isLt; omega
  have hGap : 0<(E.afterHole i).length := by
    unfold afterHole
    rw [dif_pos hi]
    exact Nat.pos_of_ne_zero fun h => (E.gaps ⟨i.val,hi⟩).property (FreeMonoid.length_eq_zero.mp h)
  have hSucc := E.slot_offset_succ x i
  have hLe := E.slot_offset_mono x (Nat.succ_le_of_lt h)
  change E.slotOffset x (i.val+1)≤E.slotOffset x j.val at hLe
  omega

end P13.TupleContext

namespace P13.MCFG.Geometry
open P11.FixedTyping P13.Lower P13.TupleContext P13.Completion
variable {A N : Type*} {G : Grammar A N}

theorem frame_exact_tape (C : CountedMCFG A N) (hG : C.grammar.Good) {X : N}
    (F : TreeFrame C.grammar C.start X) (u : Tree C.grammar X) :
    ∃ E : TupleContext A (C.grammar.fan X),
      F.tape (Fin.cast C.rootFan.symm 0)=contextTokens E ∧
      ∀ v : Tree C.grammar X, E.fill v.eval=((F.plug v).eval (Fin.cast C.rootFan.symm 0)).val := by
  let t := F.plug u
  let i := Fin.cast C.rootFan.symm 0
  have hA : (t.eval i).val.toList≠[] := by
    intro hh
    exact (t.eval i).property ((FreeMonoid.ofList_toList _).symm.trans (congrArg FreeMonoid.ofList hh))
  obtain ⟨a,l,_⟩ := List.exists_cons_of_ne_nil hA
  have hOnly : List.ofFn F.tape=[F.tape i] := by
    apply List.ext_getElem
    · simp [C.rootFan]
    · intro j hj h'
      simp only [List.getElem_ofFn,List.getElem_singleton]
      apply congrArg F.tape
      apply Fin.ext
      change j=0
      simp only [List.length_ofFn,C.rootFan] at hj
      omega
  have hO := TreeFrame.frame_holes_in_order hG F
  rw [hOnly,List.flatten_singleton] at hO
  obtain ⟨E,hE⟩ := TreeFrame.context_of_separated (C.grammar.fan_pos X) a (F.tape i) hO
    (TreeFrame.frame_tape_separated hG F i)
  exact ⟨E,hE,fun v => by rw [←tokens_spell_fill,←hE,TreeFrame.tape_spells]⟩

/-- Path of the open node in the frame, using actual child indices. -/
def address : {X Y : N}→TreeFrame G X Y→List ℕ
  | _,_,.hole _ => []
  | _,_,.node _ _ _ i F => i.val::address F

theorem locate_address {X : N} {t : Tree G X} {p : List ℕ} (h : t.ValidAddress p) :
    ∃ (Y : N) (F : TreeFrame G X Y) (u : Tree G Y), F.plug u=t ∧ address F=p := by
  induction h with
  | root t => exact ⟨_,.hole _,t,rfl,rfl⟩
  | @child X r hr kids i p hp ih =>
    obtain ⟨Y,F,u,hPlug,hAddr⟩ := ih
    refine ⟨Y,.node r hr kids i F,u,?_,by simp [address,hAddr]⟩
    simp only [TreeFrame.plug,hPlug,Function.update_eq_self]

theorem frame_intervals (C : CountedMCFG A N) (hG : C.grammar.Good) {X : N}
    (F : TreeFrame C.grammar C.start X) (u : Tree C.grammar X) :
    let word := ((F.plug u).eval (Fin.cast C.rootFan.symm 0)).val
    ∃ E : TupleContext A (C.grammar.fan X),
      F.tape (Fin.cast C.rootFan.symm 0)=contextTokens E ∧ E.fill u.eval=word ∧
      (∀ i : Fin (C.grammar.fan X), let p := E.slotOffset u.eval i.val; let l := (u.eval i).val.length
        0<l ∧ p+l≤word.length ∧ (word.toList.drop p).take l=(u.eval i).val.toList) ∧
      ∀ i j : Fin (C.grammar.fan X), i.val<j.val →
        E.slotOffset u.eval i.val+(u.eval i).val.length<E.slotOffset u.eval j.val := by
  obtain ⟨E,hTape,hFill⟩ := frame_exact_tape C hG F u
  have he := hFill u
  refine ⟨E,hTape,he,?_,fun _ _ h => E.slots_strictly_separated u.eval h⟩
  intro i
  rw [←he]
  exact E.slot_position_exact u.eval i

theorem addressed_node_intervals (C : CountedMCFG A N) (hG : C.grammar.Good)
    (t : Tree C.grammar C.start) (p : List ℕ) (hAddr : t.ValidAddress p) :
    let word := (t.eval (Fin.cast C.rootFan.symm 0)).val
    ∃ (X : N) (F : TreeFrame C.grammar C.start X) (u : Tree C.grammar X)
        (E : TupleContext A (C.grammar.fan X)),
      F.plug u=t ∧ address F=p ∧ F.tape (Fin.cast C.rootFan.symm 0)=contextTokens E ∧
      E.fill u.eval=word ∧
      (∀ i : Fin (C.grammar.fan X), let j := E.slotOffset u.eval i.val; let l := (u.eval i).val.length
        0<l ∧ j+l≤word.length ∧ (word.toList.drop j).take l=(u.eval i).val.toList) ∧
      ∀ i j : Fin (C.grammar.fan X), i.val<j.val →
        E.slotOffset u.eval i.val+(u.eval i).val.length<E.slotOffset u.eval j.val := by
  obtain ⟨X,F,u,hPlug,hPath⟩ := locate_address hAddr
  obtain ⟨E,hTape,hFill,hPlaces,hGap⟩ := frame_intervals C hG F u
  rw [hPlug] at hFill hPlaces
  exact ⟨X,F,u,E,hPlug,hPath,hTape,hFill,hPlaces,hGap⟩

end P13.MCFG.Geometry
