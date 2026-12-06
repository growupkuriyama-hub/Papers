import P10.BitTrie
import Mathlib.Data.Nat.Bitwise

namespace P10.Reconstruction

def wordBits (w x : Nat) : List Bool := List.ofFn (fun i : Fin w => x.testBit i.val)

@[simp] theorem wordBits_length (w x : Nat) : (wordBits w x).length = w := List.length_ofFn

theorem wordBits_inj {w x y : Nat} (hx : x<2^w) (hy : y<2^w)
    (h : wordBits w x = wordBits w y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have h' := congrArg (fun l : List Bool => l[i]?) h
    simpa [wordBits,List.getElem?_ofFn,hi] using h'
  · have hp : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

def packWords (w : Nat) (xs : List Nat) : List Bool := xs.flatMap (wordBits w)

@[simp] theorem packWords_length (w : Nat) (xs : List Nat) :
    (packWords w xs).length = xs.length*w := by
  induction xs <;> simp [packWords,Nat.add_mul,Nat.succ_mul,Nat.add_comm, *]

theorem packWords_inj {w : Nat} (hw : 0 < w) {xs ys : List Nat}
    (hx : ∀ x ∈ xs, x < 2^w) (hy : ∀ y ∈ ys, y < 2^w)
    (h : packWords w xs = packWords w ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h' := congrArg List.length h
      simp [packWords_length] at h'
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h' := congrArg List.length h
      simp [packWords_length] at h'
      omega
    | cons y ys =>
      change wordBits w x ++ packWords w xs = wordBits w y ++ packWords w ys at h
      have hh := congrArg (List.take w) h
      rw [List.take_left' (wordBits_length w x),List.take_left' (wordBits_length w y)] at hh
      have he : x=y := wordBits_inj (hx x List.mem_cons_self) (hy y List.mem_cons_self) hh
      subst y
      exact congrArg (List.cons x) (ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))
        (fun u hu => hy u (List.mem_cons_of_mem _ hu)) (List.append_cancel_left h))

def keyWordWidth (limit : Nat) : Nat := (limit+1).log2+1

theorem fits_keyWordWidth {limit v : Nat} (hv : v ≤ limit) : v < 2^keyWordWidth limit :=
  (Nat.lt_succ_of_le hv).trans ((Nat.log2_lt (Nat.succ_ne_zero limit)).mp (Nat.lt_succ_self _))

def subtreeWords {S : Signature.{0}} (label : S.Symbol → Nat) (id : Term S → Nat) :
    Term S → List Nat
  | .node f cs => label f :: List.ofFn (id ∘ cs)

theorem subtreeWords_injective {S : Signature.{0}} {label : S.Symbol → Nat} {id : Term S → Nat}
    (hLabel : Function.Injective label) (hid : Function.Injective id) :
    Function.Injective (subtreeWords label id) := by
  intro t u he
  cases t with
  | node f cs =>
    cases u with
    | node g ds =>
      have hh := List.cons.inj he
      have hf : f=g := hLabel hh.1
      subst g
      exact congrArg (Term.node f) (funext fun i => hid (congrFun (List.ofFn_injective hh.2) i))

def contextWords {S : Signature.{0}} (label : S.Symbol → Nat) (id : Term S → Nat)
    (parent : Nat) (f : S.Symbol) (j : Fin (S.arity f))
    (side : (i : Fin (S.arity f)) → i ≠ j → Term S) : List Nat :=
  parent :: label f :: j.val :: List.ofFn (fun i => if h : i ≠ j then id (side i h) else 0)

@[simp] theorem contextWords_length {S : Signature.{0}} (label : S.Symbol → Nat) (id : Term S → Nat)
    (p : Nat) (f : S.Symbol) (i : Fin (S.arity f))
    (v : (k : Fin (S.arity f)) → k ≠ i → Term S) :
    (contextWords label id p f i v).length = S.arity f+3 := by
  simp [contextWords,Nat.add_assoc]

theorem contextWords_eq_key {S : Signature.{0}} {label : S.Symbol → Nat} (hl : Function.Injective label)
    (id : Term S → Nat) (p q : Nat) (f g : S.Symbol)
    (i : Fin (S.arity f)) (j : Fin (S.arity g))
    (v : (k : Fin (S.arity f)) → k ≠ i → Term S)
    (w : (k : Fin (S.arity g)) → k ≠ j → Term S) :
    contextWords label id p f i v = contextWords label id q g j w ↔
      (p,contextFrame id f i v) = (q,contextFrame id g j w) := by
  constructor
  · intro h
    have hs := List.cons.inj h
    have hf : f=g := hl (List.cons.inj hs.2).1
    subst g
    have hi : i=j := Fin.ext (List.cons.inj (List.cons.inj hs.2).2).1
    subst j
    have he := congrFun (List.ofFn_injective (List.cons.inj (List.cons.inj hs.2).2).2)
    refine Prod.ext hs.1 ?_
    have hu : (fun k : {k // k ≠ i} => id (v k.val k.property)) =
        (fun k : {k // k ≠ i} => id (w k.val k.property)) := by
      funext k
      simpa only [dif_pos k.property] using he k.val
    exact congrArg (ContextFrame.mk f i) hu
  · intro h
    have hp : p=q := congrArg Prod.fst h
    have hh := congrArg Prod.snd h
    have hf : f=g := congrArg ContextFrame.symbol hh
    subst q g
    have hi : i=j := by injection hh with _ hi
    subst j
    have hv : (contextFrame id f i v).siblings = (contextFrame id f i w).siblings := by
      injection hh with _ _ hv
    unfold contextWords
    congr 3
    apply congrArg List.ofFn
    funext k
    by_cases hk : k ≠ i
    · simp only [dif_pos hk]
      exact congrFun hv ⟨k,hk⟩
    · simp [hk]

end P10.Reconstruction
