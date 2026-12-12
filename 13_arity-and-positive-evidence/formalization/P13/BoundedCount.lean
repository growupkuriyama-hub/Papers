import P13.BoundedShape
import P11.LowerCodeWords
import Mathlib.Data.Set.Card
import Mathlib.Data.List.OfFn

/-! A finite counting proof for the bounded codomain, independent of
any claim about the complexity of finding a representative. -/
namespace P13

open Scan
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A : Type*}

abbrev ShortWord (A : Type*) (c : ℕ) := {w : Word A // w.length≤c}

private def pack {c : ℕ} (x : ShortWord A c) (i : Fin c) : Option A :=
  x.val.toList[i.val]?

private theorem pack_injective (c : ℕ) : Function.Injective (pack (A:=A) (c:=c)) := by
  intro x y he
  apply Subtype.ext
  apply FreeMonoid.toList.injective
  apply List.ext_getElem?
  intro i
  by_cases hi : i<c
  · exact congrFun he ⟨i,hi⟩
  · have hx : x.val.toList.length ≤ i := x.property.trans (Nat.le_of_not_gt hi)
    have hy : y.val.toList.length ≤ i := y.property.trans (Nat.le_of_not_gt hi)
    rw [List.getElem?_eq_none hx,List.getElem?_eq_none hy]

instance [Finite A] (c : ℕ) : Finite (ShortWord A c) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  exact Finite.of_injective _ (pack_injective (A:=A) c)

private theorem piece_length_le {ps : List (Piece A)} {p : Piece A} (h : p ∈ ps) :
    (p.1^p.2).length ≤ (product ps).length := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    change _≤(q.1^q.2 * product ps).length
    rw [FreeMonoid.length_mul]
    rcases List.mem_cons.mp h with rfl | hh
    · exact Nat.le_add_right _ _
    · exact (ih hh).trans (Nat.le_add_left _ _)

private abbrev Digit (A : Type*) (c n : ℕ) := ShortWord A c × Fin (n+1)

private def decoded {c n : ℕ} (a : Digit A c n) : Word A := a.1.val^a.2.val

private theorem digits_for_pieces (ps : List (Piece A)) {c n : ℕ}
    (hs : ∀ p ∈ ps, p.1.length≤c) (hn : ∀ p ∈ ps, (p.1^p.2).length≤n) :
    ∃ q : List (Digit A c n), q.length=ps.length ∧ (q.map decoded).prod=product ps := by
  induction ps with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨q,hl,he⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    have hS := hs p (List.mem_cons_self)
    by_cases hp : p.1=1
    · let d : Digit A c n := (⟨p.1,hS⟩,⟨0,by omega⟩)
      refine ⟨d::q,by simp [hl],?_⟩
      change decoded d*(q.map decoded).prod=p.1^p.2*product ps
      rw [he]
      simp [decoded,d,hp]
    · have hP : 1≤p.1.length := Nat.pos_of_ne_zero (fun h => hp (FreeMonoid.length_eq_zero.mp h))
      have hb := hn p (List.mem_cons_self)
      rw [len_pow] at hb
      have hp' : p.2 ≤ p.1.length*p.2 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right p.2 hP
      have hb' := hp'.trans hb
      let d : Digit A c n := (⟨p.1,hS⟩,⟨p.2,by omega⟩)
      refine ⟨d::q,by simp [hl],?_⟩
      change p.1^p.2*(q.map decoded).prod=p.1^p.2*product ps
      rw [he]

private def neutral (c n : ℕ) : Digit A c n := (⟨1,by simp⟩,⟨0,by omega⟩)

private def emit {c n b : ℕ} (x : Fin b → Digit A c n) : Word A :=
  ((List.ofFn x).map decoded).prod

private theorem representation {c n b : ℕ} {w : Word A}
    (h : BoundedShape c b w) (hw : w.length≤n) :
    ∃ f : Fin b → Digit A c n, emit f=w := by
  obtain ⟨ps,hb,hs,he⟩ := h
  have hpieces : ∀ p ∈ ps, (p.1^p.2).length≤n := by
    intro p hp
    exact (piece_length_le hp).trans (by rwa [he])
  obtain ⟨q,hl,hq⟩ := digits_for_pieces ps hs hpieces
  let qs := q++List.replicate (b-q.length) (neutral c n : Digit A c n)
  have hqLen : qs.length=b := by
    simp only [qs,List.length_append,List.length_replicate]
    omega
  let f (i : Fin b) : Digit A c n := qs[i.val]'(by rw [hqLen]; exact i.isLt)
  have hf : List.ofFn f=qs := by
    apply List.ext_getElem (by rw [List.length_ofFn,hqLen])
    intro i hi _
    simp only [f,List.getElem_ofFn]
  have hOne : ∀ j, (((List.replicate j) (neutral c n : Digit A c n)).map decoded).prod=1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [List.replicate_succ,List.map_cons,List.prod_cons,ih]
      rfl
  refine ⟨f,?_⟩
  rw [emit,hf]
  simp only [qs,List.map_append,List.prod_append,hOne,mul_one,hq,he]

/-- For fixed c and b the number of words of length at most n in the
bounded shape is at most K*(n+1)^b. The constant depends only on the
finite alphabet and the two fixed bounds. -/
private theorem bounded_shape_card [Fintype A] (c b n : ℕ) :
    letI : Fintype (ShortWord A c) := Fintype.ofFinite _
    ({w : Word A | w.length≤n ∧ BoundedShape c b w}).ncard ≤
      Fintype.card (ShortWord A c)^b*(n+1)^b := by
  classical
  letI : Fintype (ShortWord A c) := Fintype.ofFinite _
  let C := {w : Word A | w.length≤n ∧ BoundedShape c b w}
  let U : Set (Fin b → Digit A c n) := Set.univ
  have hU : U.Finite := Set.toFinite U
  have hs : C ⊆ emit '' U := by
    intro w hw
    obtain ⟨f,hf⟩ := representation hw.2 hw.1
    exact ⟨f,Set.mem_univ _,hf⟩
  calc
    _ ≤ (emit '' U).ncard := Set.ncard_le_ncard hs (hU.image _)
    _ ≤ U.ncard := Set.ncard_image_le hU
    _ = _ := by simp [U,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,mul_pow]

/-- A computable constant for the number of states used by finite-fuel
normalization: a short base is encoded by its c padded letters. -/
theorem bounded_shape_explicit [Fintype A] (c b n : ℕ) :
    ({w : Word A | w.length≤n ∧ BoundedShape c b w}).ncard ≤
      ((Fintype.card A+1)^c)^b*(n+1)^b := by
  classical
  letI : Fintype (ShortWord A c) := Fintype.ofFinite _
  have hc : Fintype.card (ShortWord A c) ≤ (Fintype.card A+1)^c := by
    have hh := Fintype.card_le_of_injective _ (pack_injective (A:=A) c)
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using hh
  exact (bounded_shape_card (A:=A) c b n).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))

theorem bounded_shape_polynomial [Finite A] (c b : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, ({w : Word A | w.length≤n ∧ BoundedShape c b w}).ncard ≤ K*(n+1)^b := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  exact ⟨((Fintype.card A+1)^c)^b, bounded_shape_explicit c b⟩

end P13
