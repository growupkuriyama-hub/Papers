import P11.LowerLogicalExchange

/-! Split a literal factor into both boundary fragments and the
complete codewords between them. The left boundary is represented
by its first included position, the right boundary by its last
included position. A right endpoint on a block boundary is thus
represented by the full preceding block, not by a missing block. -/
namespace P11.FixedTyping.LowerPhysicalCuts
open FreeMonoid LowerCodeWords LowerEncodedMarkers LowerTokenRecovery LowerSourceParser
variable {A : Type*}

structure Layout (k : ℕ) (w : List Letter) (p q : ℕ) where
  pre : List Letter
  left : Letter
  mid : List Letter
  right : Letter
  post : List Letter
  α : ℕ
  β : ℕ
  eq_source : w = pre ++ left :: mid ++ right :: post
  eq_left : p = pre.length*k+α
  eq_right : q = (pre.length+1+mid.length)*k+β
  left_lt : α < k
  right_pos : 0 < β
  right_le : β ≤ k

private theorem splitIndex (w : List Letter) {j : ℕ} (h : j < w.length) :
    ∃ pre x post, w = pre ++ x::post ∧ pre.length = j := by
  refine ⟨w.take j, w[j], w.drop (j+1), ?_, ?_⟩
  · rw [List.getElem_cons_drop h, List.take_append_drop]
  · rw [List.length_take, min_eq_left h.le]

theorem layout_of_two_tokens {k o p q : ℕ} {w : List Letter} (ho : o < k)
    (hb : q ≤ w.length*k)
    (htwo : ∃ j, p ≤ j*k+o ∧ (j+1)*k+o < q) :
    Nonempty (Layout k w p q) := by
  have hk : 0 < k := by omega
  obtain ⟨j,hp,hq⟩ := htwo
  have hq0 : 0 < q := by omega
  let i := p/k
  let l := (q-1)/k
  have hi : i ≤ j := Nat.lt_succ_iff.mp
    ((Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.succ_mul]; omega))
  have hj : j+1 ≤ l := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hl : l < w.length := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have hi' : i < w.length := by omega
  obtain ⟨L,x,R,hew,hL⟩ := splitIndex w hi'
  have hRl : l-(i+1) < R.length := by
    have hlen := congrArg List.length hew
    simp [hL] at hlen
    omega
  obtain ⟨M,y,S,her,hM⟩ := splitIndex R hRl
  have hli : L.length+1+M.length = l := by rw [hL,hM]; omega
  have hleft := Nat.div_add_mod p k
  have hright := Nat.div_add_mod (q-1) k
  have hα := Nat.mod_lt p hk
  have hβ := Nat.mod_lt (q-1) hk
  refine ⟨⟨L,x,M,y,S,p%k,(q-1)%k+1,?_,?_,?_,hα,by omega,by omega⟩⟩
  · simp [hew,her,List.append_assoc]
  · rw [hL, Nat.mul_comm]
    exact hleft.symm
  · rw [hli, Nat.mul_comm l k]
    change q = k*((q-1)/k)+((q-1)%k+1)
    omega

namespace Layout
variable {k p q : ℕ} {w : List Letter} (L : Layout k w p q)

theorem left_residue : p % k = L.α := by
  calc
    _ = (L.pre.length*k+L.α)%k := congrArg (·%k) L.eq_left
    _ = _ := by rw [Nat.mul_comm L.pre.length k, Nat.mul_add_mod, Nat.mod_eq_of_lt L.left_lt]

theorem right_residue : q % k = L.β % k := by
  calc
    _ = ((L.pre.length+1+L.mid.length)*k+L.β)%k := congrArg (·%k) L.eq_right
    _ = _ := by rw [Nat.mul_comm, Nat.mul_add_mod]

theorem right_phase_eq {p' q' : ℕ} {w' : List Letter} (R : Layout k w' p' q')
    (h : q % k = q' % k) : L.β = R.β := by
  rw [L.right_residue,R.right_residue] at h
  have hk := L.right_pos.trans_le L.right_le
  rcases eq_or_lt_of_le L.right_le with hL | hL <;>
    rcases eq_or_lt_of_le R.right_le with hR | hR
  · omega
  · rw [hL, Nat.mod_self, Nat.mod_eq_of_lt hR] at h
    have := R.right_pos
    omega
  · rw [Nat.mod_eq_of_lt hL, hR, Nat.mod_self] at h
    have := L.right_pos
    omega
  · rwa [Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hR] at h

def takeWord (u : FreeMonoid A) (i : ℕ) : FreeMonoid A := ofList (u.toList.take i)
def dropWord (u : FreeMonoid A) (i : ℕ) : FreeMonoid A := ofList (u.toList.drop i)

@[simp] theorem take_drop_word (u : FreeMonoid A) (i : ℕ) :
    takeWord u i * dropWord u i = u :=
  FreeMonoid.toList.injective (List.take_append_drop _ _)

@[simp] theorem takeWord_length (u : FreeMonoid A) (i : ℕ) :
    (takeWord u i).length = min i u.length := List.length_take

@[simp] theorem dropWord_length (u : FreeMonoid A) (i : ℕ) :
    (dropWord u i).length = u.length-i := List.length_drop

def literalPre (a b xi : FreeMonoid A) (L : Layout k w p q) : FreeMonoid A :=
  encode a b xi L.pre * takeWord (code a b xi L.left) L.α
def literalMid (a b xi : FreeMonoid A) (L : Layout k w p q) : FreeMonoid A :=
  dropWord (code a b xi L.left) L.α * encode a b xi L.mid *
    takeWord (code a b xi L.right) L.β
def literalPost (a b xi : FreeMonoid A) (L : Layout k w p q) : FreeMonoid A :=
  dropWord (code a b xi L.right) L.β * encode a b xi L.post

theorem literalPre_len {a b xi : FreeMonoid A} (hh : a.length = b.length)
    (hk : k = width a xi) : (L.literalPre a b xi).length = p := by
  have hm : L.α ≤ width a xi := L.left_lt.le.trans_eq hk
  simp [literalPre, encode_length hh, code_length hh, length_mul, min_eq_left hm,
    L.eq_left, hk]

theorem literalMid_len {a b xi : FreeMonoid A} (hh : a.length = b.length)
    (hk : k = width a xi) : (L.literalMid a b xi).length = q-p := by
  have hm : L.β ≤ width a xi := L.right_le.trans_eq hk
  have hα : L.α ≤ k := L.left_lt.le
  simp only [literalMid, encode_length hh, code_length hh, length_mul, min_eq_left hm,
    takeWord_length, dropWord_length, L.eq_right, L.eq_left, ← hk]
  simp only [Nat.add_mul, Nat.one_mul] at *
  omega

theorem split {a b xi : FreeMonoid A} :
    encode a b xi w = L.literalPre a b xi * L.literalMid a b xi * L.literalPost a b xi := by
  conv_lhs => rw [L.eq_source]
  simp only [literalPre, literalMid, literalPost, encode_append, encode]
  conv_lhs =>
    rw [← take_drop_word (code a b xi L.left) L.α, ← take_drop_word (code a b xi L.right) L.β]
  simp only [mul_assoc]

def sliceWord (u : FreeMonoid A) (p e : ℕ) : FreeMonoid A :=
  takeWord (dropWord u p) e

theorem takeWord_prod (x y : FreeMonoid A) : takeWord (x*y) x.length = x :=
  FreeMonoid.toList.injective List.take_left
theorem dropWord_prod (x y : FreeMonoid A) : dropWord (x*y) x.length = y :=
  FreeMonoid.toList.injective List.drop_left

theorem split_prefix {a b xi : FreeMonoid A} (h : a.length = b.length)
    (hk : k = width a xi) :
    takeWord (encode a b xi w) p = L.literalPre a b xi := by
  let P := L.literalPre a b xi
  let Q := L.literalMid a b xi * L.literalPost a b xi
  have hh : encode a b xi w = P*Q := (L.split).trans (mul_assoc _ _ _)
  have hp : P.length = p := L.literalPre_len h hk
  change takeWord (encode a b xi w) p = P
  rw [hh, ← hp, takeWord_prod]

theorem split_suffix {a b xi : FreeMonoid A} (h : a.length = b.length)
    (hk : k = width a xi) :
    dropWord (encode a b xi w) q = L.literalPost a b xi := by
  let P := L.literalPre a b xi * L.literalMid a b xi
  let Q := L.literalPost a b xi
  have henc : encode a b xi w = P*Q := L.split
  have hpq : p ≤ q := by
    have h₁ := L.eq_left
    have h₂ := L.eq_right
    have h₃ := L.left_lt
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h₂
    omega
  have hh : P.length = q := by
    dsimp [P]
    rw [length_mul, L.literalPre_len h hk, L.literalMid_len h hk, Nat.add_sub_of_le hpq]
  change dropWord (encode a b xi w) q = Q
  rw [henc, ← hh, dropWord_prod]

theorem split_middle {a b xi : FreeMonoid A} (h : a.length = b.length)
    (hk : k = width a xi) :
    sliceWord (encode a b xi w) p (q-p) = L.literalMid a b xi := by
  let P := L.literalPre a b xi
  let M := L.literalMid a b xi
  let Q := L.literalPost a b xi
  have henc : encode a b xi w = P*(M*Q) := (L.split).trans (mul_assoc _ _ _)
  have hp : P.length = p := L.literalPre_len h hk
  have hm : M.length = q-p := L.literalMid_len h hk
  change takeWord (dropWord (encode a b xi w) p) (q-p) = M
  rw [henc, ← hm, ← hp, dropWord_prod, takeWord_prod]

private theorem prefix_of_eq_prod {x y a b : FreeMonoid A}
    (h : x.length = y.length) (he : x*a = y*b) : x = y := by
  have htake : takeWord (x*a) x.length = takeWord (y*b) x.length :=
    congrArg (fun w => takeWord w x.length) he
  rwa [takeWord_prod, h, takeWord_prod] at htake

private theorem suffix_of_eq_prod {x y a b : FreeMonoid A}
    (h : a.length = b.length) (he : x*a = y*b) : a = b := by
  have hh := congrArg FreeMonoid.length he
  rw [length_mul, length_mul, ← h] at hh
  have ht : x.length = y.length := Nat.add_right_cancel hh
  have hdrop : dropWord (x*a) x.length = dropWord (y*b) x.length :=
    congrArg (fun w => dropWord w x.length) he
  rwa [dropWord_prod, ht, dropWord_prod] at hdrop

/-- The raw splice is a codeword concatenation. Ownership decisions
use the token cut: the prefix owns the boundary letter exactly when
its cut is strictly past the token. No divisibility or single-case
assumption is imposed on either literal cut. -/
theorem glue {a b xi : FreeMonoid A} (hh : a.length = b.length) (hne : a ≠ b)
    {u v w : List Letter} {p q q' s t : ℕ}
    (U : Layout (width a xi) u p q) (V : Layout (width a xi) v p q')
    (W : Layout (width a xi) w s t)
    (hα : U.α = V.α) (hα' : U.α = W.α) (hβ : U.β = V.β) (hβ' : U.β = W.β)
    (hpre : U.literalPre a b xi = V.literalPre a b xi)
    (hpost : U.literalPost a b xi = V.literalPost a b xi)
    (hmid : U.literalMid a b xi = W.literalMid a b xi) :
    ∃ w', encode a b xi w' = W.literalPre a b xi * V.literalMid a b xi * W.literalPost a b xi := by
  let o := offset a xi
  let C := code a b xi
  have hLpre : takeWord (C U.left) U.α = takeWord (C V.left) V.α := by
    apply suffix_of_eq_prod _ hpre
    simp only [takeWord_length, C, code_length hh, hα]
  have hLpost : dropWord (C U.left) U.α = dropWord (C W.left) W.α := by
    unfold literalMid at hmid
    rw [mul_assoc, mul_assoc] at hmid
    apply prefix_of_eq_prod _ hmid
    simp only [dropWord_length, C, code_length hh, hα']
  have hRpre : takeWord (C U.right) U.β = takeWord (C W.right) W.β := by
    apply suffix_of_eq_prod _ hmid
    simp only [takeWord_length, C, code_length hh, hβ']
  have hRpost : dropWord (C U.right) U.β = dropWord (C V.right) V.β := by
    apply prefix_of_eq_prod _ hpost
    simp only [dropWord_length, C, code_length hh, hβ]
  have gl : ∃ x, takeWord (C W.left) W.α * dropWord (C V.left) V.α = C x := by
    by_cases hown : o < U.α
    · have e : U.left = V.left := prefix_recovers_token hh hne hown.le
        (by simpa only [takeWord, toList_ofList, ← hα, C] using congrArg FreeMonoid.toList hLpre)
      refine ⟨W.left, ?_⟩
      rw [← e, ← hα, hLpost, take_drop_word]
    · have e : U.left = W.left := suffix_recovers_token hh hne (Nat.le_of_not_gt hown)
        (by simpa only [dropWord, toList_ofList, ← hα', C] using congrArg FreeMonoid.toList hLpost)
      refine ⟨V.left, ?_⟩
      rw [← e, ← hα', hLpre, take_drop_word]
  have gr : ∃ y, takeWord (C V.right) V.β * dropWord (C W.right) W.β = C y := by
    by_cases hown : o < U.β
    · have e : U.right = W.right := prefix_recovers_token hh hne hown.le
        (by simpa only [takeWord, toList_ofList, ← hβ', C] using congrArg FreeMonoid.toList hRpre)
      refine ⟨V.right, ?_⟩
      rw [← e, ← hβ', hRpost, take_drop_word]
    · have e : U.right = V.right := suffix_recovers_token hh hne (Nat.le_of_not_gt hown)
        (by simpa only [dropWord, toList_ofList, ← hβ, C] using congrArg FreeMonoid.toList hRpost)
      refine ⟨W.right, ?_⟩
      rw [← e, ← hβ, hRpre, take_drop_word]
  obtain ⟨x,hx⟩ := gl
  obtain ⟨y,hy⟩ := gr
  refine ⟨W.pre ++ x :: V.mid ++ y :: W.post, ?_⟩
  simp only [literalPre, literalMid, literalPost, encode_append, encode]
  conv_lhs => rw [show code a b xi x = C x from rfl, show code a b xi y = C y from rfl, ← hx, ← hy]
  simp only [C, mul_assoc]

end Layout
end P11.FixedTyping.LowerPhysicalCuts
