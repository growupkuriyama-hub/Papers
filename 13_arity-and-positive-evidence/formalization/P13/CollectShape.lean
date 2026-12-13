import P13.CollectScan
import P13.BoundedRegular

/-! Exact number of factors for the two-occurrence collecting scan. -/
namespace P13.Collect

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

/-- Distinct keys are indexed by their vectors of letters, not by the
possibly much longer words that they render. -/
theorem keys_card [Fintype A] (s : PosWord A →ₙ* S) {c : ℕ} {es : List (Entry A)}
    (hI : Invariant s c es) : es.length ≤ Fintype.card A^c := by
  have hl (i : Fin es.length) : ((es.get i).key.toList).length = c :=
    (hI.2 _ (List.get_mem _ _)).1
  let f (i : Fin es.length) (j : Fin c) : A :=
    ((es.get i).key.toList).get (Fin.cast (hl i).symm j)
  have hInj : Function.Injective f := by
    intro i j h
    have he : (es.get i).key = (es.get j).key := by
      apply FreeMonoid.toList.injective
      apply List.ext_getElem ((hl i).trans (hl j).symm)
      intro a ia _
      have ac : a < c := (hl i) ▸ ia
      exact congrFun h ⟨a,ac⟩
    apply Fin.ext
    have hi : i.val < (es.map Entry.key).length := by simpa only [List.length_map] using i.isLt
    have hj : j.val < (es.map Entry.key).length := by simpa only [List.length_map] using j.isLt
    exact (List.Nodup.getElem_inj_iff hI.1 (hi:=hi) (hj:=hj)).mp
      (by simpa only [List.getElem_map] using he)
  simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective f hInj

private def Entry.pieces (e : Entry A) : List (Scan.Piece A) :=
  [(e.cut.pre.val,1),(e.cut.u,e.extra+1),(e.cut.anchor.val*e.cut.post.val,1)]

private def pieces (es : List (Entry A)) : List (Scan.Piece A) := es.flatMap Entry.pieces

private theorem pieces_read (es : List (Entry A)) : Scan.product (pieces es) = render es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change Scan.product (e.pieces ++ pieces es) = _
    rw [show Scan.product (e.pieces ++ pieces es) =
      Scan.product e.pieces * Scan.product (pieces es) by
        simp [Scan.product,List.prod_append],ih,render_cons]
    simp [Scan.product, Entry.pieces, Entry.render, LoopCut.z, mul_assoc]

private theorem pieces_length (es : List (Entry A)) : (pieces es).length = 3*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (e.pieces ++ pieces es).length = _
    rw [List.length_append,ih,List.length_cons]
    change 3 + 3*es.length = _
    omega

private theorem pieces_bases (s : PosWord A →ₙ* S) {c : ℕ} {es : List (Entry A)}
    (hI : Invariant s c es) : ∀ p ∈ pieces es, p.1.length ≤ c := by
  intro p hp
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hp
  have hlen := (hI.2 _ he).1
  simp only [Entry.key,LoopCut.z,pow_one, FreeMonoid.length_mul] at hlen
  simp only [Entry.pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  all_goals simp only [FreeMonoid.length_mul]; omega

theorem scan_shape [Fintype A] (s : PosWord A →ₙ* S) {c : ℕ}
    {es : List (Entry A)} {tail : Word A} (hI : Invariant s c es) (ht : tail.length<c) :
    BoundedShape c (3*Fintype.card A^c + 1) (render es*tail) := by
  refine ⟨pieces es++[(tail,1)],?_,?_,?_⟩
  · rw [List.length_append,pieces_length]
    have h := keys_card s hI
    change 3*es.length+1 ≤ 3*Fintype.card A^c + 1
    omega
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact pieces_bases s hI _ h
    · rw [List.mem_singleton.mp h]
      exact ht.le
  · have hh : Scan.product (pieces es++[(tail,1)]) = Scan.product (pieces es)*tail := by
      simp [Scan.product, List.prod_append]
    rw [hh,pieces_read]

theorem normalize_shape [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (w : Word A) :
    let c := blockLength A S
    BoundedShape c (3*Fintype.card A^c + 1) (normalize s w) := by
  have hI : Invariant s (blockLength A S) [] := ⟨List.nodup_nil, by simp⟩
  have h := scan_correct s w.length [] w (Nat.le_refl _) hI
  exact scan_shape s h.2.1 h.1

/-- The executable scan lands in one bounded regular language. The
coarser count here treats every factor as a free exponent; the sharper
degree in the proof of Theorem 3.5 needs a separate encoding. -/
theorem normalize_regular [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) :
    let c := blockLength A S
    let b := 3*Fintype.card A^c+1
    ∃ E : RegularExpression A, ∃ K : ℕ,
      (∀ w : Word A, w.toList ∈ E.matches' ↔ BoundedShape c b w) ∧
      (∀ n : ℕ, ({w : Word A | w.length≤n ∧ w.toList ∈ E.matches'}).ncard ≤ K*(n+1)^b) ∧
      ∀ w : Word A, (normalize s w).toList ∈ E.matches' ∧
        Preserves s w (normalize s w) := by
  let c := blockLength A S
  let b := 3*Fintype.card A^c+1
  obtain ⟨E,hE⟩ := bounded_shape_is_regular (A:=A) c b
  obtain ⟨K,hK⟩ := bounded_shape_polynomial (A:=A) c b
  refine ⟨E,K,hE,?_,fun w => ⟨(hE _).mpr (normalize_shape s w), normalize_sound s w⟩⟩
  intro n
  have hh : {w : Word A | w.length≤n ∧ w.toList ∈ E.matches'} =
      {w : Word A | w.length≤n ∧ BoundedShape c b w} := by
    ext w
    simp only [Set.mem_setOf_eq,hE]
  rw [hh]
  exact hK n

end P13.Collect
