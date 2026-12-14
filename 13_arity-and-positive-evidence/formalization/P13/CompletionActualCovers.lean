import P13.CompletionActualRecords
import Mathlib.Order.Interval.Finset.Nat

/-! Concrete original-position covers in the supplementary clause of
Lemma 4.5. The disjoint intervals come from the exact old span stream,
not from a separately postulated identity for covered cardinalities. -/
namespace P13.MCFG.Span

open P11.FixedTyping
variable {A : Type*}

def cover (base : ℕ) : List (Span A)→Finset ℕ
  | [] => ∅
  | x::xs =>
    let next := base+(x.word false).length
    let tail := cover next xs
    if x.isReplacement then Finset.Ico base next ∪ tail else tail

theorem mem_cover_bounds (base : ℕ) (xs : List (Span A)) (i : ℕ) (h : i∈cover base xs) :
    base≤ i ∧ i<base+(render false xs).length := by
  induction xs generalizing base with
  | nil => simp [cover] at h
  | cons x xs ih =>
    have hL : (render false (x::xs)).length=(x.word false).length+(render false xs).length := by
      unfold render
      simp only [List.map_cons,List.prod_cons,FreeMonoid.length_mul]
    rw [hL]
    unfold cover at h
    dsimp only at h
    split at h
    · rcases Finset.mem_union.mp h with hh|hh
      · obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hh
        exact ⟨ha,by omega⟩
      · obtain ⟨ha,hb⟩ := ih _ hh
        exact ⟨by omega,by omega⟩
    · obtain ⟨ha,hb⟩ := ih _ h
      exact ⟨by omega,by omega⟩

theorem cover_debit (base : ℕ) (xs : List (Span A)) :
    (cover base xs).card+(render true xs).length=
      (render false xs).length+spanMass xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | literal a =>
      have ht := ih (base+1)
      change (cover (base+1) rest).card+((FreeMonoid.of a)*render true rest).length=
        ((FreeMonoid.of a)*render false rest).length+(0+spanMass rest)
      rw [FreeMonoid.length_mul,FreeMonoid.length_mul,Nat.zero_add]
      omega
    | replaced k old new =>
      let next := base+old.val.length
      have hd : Disjoint (Finset.Ico base next) (cover next rest) := by
        apply Finset.disjoint_left.mpr
        intro i h₁ h₂
        exact (Nat.not_lt_of_ge (mem_cover_bounds next rest i h₂).1) (Finset.mem_Ico.mp h₁).2
      have hi : (Finset.Ico base next).card=old.val.length := by simp [next,Nat.card_Ico]
      have ht := ih next
      change (Finset.Ico base next∪cover next rest).card+(new.val*render true rest).length=
        (old.val*render false rest).length+(new.val.length+spanMass rest)
      rw [Finset.card_union_of_disjoint hd,hi,FreeMonoid.length_mul,FreeMonoid.length_mul]
      omega

theorem cover_eq_of_render_lengths (a b : List (Span A)) (base : ℕ)
    (hs : cover base a⊆cover base b)
    (before : (render false a).length=(render false b).length)
    (after : (render true a).length=(render true b).length)
    (inserted : spanMass a=spanMass b) : cover base a=cover base b := by
  have ha := cover_debit base a
  have hb := cover_debit base b
  exact Finset.eq_of_subset_of_card_le hs (by omega)

end P13.MCFG.Span

namespace P13.Completion

open P11.FixedTyping P13.MCFG P13.MCFG.TreeFrame P13.TupleContext
variable {A S T N : Type*} [Semigroup S] [Semigroup T] {G : Grammar A N}

def splitCover {d : ℕ} (xs : List (Token A d)) (v : Fin d→List (Span A)) : List (Span A) :=
  xs.flatMap (fun q => match q with | .letter a => [.literal a] | .hole j => v j)

def alignedRootSpans {start X : N} {t : Tree G X} {plan : ShortPlan G} {M : ℕ}
    (F : TreeFrame G start X) (h : G.fan start=1) (a : AlignedReset t plan M) : List (Span A) :=
  splitCover (F.tape (Fin.cast h.symm (0 : Fin 1))) (a.aligned.compile plan [])

private theorem render_cover_tape {d : ℕ} (xs : List (Token A d)) (v : Fin d→List (Span A))
    (x : Tuple A d) (b : Bool) (h : ∀ j,Span.render b (v j)=(x j).val) :
    Span.render b (splitCover xs v)=spelling x xs := by
  unfold splitCover
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,Span.render_append,ih]
    cases p with
    | letter a => rfl
    | hole i => simp only [spelling, List.map_cons,List.prod_cons,Token.at]; rw [h]

theorem alignedRootSpans_old {start X : N} {t : Tree G X} {plan : ShortPlan G} {M : ℕ}
    (F : TreeFrame G start X) (h : G.fan start=1) (a : AlignedReset t plan M) :
    Span.render false (alignedRootSpans F h a)=((F.plug t).eval (Fin.cast h.symm (0 : Fin 1))).val := by
  unfold alignedRootSpans
  rw [render_cover_tape _ _ t.eval _ (fun j => a.aligned.render_original plan [] j),F.tape_spells]

theorem alignedRootSpans_new {start X : N} {t : Tree G X} {plan : ShortPlan G} {M : ℕ}
    (F : TreeFrame G start X) (h : G.fan start=1) (a : AlignedReset t plan M) :
    Span.render true (alignedRootSpans F h a)=a.word F h := by
  unfold alignedRootSpans AlignedReset.word
  rw [render_cover_tape _ _ (a.overlay.material plan).eval _ (fun j => a.aligned.render_material plan [] j),
    F.tape_spells]

section
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

theorem records_and_covers {start X : N} {orig : Tree G X}
    (F : TreeFrame G start X) (h : G.fan start=1) (plan : ShortPlan G)
    (ps : List (MarkedSegment A T)) (s : PosWord A→ₙ* S) (t : PosWord A→ₙ* T)
    (D M upper : ℕ) (hTwo : 2≤upper) (hAr : G.fan X≤upper)
    (hSub : SubUpTo s (G.positiveLanguage start h) upper)
    (hMin : Shortest t (G.positiveLanguage start h) (ps.map MarkedSegment.atom) (markedWord ps))
    (hOK : ∀ z∈ps, z.OK s t D)
    (isOrig : ((F.plug orig).eval (Fin.cast h.symm 0)).val=markedWord ps)
    (avoids : ∀ k, ProtectedAt (ps.flatMap MarkedSegment.pieces) k →
      AvoidsMark orig.eval k (F.tape (Fin.cast h.symm 0))) :
    let p := M+3*D*(M+G.fan X)
    let c := P13.blockLength A (S×T)
    ∃ record : AlignedReset orig plan M → Fin (G.fan X) → P13.MCFG.Record.ResidueCode A c (Fintype.card A^c) p,
      ∀ a b, record a=record b →
        (a.word F h).length=(b.word F h).length ∧
          (Span.cover 0 (alignedRootSpans F h a)⊆Span.cover 0 (alignedRootSpans F h b) →
           spanMass (alignedRootSpans F h a)=spanMass (alignedRootSpans F h b) →
           Span.cover 0 (alignedRootSpans F h a)=Span.cover 0 (alignedRootSpans F h b)) := by
  obtain ⟨rec,he⟩ := records_for_unmarked_subtree F h plan ps s t D M upper hTwo hAr hSub hMin hOK isOrig avoids
  refine ⟨rec,fun a b h => ⟨he a b h,?_⟩⟩
  intro hc hi
  apply Span.cover_eq_of_render_lengths _ _ _ hc _ _ hi
  · rw [alignedRootSpans_old,alignedRootSpans_old]
  · rw [alignedRootSpans_new,alignedRootSpans_new]
    exact he a b h

end
end P13.Completion
