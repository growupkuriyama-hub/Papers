import P13.ForestJPalette

/-! Realize the suffix decomposition as strictly increasing ordinal
cuts, so the J-class forest joins actual consecutive factors rather
than merely equal semigroup values. -/
namespace P13.OneHole.ForestGreen

variable {M : Type*} [Monoid M] {w : ℕ→ℕ→M} {a : M} {L R : ℕ}

structure JRows (w : ℕ→ℕ→M) (a : M) (L R m : ℕ) where
  cut : Fin (m+1)→ℕ
  ordered : StrictMono cut
  start : L≤cut 0
  stop : cut (Fin.last m)=R
  lead : L<cut 0 → StrictAbove a (w L (cut 0))
  block : ∀ k : Fin m, SameJ (w (cut k.castSucc) (cut k.succ)) a
  tailAbove : ∀ k : Fin m, cut k.castSucc+1<cut k.succ →
    StrictAbove a (w (cut k.castSucc+1) (cut k.succ))

theorem rows_from_suffixes (D : JSuffixDecomposition w a L R) :
    ∃ m,Nonempty (JRows w a L R m) := by
  induction D with
  | @base i hi hp =>
    exact ⟨0,⟨⟨fun _ => i,fun k l h => (Fin.elim0 (Fin.castLT k (by omega))),hi,rfl,hp,
      Fin.elim0,Fin.elim0⟩⟩⟩
  | @snoc i j pre hi hJ ht ih =>
    obtain ⟨m,⟨A⟩⟩ := ih
    let c : Fin (m+1+1)→ℕ := Fin.lastCases j A.cut
    have hLast : c (Fin.last (m+1))=j := Fin.lastCases_last
    have hCast (v : Fin (m+1)) : c v.castSucc=A.cut v := Fin.lastCases_castSucc v
    have hFirst : c 0=A.cut 0 := hCast 0
    have hI (k : Fin (m+1)) : c k.castSucc<c k.succ := by
      induction k using Fin.lastCases with
      | last =>
        rw [hCast,Fin.succ_last,hLast,A.stop]
        exact hi
      | cast k =>
        rw [hCast,Fin.succ_castSucc,hCast]
        exact A.ordered (show (k.castSucc : Fin (m+1))<k.succ from by change k.val<k.val+1; omega)
    refine ⟨m+1,⟨⟨c,Fin.strictMono_iff_lt_succ.mpr hI,by rw [hFirst]; exact A.start,hLast,?_,?_,?_⟩⟩⟩
    · rw [hFirst]
      exact A.lead
    · intro k
      induction k using Fin.lastCases with
      | last =>
        rwa [hCast,Fin.succ_last,hLast,A.stop]
      | cast k =>
        rw [hCast,Fin.succ_castSucc,hCast]
        exact A.block k
    · intro k
      induction k using Fin.lastCases with
      | last =>
        rw [hCast,Fin.succ_last,hLast,A.stop]
        exact ht
      | cast k =>
        rw [hCast,Fin.succ_castSucc,hCast]
        exact A.tailAbove k

end P13.OneHole.ForestGreen
