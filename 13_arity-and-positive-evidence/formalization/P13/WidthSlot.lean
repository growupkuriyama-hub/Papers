import P13.SafeWidthCertificate

/-! Put the shortened Ramsey stretch back into its original slot
and keep both exterior parts of that slot literally unchanged. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

theorem ParseChange.unchanged_len (p : Parse G X) {l r : ℕ}
    (hr : r≤p.yield.length) :
    (ParseChange.unchanged p l r).factor.length=r-l := by
  simp only [ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,
    List.length_drop,List.length_take,Nat.min_eq_left hr]

theorem ShorteningTape.shortening_in_slot (t : PosWord A →ₙ* T)
    (C : Tests T) (P : Set T) (hP : P∈C)
    {n L R : ℕ} (q : ShorteningTape p n) (w : q.SafeChain t C)
    (hLeft : L≤q.cut w.i) (hRight : q.cut w.j≤R) (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P) :
    ∃ d : ParseChange p L R, d.factor.length<R-L ∧
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P := by
  let l := q.cut w.i
  let r := q.cut w.j
  have hlr : l≤r := q.cuts_mono w.lt.le w.fit
  let pref := ParseChange.unchanged p L l
  let suff := ParseChange.unchanged p r R
  let x := extendTyping t (FreeMonoid.ofList pref.factor)
  let y := extendTyping t (FreeMonoid.ofList suff.factor)
  have old_split :
      (ParseChange.unchanged p L R).factor =
        pref.factor++(ParseChange.unchanged p l r).factor++suff.factor := by
    let old := (pref.append (ParseChange.unchanged p l r) hLeft hlr).append suff (hLeft.trans hlr) hRight
    calc
      _ = old.factor := rfl
      _ = _ := by simp only [old,ParseChange.factor_append]
  have hOld' : passes P x y w.e := by
    rw [old_split,FreeMonoid.ofList_append,FreeMonoid.ofList_append,map_mul,map_mul,w.oldType] at hOld
    exact hOld
  obtain ⟨d,hd,hPass⟩ := shortening_from_safe_chain t C P hP w.e w.f w.idem w.safe x y hOld'
    w.chain w.homogeneous
  let new := (pref.append d hLeft hlr).append suff (hLeft.trans hlr) hRight
  have hn : new.factor=pref.factor++d.factor++suff.factor := by simp only [new,ParseChange.factor_append]
  refine ⟨new,?_,?_⟩
  · have ht₁ := ParseChange.unchanged_len p ((hlr.trans hRight).trans hFit : l≤p.yield.length) (l:=L)
    have ht₂ := ParseChange.unchanged_len p hFit (l:=r)
    rw [hn,List.length_append,List.length_append,ht₁,ht₂]
    omega
  · rw [hn,FreeMonoid.ofList_append,FreeMonoid.ofList_append,map_mul,map_mul]
    exact hPass

end P13.OneHole
