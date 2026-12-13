import P11.LocalPeriodActualCount
import P11.LocalPeriodAcceptedCodeFamily

/-! Positions in the chosen list, not spellings of words, are the
indices recorded by the balanced cuts and subset-sum argument. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG FreeMonoid
open P11.FixedTyping.Interchange.Literal

variable {N A M : Type*} [Fintype N] [Monoid M] {G : BinaryCFG N A}
variable {a z : FreeMonoid A} {s : FreeMonoid A →* M}

private theorem flatten_map_render {I : Type*} (f : I → ℕ×List A) (ys : List I) :
    ((ys.map f).map Prod.snd).flatten=render (fun x => (f x).2) ys := by
  induction ys with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatten_cons,render_cons,ih]

/-- Reindex a concrete chosen family and obtain the actual compact
record count. Its witness can be fed directly to the count ledger. -/
theorem count_from_code_list
    (subst : ∀ {x y : FreeMonoid A}, x≠1 → y≠1 → s x=s y →
      CommonContext G.lang x y → WordDist G.lang x y)
    (he : s a*s a=s a) (ha : a≠1) (hp : ∀ i > 0, a^i ≠ 1)
    {R D t E C : ℕ} (hD : 0<D) (ht : 0<t)
    (hSmall : ∀ i, 0 < i → i < R → ¬ WordDist G.lang a (a^(1+i)))
    (cs : List (ℕ×List A)) (hm : cs.length=3*t)
    (hSums : DistinctSums (cs.map (fun i => i.1+D)))
    (hV : (cs.map (fun i => i.1+D)).sum < R)
    (hCollapse : WordDist G.lang (z*z) (a^D*z))
    (hCode : ∀ i∈cs, 0 < i.2.length ∧ i.2.length ≤ C ∧ D ≤ i.1 ∧
      WordDist G.lang (ofList i.2) (a^i.1*z) ∧
      WordDist G.lang (z*a^i.1) (a^i.1*z))
    (l r : List A) (hl : l.length≤E) (hr : r.length < E)
    (hAccept : ∀ ys : List (ℕ×List A), ys.Perm cs → ofList (l++(ys.map Prod.snd).flatten++r)∈G.lang) :
    (3*t).choose t≤(Fintype.card N*(E+(3*t)*C+1)^2)*(3*t+1) := by
  let f : Fin cs.length → ℕ×List A := cs.get
  let d : Fin cs.length → ℕ := fun j => (f j).1
  let w : Fin cs.length → List A := fun j => (f j).2
  let xs := List.finRange cs.length
  have hF : xs.map f=cs := by rw [←List.ofFn_eq_map]; exact List.ofFn_get cs
  have hM : xs.length=3*t := by simpa only [xs,List.length_finRange] using hm
  have hf j : f j∈cs := List.get_mem cs j
  have hMap : xs.map (fun i => d i+D)=cs.map (fun i => i.1+D) := by
    exact (List.map_map (l:=xs) (f:=f) (g:=fun i : ℕ×List A => i.1+D)).symm.trans
      (congrArg (List.map (fun i : ℕ×List A => i.1+D)) hF)
  have hA ys (hs : ys.Perm xs) : ofList (l++render w ys++r)∈G.lang := by
    have hp' : (ys.map f).Perm cs := (hs.map f).trans (List.Perm.of_eq hF)
    simpa only [w,flatten_map_render] using hAccept _ hp'
  have hRes := GrammarCut.actual_compact_count subst he ha hp hD ht hSmall w d xs
    (List.nodup_finRange _) hM (hMap.symm ▸ hSums) (hMap.symm ▸ hV) hCollapse
    (fun i _ => (hCode _ (hf i)).2.2)
    (fun i => (hCode _ (hf i)).1) (fun i => (hCode _ (hf i)).2.1)
    l r hl hr hA
  simpa only [hM,hm] using hRes

end P11.FixedTyping.LocalPeriod
