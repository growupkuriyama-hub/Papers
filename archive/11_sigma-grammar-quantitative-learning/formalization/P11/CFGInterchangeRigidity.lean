import P11.CFGInterchangeSplice
import P11.CFGInterchangeWeights

/-! Grammar interchange rigidity for indexed code pieces. Boundary
pieces are restored literally before canonical-value normalization. -/

namespace P11.FixedTyping.Interchange.Literal

open FreeMonoid
open P11.FixedTyping.BinaryCFG

variable {I A N : Type*} [DecidableEq I] {G : BinaryCFG N A} {X Y : N}

def mask (xs ys : List I) : List Bool := xs.map fun i => decide (i ∈ ys)

theorem mask_sum (f : I → ℕ) (xs ys : List I) :
    CodeWeights.selectedSum (xs.map f) (mask xs ys) =
      ((xs.filter fun i => decide (i ∈ ys)).map f).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [show mask (i::xs) ys = decide (i ∈ ys) :: mask xs ys from rfl]
    simp only [List.map_cons,CodeWeights.selectedSum,ih,List.filter_cons]
    by_cases h : i ∈ ys <;> simp [h]

theorem mask_sublist_sum (f : I → ℕ) {xs ys : List I} (hn : xs.Nodup)
    (hm : ys.Nodup) (hsub : ∀ i ∈ ys, i ∈ xs) :
    CodeWeights.selectedSum (xs.map f) (mask xs ys) = (ys.map f).sum := by
  rw [mask_sum]
  have hp : (xs.filter fun i => decide (i ∈ ys)).Perm ys := by
    apply (List.perm_ext_iff_of_nodup (hn.filter _) hm).mpr
    intro i
    simpa using (show i ∈ xs ∧ i ∈ ys ↔ i ∈ ys from ⟨And.right,fun h => ⟨hsub i h,h⟩⟩)
  exact (hp.map _).sum_eq

theorem mask_perm {xs ys zs : List I} (hy : ys.Nodup) (hz : zs.Nodup)
    (hys : ∀ i ∈ ys, i ∈ xs) (hzs : ∀ i ∈ zs, i ∈ xs)
    (h : mask xs ys = mask xs zs) : ys.Perm zs := by
  apply (List.perm_ext_iff_of_nodup hy hz).mpr
  intro i
  by_cases hi : i ∈ xs
  · have he := List.map_inj_left.mp h i hi
    simpa only [decide_eq_decide] using he
  · exact ⟨fun hx => (hi (hys i hx)).elim,fun hz' => (hi (hzs i hz')).elim⟩

variable (code : I → CodePiece (FreeMonoid A))

def literalWord (i : I) : List A := toList (code i).word
def weight (i : I) : ℕ := (code i).value

omit [DecidableEq I] in
@[simp] theorem render_product (xs : List I) :
    ofList (render (literalWord code) xs) = CodePiece.product (xs.map code) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [render_cons,ofList_append,literalWord,ofList_toList,ih,CodePiece.product,
      List.map_cons,List.prod_cons]

omit [DecidableEq I] in
theorem render_length_perm {xs ys : List I} (h : xs.Perm ys) :
    (render (literalWord code) xs).length = (render (literalWord code) ys).length :=
  (h.flatMap_right (literalWord code)).length_eq

omit [DecidableEq I] in
private theorem Span.mid_sublist {word : I → List A} {xs : List I} {u v : ℕ}
    (c : Span word xs u v) : c.mid.Sublist xs := by
  have h : c.mid.Sublist (((c.pre++piece c.left)++c.mid)++piece c.right++c.post) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      |>.trans (List.sublist_append_left _ _)
  exact Eq.mp (congrArg (List.Sublist c.mid) c.decompose.symm) h

namespace GrammarCut

variable {n b P d exterior : ℕ} {a ω : FreeMonoid A}
variable (w : CanonicalWindow G.lang a ω n b P d exterior)
variable (fixed : List (CodePiece (FreeMonoid A)))

abbrev Left : List A := toList w.leftWord
abbrev Right : List A := toList (CodePiece.product fixed*w.rightWord)
abbrev Witness (ys : List I) (Y : N) (u v : ℕ) :=
  Data G X (literalWord code) (Left w) (Right w fixed) ys Y u v

/-- Equal grammar-and-boundary records force the inside *indices* to be
the same set. No uniqueness of the literal spelling is needed. -/
theorem inside_perm {xs ys zs : List I} {X' : N} {u v : ℕ}
    (c : Witness (X:=X) code w fixed ys Y u v)
    (e : Witness (X:=X') code w fixed zs Y u v)
    (hY : X ∈ G.initial) (hN : xs.Nodup) (hys : ys.Perm xs) (hzs : zs.Perm xs)
    (hleft : c.cut.body.left = e.cut.body.left)
    (hright : c.cut.body.right = e.cut.body.right)
    (hcode : ∀ i ∈ xs, (code i).code = true)
    (hvalid : ∀ i ∈ xs, (code i).Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance)
    (hfixed : ∀ p ∈ fixed, p.Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance)
    (htotal : CodePiece.total (xs.map code++fixed) = w.value)
    (hsuper : CodeWeights.Superincreasing (xs.map (weight code)))
    (hcap : (xs.map (weight code)).sum ≤ w.value)
    (hsmall : ∀ p>0, WordDist G.lang a (a^(1+p)) →
      (∀ t, w.leastDistance≤t → d ∣ t →
        (w.leftWord*(a^(t-w.leastDistance)*(ω*a^(w.leastDistance-b)))*w.rightWord ∈ G.lang ↔
          Nat.lcm d p ∣ max w.value t - min w.value t)) →
        (xs.map (weight code)).sum<Nat.lcm d p)
    (hnonempty : e.cut.body.mid ≠ []) :
    c.cut.body.mid.Perm e.cut.body.mid := by
  let C := c.cut.body
  let E := e.cut.body
  let out := C.pre++piece C.left
  let tail := piece C.right++C.post
  let spliced := out++E.mid++tail
  have hbody : ys = out++C.mid++tail := by simpa only [out,tail,List.append_assoc] using C.decompose
  have hmid₁ := C.mid_sublist
  have hmid₂ := E.mid_sublist
  have hn₁ := (hys.nodup_iff.mpr hN).sublist hmid₁
  have hn₂ := (hzs.nodup_iff.mpr hN).sublist hmid₂
  have hm₁ i (hi : i ∈ C.mid) := hys.mem_iff.mp (hmid₁.subset hi)
  have hm₂ i (hi : i ∈ E.mid) := hzs.mem_iff.mp (hmid₂.subset hi)
  have hms₁ := mask_sublist_sum (weight code) hN hn₁ hm₁
  have hms₂ := mask_sublist_sum (weight code) hN hn₂ hm₂
  have hval (i : I) (hi : i ∈ spliced) :
      (code i).Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance := by
    apply hvalid i
    simp only [spliced,List.mem_append] at hi
    rcases hi with (ho | he) | ht
    · exact hys.mem_iff.mp (hbody.symm ▸ (by simp [ho] : i ∈ out++C.mid++tail))
    · exact hm₂ i he
    · exact hys.mem_iff.mp (hbody.symm ▸ (by simp [ht] : i ∈ out++C.mid++tail))
  let ps := spliced.map code++fixed
  have hp (q) (hq : q ∈ ps) :
      q.Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance := by
    simp only [ps,List.mem_append,List.mem_map] at hq
    rcases hq with ⟨i,hi,rfl⟩ | hf
    · exact hval i hi
    · exact hfixed q hf
  have hhas : CodePiece.hasCode ps = true := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil E.mid hnonempty
    apply List.any_eq_true.mpr
    exact ⟨code i,List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp [spliced,hi],rfl⟩),
      hcode i (hm₂ i hi)⟩
  have htot₁ : CodePiece.total (ys.map code++fixed)=w.value :=
    ((hys.map code).append_right fixed |>.map CodePiece.value |>.sum_eq).trans htotal
  have heV : CodePiece.total ps = w.value -
      CodeWeights.selectedSum (xs.map (weight code)) (mask xs C.mid) +
      CodeWeights.selectedSum (xs.map (weight code)) (mask xs E.mid) := by
    rw [hbody] at htot₁
    simp only [CodePiece.total,List.map_append,List.map_map,List.sum_append,Function.comp_def] at htot₁
    simp only [ps,spliced,CodePiece.total,List.map_append,List.map_map,List.sum_append,
      Function.comp_def,hms₁,hms₂,weight]
    unfold weight
    omega
  have heq := c.exchange e (render_length_perm code (hys.trans hzs.symm)) hleft hright
  have haccept := (c.context.plug e.sub).mem_lang hY
  rw [heq] at haccept
  have hpacc : w.leftWord*CodePiece.product ps*w.rightWord ∈ G.lang := by
    simpa only [Left,Right,ofList_append,ofList_toList,render_product,ps,spliced,out,tail,
      List.append_assoc,CodePiece.product,List.map_append,List.prod_append,mul_assoc] using haccept
  obtain ⟨_,hmin,hnorm⟩ := CodePiece.normalize w.commutes w.collapses w.divides_distance ps hp
  have ha := (hnorm w.leftWord w.rightWord).mp hpacc
  rw [hhas,normalPart,if_pos rfl,heV] at ha
  have hdiv (ms : List I) (hm : ∀ i ∈ ms, i ∈ xs) :
      d ∣ (ms.map (weight code)).sum := by
    induction ms with
    | nil => exact dvd_zero _
    | cons i is ih =>
      exact Nat.dvd_add (hvalid i (hm i (by simp))).1 (ih (fun j hj => hm j (by simp [hj])))
  apply mask_perm hn₁ hn₂ hm₁ hm₂
  apply w.inside_masks_agree hsuper (by simp [mask]) (by simp [mask]) hcap
    (CodeWeights.selectedSum_le _ _) (CodeWeights.selectedSum_le _ _)
    (hms₁.symm ▸ hdiv _ hm₁) (hms₂.symm ▸ hdiv _ hm₂) hsmall
  · rw [← heV]
    exact hmin hhas
  · exact ha

end GrammarCut
end P11.FixedTyping.Interchange.Literal
