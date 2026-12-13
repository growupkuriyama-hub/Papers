import P13.DisplayPlan
import P13.AlignedSiteChange
import P13.WindowRank

/-! Verify the display hypothesis of Exchange from actual site
and gap changes, provided the common short site word has already
been produced. The ambient window minimum supplies the lower
image bound for every prefix, not only for the complete display. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S] [Fintype S]
variable {X : N} {p : Parse G X}

theorem displayed_len_mono (z : Word A) {gs hs : List (Word A)} (h : gs.Sublist hs) :
    (displayed z gs).length≤(displayed z hs).length := by
  have sum_len (xs : List (Word A)) : xs.prod.length=(xs.map FreeMonoid.length).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.prod_cons,FreeMonoid.length_mul,List.map_cons,List.sum_cons,ih]
  simp only [displayed,FreeMonoid.length_mul,sum_len]
  exact Nat.add_le_add_right (((h.map (z*·)).map FreeMonoid.length).sum_le_sum (fun _ _ => Nat.zero_le _)) _

namespace DisplayPlan
variable {z : Word A} {n : ℕ} (P : DisplayPlan p z n)

theorem right_mono {i j : ℕ} (hij : i≤j) (hj : j≤n) : P.right i≤P.right j := by
  rcases lt_or_eq_of_le hij with hh | rfl
  · have h := P.left_le_right (i:=i+1) (k:=j-(i+1)) (by omega)
    rw [Nat.add_sub_cancel' (by omega : i+1≤j)] at h
    exact (P.gap_order i (by omega)).trans h
  · exact le_rfl

theorem prefix_change (j : ℕ) (hj : j≤n) :
    ∃ d : ParseChange p (P.left 0) (P.right j),
      FreeMonoid.ofList d.factor=displayed z ((P.subgaps 0 n).take j) := by
  obtain ⟨d,hd⟩ := P.segment 0 j (by omega)
  have he : 0+j=j := Nat.zero_add j
  have cast_word {r r' : ℕ} (h : r=r') (x : ParseChange p (P.left 0) r) :
      (h ▸ x : ParseChange p (P.left 0) r').factor=x.factor := by cases h; rfl
  refine ⟨congrArg P.right he ▸ d,?_⟩
  rw [cast_word,hd]
  congr 1
  simpa only [Nat.sub_zero,List.drop_zero] using (P.subgaps_take_drop (Nat.zero_le _) hj).symm

end DisplayPlan

/-- A genuine context above a source subtree preserves the
common exterior for each pair of changes. The exterior need
not be short for this part of the exchange lemma. -/
theorem ParseChange.factor_mem_in_context {Z : N} {l r T : ℕ}
    (C : ParseContext G X Z) (hZ : Z∈G.initial) (short : ShortChoice G T)
    (d : ParseChange p l r) (h : l≤r) :
    FreeMonoid.ofList (C.prefixWord++p.yield.take l) * FreeMonoid.ofList d.factor *
      FreeMonoid.ofList (p.yield.drop r++C.suffixWord) ∈ G.lang := by
  obtain ⟨q,hq⟩ := d.derives short
  have hm := C.plug_mem_lang hZ q
  rw [hq,d.result_split h] at hm
  simpa only [FreeMonoid.ofList_append,mul_assoc] using hm

theorem display_witness_from_plan {n : ℕ} (s : PosWord A →ₙ* S) (a z : PosWord A)
    (q : Fin n→ℕ) (f : Fin (siteQuota S) ↪o Fin n) (hMono : StrictMono q)
    {Λ₀ lo hi d T : ℕ} (short : ShortChoice G T) {Z : N} (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {pre post : List A} {R : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (P : DisplayPlan p z.val (siteQuota S-1))
    (hAt : ∀ j : Fin (siteQuota S), P.left j.val=pre.length+q (f j)*a.val.length)
    (hFit : ∀ j : Fin (siteQuota S), q (f j)≤R)
    (hSite : ∀ i≤siteQuota S-1, P.left i<P.right i)
    (hLo : lo≤P.left 0) (hHi : P.right (siteQuota S-1)≤hi) (hHiFit : hi≤p.yield.length)
    (hLength : (displayed z.val (P.subgaps 0 (siteQuota S-1))).length≤Λ₀)
    (onGrid : ℕ → Prop) (hLeftGrid : onGrid (P.left 0))
    (hRightGrid : ∀ i≤siteQuota S-1, onGrid (P.right i))
    (hMin : ∀ v : WindowChange p lo hi Λ₀, onGrid v.l → onGrid v.r → d≤v.imageRank s)
    (hzRank : (ImageReturn.image (s z : WithOne S)).ncard≤d) :
    Nonempty (DisplayWitness s a z q Λ₀ f G.lang) := by
  let n₀ := siteQuota S-1
  let gaps := P.subgaps 0 n₀
  have hl : gaps.length=n₀ := by simp [gaps,DisplayPlan.subgaps]
  have hQ : 0<siteQuota S := by unfold siteQuota; omega
  refine ⟨⟨gaps,by rw [hl]; omega,hLength,?_,?_⟩⟩
  · intro j hj
    have hJ : j≤n₀ := hl ▸ hj
    have hLen : (displayed z.val (gaps.take j)).length≤Λ₀ :=
      (displayed_len_mono z.val (List.take_sublist _ _)).trans hLength
    obtain ⟨u,hu⟩ := P.prefix_change j hJ
    have hLoc : P.right j≤hi := (P.right_mono hJ le_rfl).trans hHi
    have hLL : P.left 0<P.right j := (hSite 0 (Nat.zero_le _)).trans_le
      (P.right_mono (Nat.zero_le _) hJ)
    have hULen : u.factor.length≤Λ₀ := by
      have hh := congrArg FreeMonoid.length hu
      exact hh.trans_le hLen
    let witness : WindowChange p lo hi Λ₀ := ⟨P.left 0,P.right j,hLo,hLL,hLoc,hLoc.trans hHiFit,u,hULen⟩
    have hLower := hMin witness hLeftGrid (hRightGrid j hJ)
    have hRank : witness.imageRank s =
        (ImageReturn.image (extendTyping s (displayed z.val (gaps.take j)))).ncard := by
      rw [←hu]
      exact congrArg (fun v => (ImageReturn.image v).ncard) (extendTyping_pos s witness.word).symm
    rw [hRank] at hLower
    have hUpper : (ImageReturn.image (extendTyping s (displayed z.val (gaps.take j)))).ncard≤
        (ImageReturn.image (s z : WithOne S)).ncard := by
      rw [displayed_type]
      letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
      exact Set.ncard_le_ncard (ImageReturn.image_anchor_subset (s z) _) (Set.toFinite _)
    exact le_antisymm hUpper (hzRank.trans hLower)
  · intro i j hij
    have hj : j.val≤n₀ := by have := j.isLt; omega
    have hij' : i.val≤j.val := hij.le
    obtain ⟨u,hu⟩ := P.segment i.val (j.val-i.val) (by omega)
    have he : i.val+(j.val-i.val)=j.val := Nat.add_sub_of_le hij'
    have cast_word {l r r' : ℕ} (h : r=r') (d : ParseChange p l r) :
        (h ▸ d : ParseChange p l r').factor=d.factor := by cases h; rfl
    let d : ParseChange p (P.left i.val) (P.right j.val) := congrArg P.right he ▸ u
    have hd : FreeMonoid.ofList d.factor=displayed z.val ((gaps.take j.val).drop i.val) := by
      dsimp only [d]
      rw [cast_word,hu,P.subgaps_take_drop hij' hj]
    have hb := hMono (f.strictMono hij)
    have hLeft : P.left i.val≤P.left j.val := by
      rw [hAt i,hAt j]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb.le) _
    let old := ParseChange.unchanged p (P.left i.val) (P.left j.val)
    let e := old.append (P.site j.val hj) hLeft (P.site_order j.val hj)
    have hOld : old.factor=powerWord a.val.toList (q (f j)-q (f i)) := by
      have hC := unchanged_aligned_power p pre a.val.toList post R (q (f i)) (q (f j)-q (f i)) hWord (by have h' := hFit j; omega)
      rw [Nat.add_sub_of_le hb.le] at hC
      dsimp only [old]
      rw [hAt i,hAt j]
      exact hC
    have hE : FreeMonoid.ofList e.factor=a.val^(q (f j)-q (f i))*z.val := by
      rw [show e.factor=old.factor++(P.site j.val hj).factor from
        ParseChange.factor_append old (P.site j.val hj) hLeft (P.site_order j.val hj),
        FreeMonoid.ofList_append,hOld,powerWord_ofList,FreeMonoid.ofList_toList,P.site_eq]
    have hl := hLeft.trans (P.site_order j.val hj)
    have hd' := d.factor_mem_in_context C hZ short hl
    have he' := e.factor_mem_in_context C hZ short hl
    rw [hd] at hd'
    rw [hE] at he'
    exact ⟨_,_,hd',he'⟩


theorem displayed_len_bound (z : Word A) (gs : List (Word A)) (T : ℕ)
    (h : ∀ g∈gs, g.length≤T) : (displayed z gs).length≤(gs.length+1)*(z.length+T) := by
  induction gs with
  | nil => simp [displayed]
  | cons g gs ih =>
    have hi := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hG := h g List.mem_cons_self
    have he : displayed z (g::gs) = z*g*displayed z gs := by
      simp only [displayed,List.map_cons,List.prod_cons,mul_assoc]
    rw [he,FreeMonoid.length_mul,FreeMonoid.length_mul,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add_left hG _) hi |>.trans_eq (Nat.add_comm _ _)

end P13.OneHole
