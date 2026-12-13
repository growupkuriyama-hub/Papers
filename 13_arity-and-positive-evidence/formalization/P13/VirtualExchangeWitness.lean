import P13.VirtualBatchDisplay

/-! Exchange condition (b) for virtual sites. In the short
display the first retained interval's pure prefix lies in
the shared exterior in both alternatives. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} {G : BinaryCFG N A} {X Z : N} {p : Parse G X}
variable [Semigroup S] [Fintype S]

private theorem take_drop_range {D : Type*} (f : ℕ→D) {n i j : ℕ} (hi : i≤j) (hj : j≤n) :
    (((List.range' 0 n).map f).take j).drop i=(List.range' i (j-i)).map f := by
  rw [←List.map_take,←List.map_drop]
  congr 1
  have ha : List.range' 0 n=List.range' 0 j++List.range' j (n-j) := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hj] using
      (List.range'_append_1 (s:=0) (m:=j) (n:=n-j)).symm
  have hb : List.range' 0 j=List.range' 0 i++List.range' i (j-i) := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hi] using
      (List.range'_append_1 (s:=0) (m:=i) (n:=j-i)).symm
  have ht : (List.range' 0 j++List.range' j (n-j)).take j=List.range' 0 j := by
    simpa only [List.length_range'] using
      (List.take_left : (List.range' 0 j++List.range' j (n-j)).take (List.range' 0 j).length=List.range' 0 j)
  have hd : (List.range' 0 i++List.range' i (j-i)).drop i=List.range' i (j-i) := by
    simpa only [List.length_range'] using
      (List.drop_left : (List.range' 0 i++List.range' i (j-i)).drop (List.range' 0 i).length=List.range' i (j-i))
  rw [ha,ht,hb,hd]

private theorem displayed_image_minimum (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (z : PosWord A)
    (hZ : s z∈K.carrier) (gs : List (Word A)) :
    (ImageReturn.image (extendTyping s (displayed z.val gs))).ncard=
      (ImageReturn.image (s z : WithOne S)).ncard := by
  rw [displayed_type]
  letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  exact le_antisymm (Set.ncard_le_ncard (ImageReturn.image_anchor_subset (s z) _) (Set.toFinite _))
    (ImageReturn.minimal_image_le K hZ (ImageReturn.anchor (s z) (gs.map (extendTyping s))))

theorem virtual_display_witness (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (a z : PosWord A)
    (hz : s z∈K.carrier) {pre post : List A} {R n : ℕ}
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (q : Fin n→ℕ) (f : Fin (siteQuota S) ↪o Fin n) (hStrict : StrictMono q)
    (P : VirtualDisplay p a.val z.val (siteQuota S-1))
    (b : Fin (siteQuota S)→ℕ) (hb : Monotone b) (hFit : ∀ j, b j≤R)
    (hCut : ∀ j : Fin (siteQuota S), P.left j.val=pre.length+b j*a.val.length)
    (hVirtual : ∀ j : Fin (siteQuota S), b j+P.front j.val=q (f j))
    {Λ₀ T : ℕ} (hLength : (displayed z.val (P.subgaps 0 (siteQuota S-1))).length≤Λ₀)
    (C : ParseContext G X Z) (hInit : Z∈G.initial) (short : ShortChoice G T) :
    Nonempty (DisplayWitness s a z q Λ₀ f G.lang) := by
  let n₀ := siteQuota S-1
  let gaps := P.subgaps 0 n₀
  have hLen : gaps.length=n₀ := by simp [gaps,VirtualDisplay.subgaps]
  have hQ : 0<siteQuota S := by unfold siteQuota; omega
  refine ⟨⟨gaps,by rw [hLen]; omega,hLength,fun j _ => displayed_image_minimum K s z hz _,?_⟩⟩
  intro i j hij
  have hj : j.val≤n₀ := by have := j.isLt; omega
  have hij' : i.val≤j.val := hij.le
  obtain ⟨seg,hSeg⟩ := P.segment i.val (j.val-i.val) (by omega)
  have he : i.val+(j.val-i.val)=j.val := Nat.add_sub_of_le hij'
  have cast_word {l r r' : ℕ} (e : r=r') (d : DistChange p l r) :
      (e ▸ d : DistChange p l r').word=d.word := by cases e; rfl
  let d : DistChange p (P.left i.val) (P.right j.val) := congrArg P.right he ▸ seg
  have hd : d.word=a.val^(P.front i.val)*displayed z.val ((gaps.take j.val).drop i.val) := by
    rw [show d.word=(congrArg P.right he ▸ seg : DistChange p (P.left i.val) (P.right j.val)).word from rfl,
      cast_word,hSeg]
    exact congrArg (fun gs => a.val^(P.front i.val)*displayed z.val gs) (take_drop_range P.gap_word hij' hj).symm
  have hb' := hb hij.le
  have hOrd : P.left i.val≤P.left j.val := by
    rw [hCut i,hCut j]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb') _
  let old := ParseChange.unchanged p (P.left i.val) (P.left j.val)
  let e := (DistChange.literal old).append (P.site j.val hj) hOrd (P.site_order j.val hj)
  have hOld : (DistChange.literal old).word=a.val^(b j-b i) := by
    have h := unchanged_aligned_power p pre a.val.toList post R (b i) (b j-b i)
      hWord (by have := hFit j; omega)
    rw [Nat.add_sub_of_le hb'] at h
    have h' : old.factor=powerWord a.val.toList (b j-b i) := by
      dsimp only [old]
      rw [hCut i,hCut j]
      exact h
    change FreeMonoid.ofList old.factor=_
    rw [h',powerWord_ofList,FreeMonoid.ofList_toList]
  have hPow : (b j-b i)+P.front j.val=P.front i.val+(q (f j)-q (f i)) := by
    have hh := hStrict (f.strictMono hij)
    have hi := hVirtual i
    have hj' := hVirtual j
    omega
  have hE : e.word=a.val^(P.front i.val)*(a.val^(q (f j)-q (f i))*z.val) := by
    rw [DistChange.append_word,hOld,P.site_word,←mul_assoc,←pow_add,hPow,pow_add,mul_assoc]
  have hL := hOrd.trans (P.site_order j.val hj)
  have h1 := d.factor_shared hL C hInit short
  have h2 := e.factor_shared hL C hInit short
  rw [hd] at h1
  rw [hE] at h2
  exact ⟨FreeMonoid.ofList (C.prefixWord++p.yield.take (P.left i.val))*a.val^(P.front i.val),
    FreeMonoid.ofList (p.yield.drop (P.right j.val)++C.suffixWord),
    by simpa only [mul_assoc] using h1,by simpa only [mul_assoc] using h2⟩

end P13.OneHole
