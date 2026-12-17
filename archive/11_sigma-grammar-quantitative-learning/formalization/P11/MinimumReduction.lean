import P11.MinimumWidth

/-! Proposition 7.4 on positive binary CFGs. A widened, intrinsic
observer-only constant replaces the paper's Rees-group constant.
Literal alternatives need not preserve purity, but must preserve
both type and full distribution at their original label. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid
open AlignedBlocks (liftedIdeal)

variable {N A S : Type*} [Semigroup S] {G : BinaryCFG N A} {R : Rules N A} {X : N}

def DistSafe (G : BinaryCFG N A) (s : FreeMonoid A →* WithOne S) (R : Rules N A) : Prop :=
  ∀ X w, R X w → w≠[] →
    ∃ p : G.Parse X, WordDist G.lang (ofList p.yield) (ofList w) ∧ s (ofList p.yield)=s (ofList w)

theorem Deriv.restore_dist (s : FreeMonoid A →* WithOne S) (hR : DistSafe G s R)
    (p : Deriv G R X) :
    ∃ q : G.Parse X, WordDist G.lang (ofList q.yield) (ofList p.yield) ∧
      s (ofList q.yield)=p.eval s := by
  induction p with
  | leaf h => exact ⟨.leaf h,WordDist.refl _,rfl⟩
  | lit h hn => exact hR _ _ h hn
  | unit h _ ih =>
    obtain ⟨q,hd,ht⟩ := ih
    exact ⟨.unit h q,hd,ht⟩
  | fork h p q ihp ihq =>
    obtain ⟨x,hdx,htx⟩ := ihp
    obtain ⟨y,hdy,hty⟩ := ihq
    exact ⟨.fork h x y,
      by simpa only [Parse.yield,Deriv.yield,ofList_append] using wordDist_mul hdx hdy,
      by simp only [Deriv.eval] at htx hty ⊢
         simp only [Parse.yield,Deriv.yield,ofList_append,map_mul,htx,hty]⟩

def minimumCost (labels types idealSize T : ℕ) : ℕ :=
  (1+4*idealSize^2*(labels*types))*T

/-- Given short representatives at each outside type realized at
an original label, obtain short representatives at every type in
every reaching occurrence. The polynomial is uniform in the words,
contexts, and labels. -/
theorem minimum_reduction [Fintype N] [Fintype S] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (sub : PositiveWordSubst G.lang s) {T : ℕ} (hT : 1≤T)
    (hShort : HasShort G T)
    (outside : ∀ {Y} (p : G.Parse Y),
      ¬liftedIdeal K (extendTyping s (ofList p.yield)) →
      ∃ w : List A, w≠[] ∧ w.length≤T ∧
        extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
        WordDist G.lang (ofList p.yield) (ofList w))
    {Y : N} (c : ParseContext G X Y) (hY : Y ∈ G.initial) (p : G.Parse X) :
    ∃ w : List A, w≠[] ∧
      w.length≤minimumCost (Fintype.card N) (Fintype.card S+1) (Nat.card K.carrier) T ∧
      extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      WordDist G.lang (ofList p.yield) (ofList w) := by
  classical
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  let t := extendTyping s
  let Realized (U : N) (m : WithOne S) := ∃ q : G.Parse U, t (ofList q.yield)=m
  have chooseLit (U : N) (m : WithOne S) (h : Realized U m) (hm : ¬liftedIdeal K m) :
      ∃ w : List A, w≠[] ∧ w.length≤T ∧ t (ofList w)=m ∧
        ∃ q : G.Parse U, t (ofList q.yield)=m ∧ WordDist G.lang (ofList q.yield) (ofList w) := by
    obtain ⟨q,hq⟩ := h
    obtain ⟨w,hw,hl,ht,hd⟩ := outside q (hq ▸ hm)
    exact ⟨w,hw,hl,ht.trans hq,q,hq,hd⟩
  let picked (U : N) (m : WithOne S) (h : Realized U m) (hm : ¬liftedIdeal K m) :=
    Classical.choose (chooseLit U m h hm)
  have hPicked (U : N) (m : WithOne S) (h : Realized U m) (hm : ¬liftedIdeal K m) :=
    Classical.choose_spec (chooseLit U m h hm)
  let R : Rules N A := fun U w => ∃ (m : WithOne S) (h : Realized U m) (hm : ¬liftedIdeal K m), w=picked U m h hm
  have safe : DistSafe G t R := by
    rintro U _ ⟨m,h,hm,rfl⟩ _
    obtain ⟨_,_,he,q,hq,hd⟩ := hPicked U m h hm
    exact ⟨q,hd,hq.trans he.symm⟩
  have litLen {U w} (hw : R U w) : w.length≤T := by
    obtain ⟨m,h,hm,rfl⟩ := hw
    exact (hPicked U m h hm).2.1
  have exShort {U} (q : Deriv G R U) : ∃ z : Deriv G R U, z.yield.length≤T := by
    obtain ⟨u,_,_⟩ := q.restore_dist t safe
    obtain ⟨v,hv⟩ := hShort u
    exact ⟨.lift v,by simpa using hv⟩
  let short : Deriv.Short G R T := fun q => ⟨Classical.choose (exShort q),Classical.choose_spec (exShort q)⟩
  have mustIn {U} (q : Deriv G R U) (hb : q.Best t) (hl : T<q.yield.length) :
      liftedIdeal K (q.eval t) := by
    by_contra hout
    obtain ⟨z,_,he⟩ := q.restore_dist t safe
    let m := q.eval t
    have h : Realized U m := ⟨z,he⟩
    obtain ⟨hn,hs,he',_⟩ := hPicked U m h hout
    let w : Deriv G R U := .lit ⟨m,h,hout,rfl⟩ hn
    have htype : w.eval t=q.eval t := he'
    exact (not_le_of_gt hl) ((hb.shortest w htype).trans hs)
  obtain ⟨q,hq,hbest⟩ := (Deriv.lift (R:=R) p).exists_best t
  have hLen := q.length_of_bounded_frontiers short hT litLen (q.best_width K t short mustIn hbest)
  have hHt := hbest.height_le
  have hcard : Fintype.card (WithOne S)=Fintype.card S+1 := Fintype.card_option
  rw [hcard] at hHt
  have hLong : q.yield.length≤minimumCost (Fintype.card N) (Fintype.card S+1) (Nat.card K.carrier) T := by
    refine hLen.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _))
    change 2*(2*(Nat.card K.carrier)^2)*q.height ≤
      4*(Nat.card K.carrier)^2*(Fintype.card N*(Fintype.card S+1))
    rw [← Nat.mul_assoc 2 2]
    exact Nat.mul_le_mul_left (4*(Nat.card K.carrier)^2) hHt
  obtain ⟨v,hd,hv⟩ := q.restore_dist t safe
  have hq' : q.eval t=t (ofList p.yield) := by simpa [Deriv.eval] using hq
  have hType := hv.trans hq'
  have same := wordSubst_extendTyping sub hType.symm
    ⟨ofList c.prefixWord,ofList c.suffixWord,c.plug_mem_lang hY p,c.plug_mem_lang hY v⟩
  exact ⟨q.yield,q.yield_ne_nil,hLong,hq',same.trans hd⟩

end P11.FixedTyping.BinaryCFG.LiteralExtension
