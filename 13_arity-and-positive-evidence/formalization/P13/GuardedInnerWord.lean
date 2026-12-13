import P13.InnerChange

/-! Two remaining geometric ingredients for the site's short
replacement: a genuine inner grid window fits, and any chosen
middle change yields a protected common factor without losing
the bound on its image rank. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Finite S]
variable {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

theorem GuardedFrame.inner_grid {a : List A} {R base B : ℕ}
    (g : GuardedFrame p Y a R base) (ha : 0<a.length)
    (hw : a.length*(B+2)≤g.frame.width) :
    ∃ K : ℕ, K+B≤R ∧ g.frame.site.context.prefixWord.length<base+K*a.length ∧
      base+(K+B)*a.length≤g.frame.site.context.prefixWord.length+g.frame.width := by
  let b := a.length
  let k := g.frame.offset/b+1
  have hd : g.frame.offset%b+b*(g.frame.offset/b)=g.frame.offset := Nat.mod_add_div _ _
  have hr : g.frame.offset%b<b := Nat.mod_lt _ ha
  rw [show b*(g.frame.offset/b)=g.frame.offset/b*b by exact Nat.mul_comm _ _] at hd
  have hStep : g.frame.offset<k*b ∧ k*b≤g.frame.offset+b := by
    dsimp only [k]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hWide : B*b+2*b≤g.frame.width := by
    rwa [Nat.mul_add,Nat.mul_comm b B,Nat.mul_comm b 2] at hw
  have hPos : g.frame.site.context.prefixWord.length=base+g.frame.offset := by
    unfold FramedSite.offset
    have hL := g.frame.insideLeft
    omega
  have hR : g.frame.offset+g.frame.width+g.frame.paddedRight+b≤R*b := g.rightGuard
  have hend : (k+B)*b≤g.frame.offset+g.frame.width := by
    rw [Nat.add_mul]
    omega
  refine ⟨k,Nat.le_of_mul_le_mul_right (hend.trans (by omega)) ha,?_,?_⟩
  · rw [hPos]; exact Nat.add_lt_add_left hStep.1 _
  · rw [hPos]
    change base+(k+B)*b≤base+g.frame.offset+g.frame.width
    omega

theorem ParseChange.local_alt {q : Parse G Y} {l r T : ℕ}
    (w : ParseChange q l r) (short : ShortChoice G T)
    (hlr : l≤r) (hr : r≤q.yield.length) :
    ∃ (alt : Parse G Y) (u v : List A),
      alt.yield=u++w.factor++v ∧ u.length≤(2*q.height+1)*T ∧ v.length≤(2*q.height+1)*T := by
  obtain ⟨u,hu⟩ := ParseChange.factor_short q short (l:=0) (r:=l) (Nat.zero_le _) (hlr.trans hr)
  obtain ⟨v,hv⟩ := ParseChange.factor_short q short (l:=r) (r:=q.yield.length) hr le_rfl
  let full := (u.append w (Nat.zero_le _) hlr).append v (Nat.zero_le _) hr
  obtain ⟨alt,hAlt⟩ := full.derives short
  rw [full.result_split (Nat.zero_le _)] at hAlt
  simp only [List.take_zero,List.nil_append,List.drop_length,List.append_nil,full,ParseChange.factor_append] at hAlt
  exact ⟨alt,u.factor,v.factor,hAlt,hu,hv⟩

theorem ParseContext.focus_height_le (C : ParseContext G Y X) (q : Parse G Y) :
    q.height≤(C.plug q).height := by
  induction C with
  | hole => exact le_rfl
  | unit _ C ih => exact ih.trans (Nat.le_succ _)
  | left _ C v ih => exact ih.trans ((le_max_left _ _).trans (Nat.le_succ _))
  | right _ v C ih => exact ih.trans ((le_max_right _ _).trans (Nat.le_succ _))

theorem GuardedFrame.short_word
    (s : PosWord A →ₙ* S) (a : PosWord A) (idem : s a*s a=s a)
    {R base lo hi budget T : ℕ} (short : ShortChoice G T)
    (g : GuardedFrame p Y a.val.toList R base)
    (w : WindowChange p lo hi budget)
    (hl : g.frame.site.context.prefixWord.length<lo)
    (hr : hi≤g.frame.site.context.prefixWord.length+g.frame.width) :
    ∃ (alt : Parse G Y) (z : PosWord A),
      z.val.toList=paddedReplacement g.frame alt ∧
      z.val.length≤budget+2*((2*p.height+1)*T)+4*a.val.length ∧
      s a*s z=s z ∧ s z*s a=s z ∧
      (ImageReturn.image (s z : WithOne S)).ncard≤w.imageRank s := by
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let q := g.frame.site.before
  let C := g.frame.site.context
  let L := C.prefixWord.length
  have hC : C.plug q=p := g.frame.site.original
  have hq : q.height≤p.height := hC ▸ ParseContext.focus_height_le C q
  have hw₁ : L<w.l := hl.trans_le w.ge
  have hw₂ : w.r≤L+q.yield.length := w.le.trans hr
  obtain ⟨v,hv⟩ := w.change.restrict_to_context C hC hw₁ hw₂ w.lt.le
  obtain ⟨alt,u,t,hAlt,hu,ht⟩ := v.local_alt short (Nat.sub_le_sub_right w.lt.le _)
    (by omega : w.r-L≤q.yield.length)
  let za := paddedReplacement g.frame alt
  have hz : za≠[] := by
    have hh : 0<a.val.toList.length := hb
    intro h
    have hLen := congrArg List.length h
    simp only [za,paddedReplacement,List.length_append,List.length_nil] at hLen
    omega
  let z : PosWord A := ⟨FreeMonoid.ofList za,fun h => hz (congrArg FreeMonoid.toList h)⟩
  have hm : z.val.toList=za := rfl
  have hL : z.val.length≤budget+2*((2*p.height+1)*T)+4*b := by
    change za.length≤_
    have hsL := Nat.mod_lt g.frame.offset hb
    have hsR := Nat.mod_lt (a.val.toList.length-(g.frame.offset+g.frame.width)%a.val.toList.length) hb
    have pL : (slice (powerWord a.val.toList R) (g.frame.offset-g.frame.paddedLeft) g.frame.paddedLeft).length≤b := by
      unfold slice
      exact (List.length_take_le _ _).trans hsL.le
    have pR : (slice (powerWord a.val.toList R) (g.frame.offset+g.frame.width) g.frame.paddedRight).length≤b := by
      unfold slice FramedSite.paddedRight padRight
      exact (List.length_take_le _ _).trans hsR.le
    have hbudget := w.short
    rw [hv] at hAlt
    have hLC : alt.yield.length≤budget+2*((2*p.height+1)*T) := by
      have hT : (2*q.height+1)*T≤(2*p.height+1)*T := by gcongr
      rw [hAlt,List.length_append,List.length_append]
      omega
    simp only [za,paddedReplacement,FramedSite.replacement,List.length_append]
    change b+(_+alt.yield.length+_)+b≤_
    omega
  have hzType := extendTyping_pos s z
  have haType := extendTyping_pos s a
  have hvType := extendTyping_pos s w.word
  have hspell : z.val=a.val*FreeMonoid.ofList (g.frame.replacement alt)*a.val := by
    simp only [z,za,paddedReplacement,FreeMonoid.ofList_append,FreeMonoid.ofList_toList]
  have hId : (s a : WithOne S)*(s a : WithOne S)=(s a : WithOne S) := by
    exact_mod_cast idem
  have hZ : (s z : WithOne S)=(s a : WithOne S)*extendTyping s (FreeMonoid.ofList (g.frame.replacement alt))*(s a : WithOne S) := by
    rw [←hzType,hspell,map_mul,map_mul,haType]
  refine ⟨alt,z,hm,hL,?_,?_,?_⟩
  · apply WithOne.coe_inj.mp
    simp only [WithOne.coe_mul,hZ,←mul_assoc,hId]
  · apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,hZ,mul_assoc _ (s a : WithOne S),hId]
  · have hSplit : g.frame.replacement alt=
        (slice (powerWord a.val.toList R) (g.frame.offset-g.frame.paddedLeft) g.frame.paddedLeft++u)++
        w.change.factor++(t++slice (powerWord a.val.toList R) (g.frame.offset+g.frame.width) g.frame.paddedRight) := by
      unfold FramedSite.replacement
      rw [hAlt,hv]
      simp only [List.append_assoc]
    rw [hZ,hSplit,FreeMonoid.ofList_append,FreeMonoid.ofList_append,map_mul,map_mul]
    have hwp : FreeMonoid.ofList w.change.factor=w.word.val := rfl
    rw [hwp,hvType]
    let L' := (s a : WithOne S) * extendTyping s
      (FreeMonoid.ofList (slice (powerWord a.val.toList R) (g.frame.offset-g.frame.paddedLeft) g.frame.paddedLeft++u))
    let R' := extendTyping s
      (FreeMonoid.ofList (t++slice (powerWord a.val.toList R) (g.frame.offset+g.frame.width) g.frame.paddedRight))
    have hlen := ImageReturn.image_ncard_mul_le (L'*(s w.word : WithOne S)) R'
    have hLast := ImageReturn.image_ncard_mul_le ((L'*(s w.word : WithOne S))*R') (s a : WithOne S)
    have hFirst := (ImageReturn.image_ncard_mul_le L' (s w.word : WithOne S)).2
    have h := hLast.1.trans (hlen.1.trans hFirst)
    simpa only [L',R',WindowChange.imageRank,mul_assoc] using h

end P13.OneHole
