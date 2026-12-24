import P13.ShortPowers

/-! Lemma "Short powers" of the edition of 25 December 2026: disjoint
windows of equal width, one long subtree in each, one derivation used in
all windows with the same label and roundings, and "Few places". -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Transient

variable {A N S : Type*} [Semigroup S] [Fintype S] {G : BinaryCFG N A} {X : N} {p : Parse G X}

omit [Fintype S] in
theorem ideal_absorb (I : MinimalIdeal S) {x y : S} (hy : y∈I.carrier) (u v : WithOne S)
    (h : (x : WithOne S)=u*y*v) : x∈I.carrier := by
  rcases u with _|u
  · rcases v with _|v
    · have h1 : (x : WithOne S)=y := h.trans (by
        change (1 : WithOne S)*y*1=y
        rw [one_mul,mul_one])
      rwa [WithOne.coe_inj.mp h1]
    · have h1 : (x : WithOne S)=((y*v : S) : WithOne S) := h.trans (by
        change (1 : WithOne S)*y*(v : WithOne S)=_
        rw [one_mul,WithOne.coe_mul])
      rw [WithOne.coe_inj.mp h1]
      exact I.mul_mem_right hy
  · rcases v with _|v
    · have h1 : (x : WithOne S)=((u*y : S) : WithOne S) := h.trans (by
        change (u : WithOne S)*y*1=_
        rw [mul_one,WithOne.coe_mul])
      rw [WithOne.coe_inj.mp h1]
      exact I.mul_mem_left hy
    · have h1 : (x : WithOne S)=((u*y*v : S) : WithOne S) := h.trans (by
        change (u : WithOne S)*y*(v : WithOne S)=_
        rw [WithOne.coe_mul,WithOne.coe_mul])
      rw [WithOne.coe_inj.mp h1]
      exact I.mul_mem_right (I.mul_mem_left hy)

/-- Shorten both sides of a change inside one node. -/
theorem inner_replacement {Y : N} (q : Parse G Y) {l r T H : ℕ} (short : ShortChoice G T)
    (hH : (2*q.height+1)*T≤H) (d : ParseChange q l r) (hlr : l≤r) (hr : r≤q.yield.length) :
    ∃ (alt : Parse G Y) (u v : List A), alt.yield=u++d.factor++v ∧ u.length≤H ∧ v.length≤H := by
  obtain ⟨f,hf⟩ := ParseChange.factor_short q short (l:=0) (r:=l) (Nat.zero_le _) (hlr.trans hr)
  obtain ⟨g,hg⟩ := ParseChange.factor_short q short (l:=r) (r:=q.yield.length) hr le_rfl
  let all := (f.append d (Nat.zero_le _) hlr).append g (Nat.zero_le _) hr
  obtain ⟨alt,ha⟩ := all.derives short
  refine ⟨alt,f.factor,g.factor,?_,hf.trans hH,hg.trans hH⟩
  rw [ha,all.result_split (Nat.zero_le _)]
  simp only [all,ParseChange.factor_append,List.take_zero,List.nil_append,List.drop_length,
    List.append_nil]

/-- The word that replaces a window: one copy and the left rounding, the
new yield, and the right rounding. -/
def siteWord (a : PosWord A) (ν δ η : ℕ) (w : List A) : Word A :=
  FreeMonoid.ofList (slice (powerWord a.val.toList ν) 0 (a.val.length+δ)++w++
    slice (powerWord a.val.toList ν) η (a.val.length-η))

/-- A window with the label Y and the roundings δ,η. -/
def WindowSite (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (p : Parse G X) (a : PosWord A)
    (base ν K W cap : ℕ) (Y : N) (δ η : Fin a.val.length) (lo hi : ℕ) : Prop :=
  K≤lo ∧ lo<hi ∧ hi≤K+W ∧
    (∀ alt : Parse G Y, Realizes p base a.val.length lo hi (siteWord a ν δ η alt.yield)) ∧
    ∃ (alt : Parse G Y) (y : PosWord A) (u v : List A), alt.yield=u++y.val.toList++v ∧
      alt.yield.length≤cap ∧ s y∈I.carrier

set_option maxHeartbeats 1000000 in
theorem window_site (I : MinimalIdeal S) (hX : X∈G.initial)
    (s : PosWord A →ₙ* S) (hF : FibreCondition I s) (a : PosWord A) (idem : s a*s a=s a)
    {ν T h : ℕ} (hT : Tight G.lang s a ν) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    (short : ShortChoice G T) (hh : p.height≤h) (K : ℕ) :
    let b := a.val.length
    let Λ := (2*h+1)*T
    let B := idealCopies S b Λ
    let W := 4+(2*h+1)*(B+2)
    K+W≤ν → ∃ (Y : N) (δ η : Fin a.val.length) (lo hi : ℕ),
      WindowSite I s p a pre.length ν K W (B*b+2*Λ) Y δ η lo hi := by
  intro b Λ B W hK
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let base := pre.length
  let P := powerWord a.val.toList ν
  have hPlen : P.length=ν*b := powerWord_length _ _
  have hYield : p.yield.length=base+ν*b+post.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    rfl
  have piece {x y : ℕ} (hxy : x≤y) (hy : y≤ν*b) :
      (ParseChange.unchanged p (base+x) (base+y)).factor=slice P x (y-x) := by
    rw [ParseChange.unchanged_factor,Nat.add_sub_add_left,hWord]
    exact slice_middle pre P post (by rw [hPlen]; omega)
  let J := (2*h+1)*(B+2)
  have hJ : W=4+J := rfl
  have hcut : (K+2+J)*b≤ν*b := Nat.mul_le_mul_right b (by omega)
  have hlong : (2*p.height+1)*((B+2)*b-1)<(base+(K+2+J)*b)-(base+(K+2)*b) := by
    have h1 : (2*p.height+1)*((B+2)*b-1)≤(2*h+1)*((B+2)*b-1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 0<(B+2)*b := Nat.mul_pos (by omega) hb
    have h3 : (2*h+1)*((B+2)*b-1)<(2*h+1)*((B+2)*b) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h4 : (2*h+1)*((B+2)*b)=J*b := (Nat.mul_assoc _ _ _).symm
    have h5 : (K+2+J)*b=(K+2)*b+J*b := Nat.add_mul _ _ _
    omega
  obtain ⟨Y,c,q,hplug,ho,he,hw⟩ := interval_subtree p ((B+2)*b-1) (base+(K+2)*b)
    (base+(K+2+J)*b) (by rw [hYield]; omega) hlong
  obtain ⟨x,hx⟩ : ∃ x, c.prefixWord.length=base+x := ⟨c.prefixWord.length-base,by omega⟩
  let w := q.yield.length
  let e := x+w
  have hxK : (K+2)*b≤x := by omega
  have heK : e≤(K+2+J)*b := by dsimp only [e,w]; omega
  have hwB : (B+2)*b≤w := by
    have h2 : 0<(B+2)*b := Nat.mul_pos (by omega) hb
    dsimp only [w]; omega
  let lo := x/b
  let hi := e/b
  let δ := x%b
  let η := e%b
  have hxe : x=lo*b+δ := by
    have := Nat.mod_add_div x b
    rw [Nat.mul_comm] at this
    dsimp only [lo,δ]; omega
  have hee : e=hi*b+η := by
    have := Nat.mod_add_div e b
    rw [Nat.mul_comm] at this
    dsimp only [hi,η]; omega
  have hδ : δ<b := Nat.mod_lt _ hb
  have hη : η<b := Nat.mod_lt _ hb
  have hloK : K+2≤lo := (Nat.le_div_iff_mul_le hb).mpr hxK
  have hhiK : hi≤K+2+J := by
    have := Nat.div_le_div_right (c:=b) heK
    rwa [Nat.mul_div_cancel _ hb] at this
  have hgap : lo+(B+2)≤hi := by
    have h1 : (lo+(B+2))*b<(hi+1)*b := by
      rw [Nat.add_mul lo,Nat.add_mul hi,Nat.one_mul]
      dsimp only [e] at hee
      omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h1)
  obtain ⟨m,hm⟩ : ∃ m, lo=m+1 := ⟨lo-1,by omega⟩
  have hmb : lo*b=m*b+b := by rw [hm,Nat.succ_mul]
  have hhb : (hi+1)*b=hi*b+b := Nat.succ_mul _ _
  have hhν : (hi+1)*b≤ν*b := Nat.mul_le_mul_right b (by omega)
  have hbν : b≤ν*b := Nat.le_mul_of_pos_left b (by omega)
  have h2b : 2*b≤ν*b := Nat.mul_le_mul_right b (by omega)
  refine ⟨Y,⟨δ,hδ⟩,⟨η,hη⟩,m,hi+1,by omega,by omega,by omega,?_,?_⟩
  · intro alt
    have hg := graft c q alt hplug
    rw [hx,Nat.add_assoc] at hg
    obtain ⟨d,hd⟩ := hg
    let d1 := ParseChange.unchanged p (base+m*b) (base+x)
    let d3 := ParseChange.unchanged p (base+e) (base+(hi+1)*b)
    have l1 : base+m*b≤base+x := by omega
    have l2 : base+x≤base+e := by dsimp only [e]; omega
    have l3 : base+e≤base+(hi+1)*b := by omega
    refine ⟨(d1.append d l1 l2).append d3 (l1.trans l2) l3,?_⟩
    rw [ParseChange.factor_append,ParseChange.factor_append,hd]
    have f1 : d1.factor=slice P 0 (b+δ) := by
      rw [show d1.factor=_ from piece (by omega) (by omega),show x-m*b=b+δ by omega]
      apply slice_same_phase
      · change m*b+(b+δ)≤ν*b; omega
      · change 0+(b+δ)≤ν*b; omega
      · change m*b%b=0%b
        rw [Nat.mul_mod_left,Nat.zero_mod]
    have f3 : d3.factor=slice P η (b-η) := by
      rw [show d3.factor=_ from piece (by omega) hhν,show (hi+1)*b-e=b-η by omega]
      apply slice_same_phase
      · change e+(b-η)≤ν*b; omega
      · change η+(b-η)≤ν*b; omega
      · change e%b=e%b%b
        rw [Nat.mod_mod]
    rw [f1,f3]
    rfl
  · let r := hi-(lo+1)
    have hr : lo+1+r=hi := by dsimp only [r]; omega
    have hAb : (lo+1)*b=lo*b+b := Nat.succ_mul _ _
    have hAC : (lo+1)*b≤hi*b := Nat.mul_le_mul_right b (by omega)
    let left := (ParseChange.unchanged p (base+x) (base+(lo+1)*b)).factor
    let right := (ParseChange.unchanged p (base+hi*b) (base+e)).factor
    have hq : q.yield=left++powerWord a.val.toList r++right := by
      have h1 : (ParseChange.unchanged p (base+x) (base+e)).factor=q.yield := by
        have hy : p.yield=c.prefixWord++q.yield++c.suffixWord := by rw [←hplug,c.plug_yield]
        rw [ParseChange.unchanged_factor,Nat.add_sub_add_left,hy,←hx]
        have h2 := slice_middle c.prefixWord q.yield c.suffixWord (i:=0) (k:=w) (by simp [w])
        rw [Nat.add_zero] at h2
        rw [show e-x=w by dsimp only [e]; omega,h2]
        simp only [slice,List.drop_zero,w,List.take_length]
      have h3 := unchanged_aligned_power p pre a.val.toList post ν (lo+1) r hWord (by omega)
      rw [hr] at h3
      rw [←h1,unchanged_factor_append p (show base+x≤base+(lo+1)*b by omega) (by omega),
        unchanged_factor_append p (show base+(lo+1)*b≤base+hi*b by omega) (by omega),←List.append_assoc]
      congr 2
    have hqh : (2*q.height+1)*T≤Λ := by
      have := plug_height c q
      rw [hplug] at this
      exact Nat.mul_le_mul_right T (by omega)
    obtain ⟨y,⟨d,hd⟩,hylen,hyI⟩ := short_change_minimal (p:=q) I c hX s hF a idem hT left right hq
      (by omega) short hqh (K:=0) (by change 0+B≤r; dsimp only [r]; omega)
    have hdr : left.length+(0+B)*b≤q.yield.length := by
      rw [hq,List.length_append,List.length_append,powerWord_length]
      have : (0+B)*b≤r*b := Nat.mul_le_mul_right b (by dsimp only [r]; omega)
      change left.length+(0+B)*b≤left.length+r*b+right.length
      omega
    obtain ⟨alt,u,v,ha,hu,hv⟩ := inner_replacement q short hqh d
      (Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.zero_le _)) _) hdr
    have hd' : d.factor=y.val.toList := congrArg FreeMonoid.toList hd
    refine ⟨alt,y,u,v,by rw [ha,hd'],?_,hyI⟩
    rw [ha,hd',List.length_append,List.length_append]
    have hyl : y.val.toList.length<B*b := hylen
    omega

/-- Constants depend only on |S| and |w|. -/
def powerConstant (S : Type*) [Fintype S] (b : ℕ) : ℕ :=
  let k := Fintype.card S
  let q := idealBlocks S
  let c₄ := 5*((k+1)*(4*q*b+3*b+3))+3
  3*((4+3*(4*q+2))*((2*k+3*k^2*c₄^2)*b^2+1))+2

private theorem collect_budget {ν U W m h n Λ B k q b F M : ℕ} (hΛ : 1≤Λ) (hh : 1≤h) (hn : 1≤n)
    (hν : ν≤3*U+2) (hU : U<W*(m+1)) (hW : W=4+(2*h+1)*(B+2)) (hB : B≤4*q*Λ)
    (hF : F=B*b+2*Λ+3*b) (hM : M=2*k+k^2*(3*n*(5*((k+1)*(F+Λ))+2*Λ+1)^2))
    (hm : m≤M*(n*(b*b))) :
    ν≤(3*((4+3*(4*q+2))*((2*k+3*k^2*(5*((k+1)*(4*q*b+3*b+3))+3)^2)*b^2+1))+2)*(h*n^2*Λ^3) := by
  let c₄ := 5*((k+1)*(4*q*b+3*b+3))+3
  let c₅ := 2*k+3*k^2*c₄^2
  let c₁ := 4+3*(4*q+2)
  have hhΛ : 1≤h*Λ := Nat.mul_pos hh hΛ
  have w1 : W≤c₁*(h*Λ) := by
    have h1 : 2*h+1≤3*h := by omega
    have h2 : B+2≤(4*q+2)*Λ := by rw [Nat.add_mul]; omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : 3*h*((4*q+2)*Λ)=3*(4*q+2)*(h*Λ) := by ring
    rw [h4] at h3
    rw [hW,show c₁*(h*Λ)=4*(h*Λ)+3*(4*q+2)*(h*Λ) from Nat.add_mul _ _ _]
    omega
  have f1 : F+Λ≤(4*q*b+3*b+3)*Λ := by
    have h1 := Nat.mul_le_mul_right b hB
    have h2 : 3*b≤3*b*Λ := Nat.le_mul_of_pos_right _ hΛ
    have h3 : (4*q*b+3*b+3)*Λ=4*q*Λ*b+3*b*Λ+3*Λ := by ring
    rw [h3,hF]
    omega
  have l1 : 5*((k+1)*(F+Λ))+2*Λ+1≤c₄*Λ := by
    have h1 := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left (k+1) f1)
    have h2 : c₄*Λ=5*((k+1)*((4*q*b+3*b+3)*Λ))+3*Λ := by dsimp only [c₄]; ring
    rw [h2]
    omega
  have hnΛ : 1≤n*Λ^2 := Nat.mul_pos hn (pow_pos hΛ 2)
  have m1 : M≤c₅*(n*Λ^2) := by
    have h1 := Nat.mul_le_mul_left (k^2) (Nat.mul_le_mul_left (3*n) (Nat.pow_le_pow_left l1 2))
    have h2 : 2*k≤2*k*(n*Λ^2) := Nat.le_mul_of_pos_right _ hnΛ
    have h3 : c₅*(n*Λ^2)=2*k*(n*Λ^2)+k^2*(3*n*(c₄*Λ)^2) := by dsimp only [c₅]; ring
    rw [h3,hM]
    omega
  have hn2 : 1≤n^2*Λ^2 := Nat.mul_pos (pow_pos hn 2) (pow_pos hΛ 2)
  have m2 : m+1≤(c₅*b^2+1)*(n^2*Λ^2) := by
    have h1 := hm.trans (Nat.mul_le_mul_right _ m1)
    have h2 : c₅*(n*Λ^2)*(n*(b*b))=c₅*b^2*(n^2*Λ^2) := by ring
    rw [h2] at h1
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have u1 : U≤c₁*(c₅*b^2+1)*(h*n^2*Λ^3) := by
    have h1 := hU.le.trans (Nat.mul_le_mul w1 m2)
    have h2 : c₁*(h*Λ)*((c₅*b^2+1)*(n^2*Λ^2))=c₁*(c₅*b^2+1)*(h*n^2*Λ^3) := by ring
    rwa [h2] at h1
  have hone : 1≤h*n^2*Λ^3 := Nat.mul_pos (Nat.mul_pos hh (pow_pos hn 2)) (pow_pos hΛ 3)
  change ν≤(3*(c₁*(c₅*b^2+1))+2)*(h*n^2*Λ^3)
  rw [Nat.add_mul,Nat.mul_assoc 3]
  omega

set_option maxHeartbeats 1000000 in
/-- Lemma "Short powers": ν=O(H N² Λ³) for a power inside a slot of a
shortest completion, with Λ=(2H+1)T and H any bound on the height. -/
theorem short_power_bound [Fintype N] (I : MinimalIdeal S) (hX : X∈G.initial)
    (s : PosWord A →ₙ* S) (hF : FibreCondition I s) (hSub : SubOne G.lang s)
    (a : PosWord A) (idem : s a*s a=s a) {ν T h : ℕ} (hTight : Tight G.lang s a ν)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    (short : ShortChoice G T) (hT : 0<T) (hh : p.height≤h) :
    ν≤powerConstant S a.val.length*(h*(Fintype.card N)^2*((2*h+1)*T)^3) := by
  classical
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let Λ := (2*h+1)*T
  let B := idealCopies S b Λ
  let W := 4+(2*h+1)*(B+2)
  let U := ν/3
  let m := U/W
  let cap := B*b+2*Λ
  let F := B*b+2*Λ+3*b
  let k := Fintype.card S
  let n := Fintype.card N
  let M := 2*k+k^2*(3*n*(5*((k+1)*(F+Λ))+2*Λ+1)^2)
  have hW : 0<W := by dsimp only [W]; omega
  have hU3 : 3*U≤ν := by dsimp only [U]; omega
  have hmW : m*W≤U := Nat.div_mul_le_self U W
  have hΛ : 1≤Λ := Nat.mul_pos (by omega) hT
  letI : Nonempty N := ⟨X⟩
  -- one site in each window
  have site (i : ℕ) : ∃ t : N×Fin b×Fin b×ℕ×ℕ, i<m →
      WindowSite I s p a pre.length ν (2*U+i*W) W cap t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    by_cases hi : i<m
    · have h1 : (i+1)*W≤m*W := Nat.mul_le_mul_right W hi
      rw [Nat.succ_mul] at h1
      obtain ⟨Y,δ,η,lo,hi',h2⟩ := window_site I hX s hF a idem hTight pre post hWord short hh
        (2*U+i*W) (by change 2*U+i*W+W≤ν; omega)
      exact ⟨(Y,δ,η,lo,hi'),fun _ => h2⟩
    · exact ⟨(X,⟨0,hb⟩,⟨0,hb⟩,0,0),fun h => (hi h).elim⟩
  choose t ht using site
  let key (i : ℕ) : N×Fin b×Fin b := ((t i).1,(t i).2.1,(t i).2.2.1)
  have fibre (κ : N×Fin b×Fin b) : ((Finset.range m).filter fun i => key i=κ).card≤M := by
    let D := (Finset.range m).filter fun i => key i=κ
    rcases D.eq_empty_or_nonempty with hD|⟨i₀,hi₀⟩
    · change D.card≤M
      rw [hD]
      exact Nat.zero_le _
    have data (i : ℕ) (hi : i∈D) : i<m ∧
        WindowSite I s p a pre.length ν (2*U+i*W) W cap κ.1 κ.2.1 κ.2.2 (t i).2.2.2.1 (t i).2.2.2.2 := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
      have h3 := ht i (Finset.mem_range.mp h1)
      have e1 : (t i).1=κ.1 := congrArg Prod.fst h2
      have e2 : (t i).2.1=κ.2.1 := congrArg (fun x => x.2.1) h2
      have e3 : (t i).2.2.1=κ.2.2 := congrArg (fun x => x.2.2) h2
      rw [e1,e2,e3] at h3
      exact ⟨Finset.mem_range.mp h1,h3⟩
    obtain ⟨hi₀m,_,_,_,_,alt,y,u,v,ha,hal,hy⟩ := data i₀ hi₀
    let δ := κ.2.1.val
    let η := κ.2.2.val
    have hδ : δ<b := κ.2.1.isLt
    have hη : η<b := κ.2.2.isLt
    let zw := siteWord a ν δ η alt.yield
    have hν : 0<ν := by
      have h1 : 1*W≤m*W := Nat.mul_le_mul_right W (by omega)
      omega
    obtain ⟨ν',hν'⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
    obtain ⟨rest,hrest⟩ : ∃ rest, slice (powerWord a.val.toList ν) 0 (b+δ)=a.val.toList++rest := by
      refine ⟨(powerWord a.val.toList ν').take δ,?_⟩
      rw [hν']
      change ((a.val.toList++powerWord a.val.toList ν').drop 0).take (a.val.toList.length+δ)=_
      rw [List.drop_zero,List.take_append]
    have hz1 : zw=a.val*FreeMonoid.ofList (rest++alt.yield++slice (powerWord a.val.toList ν) η (b-η)) := by
      change FreeMonoid.ofList (slice (powerWord a.val.toList ν) 0 (b+δ)++alt.yield++
        slice (powerWord a.val.toList ν) η (b-η))=_
      rw [hrest]
      simp only [FreeMonoid.ofList_append,FreeMonoid.ofList_toList,mul_assoc]
    have hz2 : zw=FreeMonoid.ofList (slice (powerWord a.val.toList ν) 0 (b+δ)++u)*y.val*
        FreeMonoid.ofList (v++slice (powerWord a.val.toList ν) η (b-η)) := by
      change FreeMonoid.ofList (slice (powerWord a.val.toList ν) 0 (b+δ)++alt.yield++
        slice (powerWord a.val.toList ν) η (b-η))=_
      rw [ha]
      simp only [FreeMonoid.ofList_append,FreeMonoid.ofList_toList,mul_assoc]
    have hzne : zw≠1 := by
      intro h
      have h1 := congrArg FreeMonoid.length (hz1.symm.trans h)
      rw [FreeMonoid.length_mul,FreeMonoid.length_one] at h1
      change b+_=0 at h1
      omega
    let z : PosWord A := ⟨zw,hzne⟩
    have haz : s a*s z=s z := by
      apply WithOne.coe_inj.mp
      rw [WithOne.coe_mul,←extendTyping_pos s z]
      change (s a : WithOne S)*extendTyping s zw=extendTyping s zw
      rw [hz1,map_mul,extendTyping_pos,←mul_assoc,←WithOne.coe_mul,idem]
    have hzI : s z∈I.carrier := by
      apply ideal_absorb I hy (extendTyping s (FreeMonoid.ofList (slice (powerWord a.val.toList ν) 0 (b+δ)++u)))
        (extendTyping s (FreeMonoid.ofList (v++slice (powerWord a.val.toList ν) η (b-η))))
      rw [←extendTyping_pos s z,←extendTyping_pos s y,←map_mul,←map_mul]
      exact congrArg _ hz2
    have hzF : z.val.length≤F := by
      change (slice (powerWord a.val.toList ν) 0 (b+δ)++alt.yield++
        slice (powerWord a.val.toList ν) η (b-η)).length≤_
      rw [List.length_append,List.length_append]
      have h1 : (slice (powerWord a.val.toList ν) 0 (b+δ)).length≤b+δ := List.length_take_le _ _
      have h2 : (slice (powerWord a.val.toList ν) η (b-η)).length≤b-η := List.length_take_le _ _
      dsimp only [F]
      dsimp only [cap] at hal
      omega
    have hrange (i : ℕ) (hi : i<m) : i*W+W≤U := by
      have h1 : (i+1)*W≤m*W := Nat.mul_le_mul_right W hi
      rw [Nat.succ_mul] at h1
      omega
    refine few_places I s hSub a z idem haz hzI hX hTight pre post hWord hU3 short
      (H:=Λ) (Nat.mul_le_mul_right T (by omega)) D (fun i => (t i).2.2.2.1) (fun i => (t i).2.2.2.2)
      ?_ ?_ ?_ hzF
    · intro i hi
      obtain ⟨h1,h2,h3,h4,_⟩ := data i hi
      have := hrange i h1
      refine ⟨?_,h3,?_⟩
      · show 2*U≤(t i).2.2.2.1
        omega
      · show (t i).2.2.2.2≤3*U
        omega
    · intro i hi j hj hij
      obtain ⟨_,_,_,h4,_⟩ := data i hi
      obtain ⟨_,h5,_⟩ := data j hj
      have h6 : (i+1)*W≤j*W := Nat.mul_le_mul_right W hij
      rw [Nat.succ_mul] at h6
      change (t i).2.2.2.2≤(t j).2.2.2.1
      omega
    · intro i hi
      obtain ⟨_,_,_,_,h5,_⟩ := data i hi
      exact h5 alt
  have hm : m≤M*(n*(b*b)) := by
    have h1 := Finset.card_le_mul_card_image (f:=key) (Finset.range m) M (fun κ _ => fibre κ)
    rw [Finset.card_range] at h1
    refine h1.trans (Nat.mul_le_mul_left M ?_)
    have h2 := Finset.card_le_univ ((Finset.range m).image key)
    rwa [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at h2
  have hB : B≤4*idealBlocks S*Λ := by
    have h1 : Λ/b+3≤4*Λ := by
      have := Nat.div_le_self Λ b
      omega
    have h2 := Nat.mul_le_mul_left (idealBlocks S) h1
    have h3 : idealBlocks S*(4*Λ)=4*idealBlocks S*Λ := by ring
    rwa [h3] at h2
  have hUm : U<W*(m+1) := by
    have h1 := Nat.mod_add_div U W
    have h2 := Nat.mod_lt U hW
    rw [Nat.mul_add,Nat.mul_one]
    change U%W+W*m=U at h1
    omega
  exact collect_budget (F:=F) (M:=M) hΛ (p.height_pos.trans_le hh) Fintype.card_pos
    (by dsimp only [U]; omega) hUm rfl hB rfl rfl hm

end P13.OneHole
