import P13.CutRecords
import P13.PathBound

/-! Lemma "Short powers" of the edition of 25 December 2026 (evening):
blocks across the entire power, a long whole subtree in each, a short
change of its whole yield by the cut records, and the path count. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Transient

variable {A N S : Type*} [Semigroup S] {G : BinaryCFG N A} {X : N} {p : Parse G X}

/-- The whole yield of a subtree inside a power of a shortest slot is
minimal for its type. -/
theorem subtree_minimum {s : PosWord A →ₙ* S} (hSub : SubOne G.lang s) (hX : X∈G.initial) {T : ℕ}
    (short : ShortChoice G T) {Y : N} (c : ParseContext G Y X) (q : Parse G Y) {w u v : Word A}
    (hw : w=u*FreeMonoid.ofList q.yield*v) (hMin : SlotMinimum s G.lang w) :
    IntervalMinimum s q 0 q.yield.length := by
  intro d hd
  obtain ⟨alt,ha⟩ := d.derives short
  rw [d.result_split (Nat.zero_le _),List.take_zero,List.nil_append,List.drop_length,List.append_nil] at ha
  have hu : (ParseChange.unchanged q 0 q.yield.length).factor=q.yield := by
    rw [ParseChange.unchanged_factor,Nat.sub_zero]
    simp only [slice,List.drop_zero,List.take_length]
  have ht : extendTyping s (FreeMonoid.ofList alt.yield)=extendTyping s (FreeMonoid.ofList q.yield) := by
    have h : extendTyping s (FreeMonoid.ofList d.factor)=
        extendTyping s (FreeMonoid.ofList (ParseChange.unchanged q 0 q.yield.length).factor) := hd
    rw [hu] at h
    rw [ha]
    exact h
  let x : PosWord A := ⟨FreeMonoid.ofList q.yield,fun h => q.yield_ne_nil (congrArg FreeMonoid.toList h)⟩
  let y : PosWord A := ⟨FreeMonoid.ofList alt.yield,fun h => alt.yield_ne_nil (congrArg FreeMonoid.toList h)⟩
  have hxy : s x=s y := by
    apply WithOne.coe_inj.mp
    rw [←extendTyping_pos s x,←extendTyping_pos s y]
    exact ht.symm
  have hdist : WordDist G.lang (FreeMonoid.ofList q.yield) (FreeMonoid.ofList alt.yield) :=
    hSub (x:=x) (y:=y) hxy ⟨_,_,c.plug_mem_lang hX q,c.plug_mem_lang hX alt⟩
  rw [hw] at hMin
  have h := hMin.factor _ hdist ht
  change q.yield.length≤alt.yield.length at h
  rw [Nat.sub_zero,←ha]
  exact h

variable [Fintype S]

set_option maxHeartbeats 1000000 in
theorem path_window (I : MinimalIdeal S) (hX : X∈G.initial)
    (s : PosWord A →ₙ* S) (hF : FibreCondition I s) (hSub : SubOne G.lang s) (a : PosWord A)
    {ν T h : ℕ} (hSlot : SlotMinimum s G.lang (a.val^ν)) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    (short : ShortChoice G T) (hh : p.height≤h) (K : ℕ) :
    let b := a.val.length
    let Λ := (2*h+1)*T
    let D := recordCount S*(Λ+1)
    let W := 4+(2*h+1)*D
    K+W≤ν → ∃ (Y : N) (δ η : Fin b) (lo hi : ℕ),
      WindowSite I s p a pre.length ν K W (D+Λ) Y δ η lo hi := by
  intro b Λ D W hK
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
  have hD : 0 < D := Nat.mul_pos (by unfold recordCount; omega) (Nat.succ_pos _)
  let J := (2*h+1)*D
  have hJ : W=4+J := rfl
  have hcut : (K+2+J)*b≤ν*b := Nat.mul_le_mul_right b (by omega)
  have hlong : (2*p.height+1)*(D-1)<(base+(K+2+J)*b)-(base+(K+2)*b) := by
    have h1 : (2*p.height+1)*(D-1)≤(2*h+1)*(D-1) := Nat.mul_le_mul_right _ (by omega)
    have h3 : (2*h+1)*(D-1)<J := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h4 : J≤J*b := Nat.le_mul_of_pos_right J hb
    have h5 : (K+2+J)*b=(K+2)*b+J*b := Nat.add_mul _ _ _
    omega
  obtain ⟨Y,c,q,hplug,ho,he,hw⟩ := interval_subtree p (D-1) (base+(K+2)*b)
    (base+(K+2+J)*b) (by rw [hYield]; omega) hlong
  obtain ⟨x,hx⟩ : ∃ x, c.prefixWord.length=base+x := ⟨c.prefixWord.length-base,by omega⟩
  let w := q.yield.length
  let e := x+w
  have hxK : (K+2)*b≤x := by omega
  have heK : e≤(K+2+J)*b := by dsimp only [e,w]; omega
  have hwD : D≤w := by dsimp only [w]; omega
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
  have hgap : lo≤hi := Nat.div_le_div_right (by dsimp only [e]; omega)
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
  · have hq : q.yield=slice P x w := by
      have h1 : (ParseChange.unchanged p (base+x) (base+e)).factor=q.yield := by
        have hy : p.yield=c.prefixWord++q.yield++c.suffixWord := by rw [←hplug,c.plug_yield]
        rw [ParseChange.unchanged_factor,Nat.add_sub_add_left,hy,←hx]
        have h2 := slice_middle c.prefixWord q.yield c.suffixWord (i:=0) (k:=w) (by simp [w])
        rw [Nat.add_zero] at h2
        rw [show e-x=w by dsimp only [e]; omega,h2]
        simp only [slice,List.drop_zero,w,List.take_length]
      rw [←h1,piece (by dsimp only [e]; omega) (by omega)]
      rw [show e-x=w by dsimp only [e]; omega]
    have hsplit : a.val^ν=FreeMonoid.ofList (P.take x)*FreeMonoid.ofList q.yield*
        FreeMonoid.ofList ((P.drop x).drop w) := by
      have h1 : FreeMonoid.ofList P=a.val^ν := by
        rw [powerWord_ofList,FreeMonoid.ofList_toList]
      rw [←h1,hq,←FreeMonoid.ofList_append,←FreeMonoid.ofList_append]
      congr 1
      rw [List.append_assoc]
      change P=P.take x++((P.drop x).take w++(P.drop x).drop w)
      rw [List.take_append_drop,List.take_append_drop]
    have hqh : (2*q.height+1)*T≤Λ := by
      have := plug_height c q
      rw [hplug] at this
      exact Nat.mul_le_mul_right T (by omega)
    obtain ⟨d,y,hy,hyI,_,hdl⟩ := interval_change I s hF short hqh
      (subtree_minimum hSub hX short c q hsplit hSlot) le_rfl (by rw [Nat.zero_add]; exact hwD)
    obtain ⟨alt,ha⟩ := d.derives short
    rw [d.result_split (Nat.zero_le _),List.take_zero,List.nil_append,List.drop_length,List.append_nil] at ha
    refine ⟨alt,y,[],[],?_,by rw [ha]; exact hdl,hyI⟩
    rw [ha,List.nil_append,List.append_nil,hy]
    rfl

/-- Constants depend only on |S| and |w|. -/
def pathPowerConstant (S : Type*) [Fintype S] (b : ℕ) : ℕ :=
  (4+6*recordCount S)*(8*pathConstant S*
    (6*(Fintype.card S*(2*recordCount S+2+3*b))+1)^2*b^2+1)

private theorem path_budget {ν W m h n Λ D R k b F M C : ℕ} (hΛ : 1≤Λ) (hh : 1≤h) (hn : 1≤n)
    (hν : ν<W*(m+1)) (hW : W=4+(2*h+1)*D) (hD : D=R*(Λ+1))
    (hF : F=D+Λ+3*b) (hM : M=2*(C*(4*n*(6*(k*(F+Λ))+1)^2)))
    (hm : m≤M*(n*(b*b))) :
    ν≤(4+6*R)*(8*C*(6*(k*(2*R+2+3*b))+1)^2*b^2+1)*(h*n^2*Λ^3) := by
  let c₄ := 6*(k*(2*R+2+3*b))+1
  have hhΛ : 1≤h*Λ := Nat.mul_pos hh hΛ
  have d1 : D≤2*R*Λ := by
    rw [hD]
    calc
      R*(Λ+1) ≤ R*(2*Λ) := Nat.mul_le_mul_left R (by omega)
      _ = 2*R*Λ := by ring
  have w1 : W≤(4+6*R)*(h*Λ) := by
    have h3 := Nat.mul_le_mul (show 2*h+1≤3*h by omega) d1
    have h4 : 3*h*(2*R*Λ)=6*R*(h*Λ) := by ring
    rw [h4] at h3
    rw [hW,Nat.add_mul 4 (6*R)]
    omega
  have f1 : F+Λ≤(2*R+2+3*b)*Λ := by
    have h2 : 3*b≤3*b*Λ := Nat.le_mul_of_pos_right _ hΛ
    have h3 : (2*R+2+3*b)*Λ=2*R*Λ+2*Λ+3*b*Λ := by ring
    rw [h3,hF]
    omega
  have l1 : 6*(k*(F+Λ))+1≤c₄*Λ := by
    have h1 := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left k f1)
    have h2 : c₄*Λ=6*(k*((2*R+2+3*b)*Λ))+Λ := by dsimp only [c₄]; ring
    rw [h2]
    omega
  have m1 : M≤8*C*c₄^2*(n*Λ^2) := by
    have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (Nat.mul_le_mul_left (4*n) (Nat.pow_le_pow_left l1 2)))
    have h3 : 8*C*c₄^2*(n*Λ^2)=2*(C*(4*n*(c₄*Λ)^2)) := by ring
    rw [h3,hM]
    exact h1
  have hn2 : 1≤n^2*Λ^2 := Nat.mul_pos (pow_pos hn 2) (pow_pos hΛ 2)
  have m2 : m+1≤(8*C*c₄^2*b^2+1)*(n^2*Λ^2) := by
    have h1 := hm.trans (Nat.mul_le_mul_right _ m1)
    have h2 : 8*C*c₄^2*(n*Λ^2)*(n*(b*b))=8*C*c₄^2*b^2*(n^2*Λ^2) := by ring
    rw [h2] at h1
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have h1 := hν.le.trans (Nat.mul_le_mul w1 m2)
  have h2 : (4+6*R)*(h*Λ)*((8*C*c₄^2*b^2+1)*(n^2*Λ^2))=(4+6*R)*(8*C*c₄^2*b^2+1)*(h*n^2*Λ^3) := by ring
  rwa [h2] at h1

set_option maxHeartbeats 1000000 in
/-- Lemma "Short powers" by the path count: ν=O(H N² Λ³) for a power
inside a slot of a shortest completion, with Λ=(2H+1)T. -/
theorem path_power_bound [Fintype N] (I : MinimalIdeal S) (hX : X∈G.initial)
    (s : PosWord A →ₙ* S) (hF : FibreCondition I s) (hSub : SubOne G.lang s)
    (a : PosWord A) (idem : s a*s a=s a) {ν T h : ℕ} (hSlot : SlotMinimum s G.lang (a.val^ν))
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    (short : ShortChoice G T) (hT : 0<T) (hh : p.height≤h) :
    ν≤pathPowerConstant S a.val.length*(h*(Fintype.card N)^2*((2*h+1)*T)^3) := by
  classical
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let Λ := (2*h+1)*T
  let D₀ := recordCount S*(Λ+1)
  let W := 4+(2*h+1)*D₀
  let m := ν/W
  let cap := D₀+Λ
  let F := D₀+Λ+3*b
  let k := Fintype.card S
  let n := Fintype.card N
  let M := 2*(pathConstant S*(4*n*(6*(k*(F+Λ))+1)^2))
  have hW : 0<W := by dsimp only [W]; omega
  have hmW : m*W≤ν := Nat.div_mul_le_self ν W
  have hTight : Tight G.lang s a ν := hSlot.tight hSub idem
  have hΛ : 1≤Λ := Nat.mul_pos (by omega) hT
  letI : Nonempty N := ⟨X⟩
  -- one site in each window
  have site (i : ℕ) : ∃ t : N×Fin b×Fin b×ℕ×ℕ, i<m →
      WindowSite I s p a pre.length ν (i*W) W cap t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    by_cases hi : i<m
    · have h1 : (i+1)*W≤m*W := Nat.mul_le_mul_right W hi
      rw [Nat.succ_mul] at h1
      obtain ⟨Y,δ,η,lo,hi',h2⟩ := path_window I hX s hF hSub a hSlot pre post hWord short hh
        (i*W) (by change i*W+W≤ν; omega)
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
        WindowSite I s p a pre.length ν (i*W) W cap κ.1 κ.2.1 κ.2.2 (t i).2.2.2.1 (t i).2.2.2.2 := by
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
    have hrange (i : ℕ) (hi : i<m) : i*W+W≤ν := by
      have h1 : (i+1)*W≤m*W := Nat.mul_le_mul_right W hi
      rw [Nat.succ_mul] at h1
      omega
    refine four_edge_paths I s hSub a z idem haz hzI hX hTight pre post hWord short
      (H:=Λ) (Nat.mul_le_mul_right T (by omega)) D (fun i => (t i).2.2.2.1) (fun i => (t i).2.2.2.2)
      ?_ ?_ ?_ hzF
    · intro i hi
      obtain ⟨h1,h2,h3,h4,_⟩ := data i hi
      have := hrange i h1
      refine ⟨h3,?_⟩
      show (t i).2.2.2.2≤ν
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
  have hνm : ν<W*(m+1) := by
    have h1 := Nat.mod_add_div ν W
    have h2 := Nat.mod_lt ν hW
    rw [Nat.mul_add,Nat.mul_one]
    change ν%W+W*m=ν at h1
    omega
  exact path_budget (F:=F) (M:=M) (D:=D₀) hΛ (p.height_pos.trans_le hh) Fintype.card_pos
    hνm rfl rfl rfl rfl hm

end P13.OneHole
