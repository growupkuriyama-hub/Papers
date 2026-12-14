import P13.DiagonalRetainedFamily
import P13.Stage5ConsecutiveReplay
import P13.Stage5ConsecutiveSelection

/-! Connect Appendix C.1's consecutive intervals to the genuine
source sites, the minimum ideal and the common exchange bound. -/
namespace P13.OneHole.Stage5
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] {G : BinaryCFG N A}
variable {X Z : N} {p : Parse G X}
variable {a : PosWord A} {pre post : List A} {R U : ℕ}
variable (g : DiagonalSites p a pre R U)

set_option maxHeartbeats 1200000 in
omit [Fintype S] in
theorem consecutive_actual_batch (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (idem : s a*s a=s a) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hUR : 3*U≤R) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) {d m j : ℕ} (hw : g.width≤d) (hm : 0<m)
    (hMin : ∀ i j : Fin g.frames.length, i<j → d≤g.q j-g.q i)
    (hGet : ∃ i j : Fin g.frames.length, i<j ∧ g.q j-g.q i=d)
    (hJ : j<(g.frames.length-1)/(m+1)) :
    let q := g.atPos
    let l := consecutiveStart q m j
    let r := consecutiveStop q m j
    let code := (g.z.val*a.val^(d-g.width))^m
    ∃ (u : ℕ) (c : ParseChange p (pre.length+l*a.val.length) (pre.length+r*a.val.length)),
      TypedLengthDist s G.lang (FreeMonoid.ofList c.factor) (a.val^u*code) ∧
      l+u+m*d=r ∧ c.factor.length<(r-l)*a.val.length := by
  let i := j*(m+1)
  let q := g.atPos
  let w := g.z.val*a.val^(d-g.width)
  have hEnd : i+m+1<g.frames.length := by
    have hh := consecutive_end_index hJ
    rw [Nat.add_mul,Nat.one_mul] at hh
    unfold i
    omega
  have ne : g.frames≠[] := List.length_pos_iff.mp (by omega)
  let atFrame := g.atFrame ne
  have frame (k : ℕ) (hk₀ : 0<k) (hk : k≤m) :
      (atFrame (i+k)).lo=pre.length+q (i+k)*a.val.length ∧
      (atFrame (i+k)).hi=pre.length+(q (i+k)+g.width)*a.val.length ∧
      paddedReplacement (atFrame (i+k)).frame g.alt=g.z.val.toList := by
    let v : Fin g.frames.length := ⟨i+k,by omega⟩
    have hf : atFrame (i+k)=g.frames[v.val] := dif_pos v.isLt
    have hq : q (i+k)=g.q v := dif_pos v.isLt
    rw [hf,hq]
    exact ⟨g.hLeft v,g.hRight v,g.hWord v⟩
  have fits (k : ℕ) (hk : k≤m) : q (i+k+1)≤R := by
    have h := g.atPos_range (i+k+1) (by omega)
    have hr := h.2
    change q (i+k+1)≤2*U+U at hr
    omega
  have gaps (k : ℕ) (hk : k≤m) : q (i+k)+d≤q (i+k+1) :=
    g.atPos_spacing (by omega) hMin
  have comm : ∀ x y : Fin g.frames.length, x<y →
      WordDist G.lang (w*a.val^(g.q y-g.q x)) (a.val^(g.q y-g.q x)*w) :=
    g.padded_distance_commutes s hSub idem hWord hUR outer hZ short (d-g.width)
  have base : WordDist G.lang (w*a.val^d) (a.val^d*w) := by
    obtain ⟨x,y,hxy,he⟩ := hGet
    exact he ▸ comm x y hxy
  have use (k : ℕ) (_ : 0<k) (hk : k≤m) :
      WordDist G.lang (w*a.val^(q (i+k+1)-q (i+k))) (a.val^(q (i+k+1)-q (i+k))*w) := by
    let x : Fin g.frames.length := ⟨i+k,by omega⟩
    let y : Fin g.frames.length := ⟨i+k+1,by omega⟩
    rw [show q (i+k)=g.q x from dif_pos x.isLt,show q (i+k+1)=g.q y from dif_pos y.isLt]
    exact comm x y (show x.val<y.val by dsimp [x,y]; omega)
  let v0 : Fin g.frames.length := ⟨i,by omega⟩
  obtain ⟨left,right⟩ := g.padding (i:=v0) s idem
  have hLeft : extendTyping s a.val*extendTyping s w=extendTyping s w := by
    unfold w
    rw [map_mul,←mul_assoc,extendTyping_pos,extendTyping_pos,←WithOne.coe_mul,left]
  have hRight : extendTyping s w*extendTyping s a.val=extendTyping s w := by
    unfold w
    rw [map_mul,map_pow,mul_assoc,←pow_succ,extendTyping_pos,extendTyping_pos,
      absorbed_pow_right (by rw [←WithOne.coe_mul,right]),
      absorbed_pow_right (by rw [←WithOne.coe_mul,right])]
  obtain ⟨c,hdist,hspan,hdebit,hshort⟩ :=
    consecutive_replay_certificate a g.z.val hWord atFrame q g.alt hw frame fits gaps
      hm g.hShort s hLeft hRight base use
  let ds := batchDistances q (i+1) m
  let u := q (i+1)-q i+(ds.map (·-d)).sum
  change TypedLengthDist s G.lang (FreeMonoid.ofList c.factor) (a.val^u*w^m) at hdist
  change q i+u+m*d=q (i+m+1) at hspan
  have he : q (i+m+1)=consecutiveStop q m j := by
    unfold consecutiveStop i
    rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  have cast_factor {l r r' : ℕ} (h : r=r') (c : ParseChange p l r) :
      (show ParseChange p l r' from h ▸ c).factor=c.factor := by cases h; rfl
  refine ⟨u,congrArg (fun b => pre.length+b*a.val.length) he ▸ c,?_,hspan.trans he,?_⟩
  · rw [cast_factor]
    exact hdist
  · rw [cast_factor,←he]
    exact hshort


set_option maxHeartbeats 1200000 in
theorem consecutive_minimal_rank (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) (hSub : SubOne G.lang s)
    (best : p.typedShortest (extendTyping s)) (idem : s a*s a=s a)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hUR : 3*U≤R) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) {d : ℕ} (hw : g.width≤d)
    (hMin : ∀ i j : Fin g.frames.length, i<j → d≤g.q j-g.q i)
    (hGet : ∃ i j : Fin g.frames.length, i<j ∧ g.q j-g.q i=d)
    (many : (Fintype.card S).factorial+2≤g.frames.length) :
    let m := (Fintype.card S).factorial
    ∃ z : PosWord A, z.val=(g.z.val*a.val^(d-g.width))^m ∧
      z.val.length<m*d*a.val.length ∧ s a*s z=s z ∧ s z∈K.carrier := by
  let m := (Fintype.card S).factorial
  have hm : 0<m := Nat.factorial_pos _
  have hd : 0<d := g.hWidth.trans_le hw
  let i0 : Fin g.frames.length := ⟨0, by omega⟩
  obtain ⟨hL,hRight⟩ := g.padding (i:=i0) s idem
  obtain ⟨z,hWordZ,hLen,hId,hAbsL,hAbsR⟩ :=
    diagonal_collected_name s a g.z d g.width hw g.hShort hL hRight
  change z.val=(g.z.val*a.val^(d-g.width))^m at hWordZ
  have hBatch : 0<(g.frames.length-1)/(m+1) := Nat.div_pos (by omega) (by omega)
  let l := consecutiveStart g.atPos m 0
  let r := consecutiveStop g.atPos m 0
  obtain ⟨u,c,hc,hOffset,hShort⟩ :=
    consecutive_actual_batch g s hSub idem hWord hUR outer hZ short hw hm hMin hGet hBatch
  change l+u+m*d=r at hOffset
  have hWidth : 0<r-l := by have := Nat.mul_pos hm hd; omega
  have hin := consecutive_end_index hBatch
  have hr' : r≤R := by
    have hi := (g.atPos_range _ hin).2
    dsimp only [r,consecutiveStop]
    omega
  let L := pre.length+l*a.val.length
  let E := pre.length+r*a.val.length
  have hlr : L≤E := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hr : E≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right a.val.length hr') _).trans (Nat.le_add_right _ _)
  have hPrev : (ParseChange.unchanged p L E).factor=powerWord a.val.toList (r-l) := by
    have he : l+(r-l)=r := Nat.add_sub_of_le (by omega)
    have h := unchanged_aligned_power p pre a.val.toList post R l (r-l) hWord (by rwa [he])
    rw [he] at h
    exact h
  have hOld : extendTyping s (FreeMonoid.ofList (ParseChange.unchanged p L E).factor)=(s a : WithOne S) := by
    rw [hPrev,powerWord_ofList,FreeMonoid.ofList_toList,map_pow,extendTyping_pos]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hWidth.ne'
    rw [hk,pow_succ]
    exact absorbed_pow_left (by rw [←WithOne.coe_mul,idem]) k
  have hNew : extendTyping s (FreeMonoid.ofList c.factor)=(s z : WithOne S) := by
    have hc' := hc.2.1
    rw [←hWordZ] at hc'
    have ht := front_display_type s a z hAbsL u []
    simp only [displayed,List.map_nil,List.prod_nil,one_mul,extendTyping_pos] at ht
    exact hc'.trans ht
  have hLen' : c.factor.length<E-L := by
    dsimp only [E,L]
    rw [Nat.add_sub_add_left,←Nat.sub_mul]
    exact hShort
  exact ⟨z,hWordZ,hLen,hAbsL,collected_type_of_strict_graft K s onto hF best short c hlr hr
    idem hId hAbsL hAbsR hOld hNew hLen'⟩


set_option maxHeartbeats 1500000 in
theorem consecutive_family_exchange [Fintype N] (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) (hSub : SubOne G.lang s)
    (best : p.typedShortest (extendTyping s)) (idem : s a*s a=s a)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hUR : 3*U≤R) (hR : (R : WithTop ℕ)≤period G.lang a)
    (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) (many : (Fintype.card S).factorial+2≤g.frames.length) :
    let m := (Fintype.card S).factorial
    let k := (g.frames.length-1)/(m+1)
    let W := 2*(U/k+1)
    let Λ := siteQuota S*(W*a.val.length+(2*p.height+1)*T)
    let E := 2*((2*p.height+1)*T)+Fintype.card N*T
    ∃ n, k≤2*n ∧ g.frames.length≤(m+1)*(2*n+1) ∧
      n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*(5*Λ+E+1)^2 := by
  classical
  let m := (Fintype.card S).factorial
  let k := (g.frames.length-1)/(m+1)
  let W := 2*(U/k+1)
  have hm : 0<m := Nat.factorial_pos _
  obtain ⟨d,hw,_,hGet,hMin⟩ := g.least_gap (by omega)
  have hd : 0<d := g.hWidth.trans_le hw
  have hRange := g.atPos_range
  have hGap (i : ℕ) (hi : i+1<g.frames.length) := g.atPos_spacing hi hMin
  obtain ⟨z,hz,hLen,hAbs,hRank⟩ :=
    consecutive_minimal_rank g K s onto hF hSub best idem hWord hUR outer hZ short hw hMin hGet many
  obtain ⟨xs,hxs,hHalf,hCount,hShort⟩ := retain_consecutive_half g.atPos hGap hRange many
  let l (i : Fin xs.length) := consecutiveStart g.atPos m xs[i.val]
  let r (i : Fin xs.length) := consecutiveStop g.atPos m xs[i.val]
  have hIx (i : Fin xs.length) : xs[i.val]<k := List.mem_range.mp (hxs.subset (List.getElem_mem _))
  have hSpan (i : Fin xs.length) : 2*U≤l i ∧ r i≤3*U ∧ r i-l i≤W := by
    have hE := consecutive_end_index (hIx i)
    have hL : xs[i.val]*(m+1)<g.frames.length := by
      rw [Nat.succ_mul] at hE
      omega
    have hLo := (hRange _ hL).1
    have hHi := (hRange _ hE).2
    change l i≥2*U at hLo
    change r i≤2*U+U at hHi
    exact ⟨hLo,by omega,hShort _ (List.getElem_mem _)⟩
  have hEach (i : Fin xs.length) :
      ∃ (u : ℕ) (c : ParseChange p (pre.length+l i*a.val.length) (pre.length+r i*a.val.length)),
        TypedLengthDist s G.lang (FreeMonoid.ofList c.factor) (a.val^u*z.val) ∧
        l i+u+m*d=r i ∧ c.factor.length<(r i-l i)*a.val.length := by
    rw [hz]
    exact consecutive_actual_batch g s hSub idem hWord hUR outer hZ short hw hm hMin hGet (hIx i)
  choose u c hDist hOffset hLess using hEach
  refine ⟨xs.length,hHalf,hCount,
    common_short_changes s hSub a z idem hAbs outer hZ hR pre post hWord
      (K:=0) (U:=U) (F:=W*a.val.length) (by simpa using hUR) short l r u ?_ ?_ ?_ le_rfl ?_⟩
  · intro i
    have hi := hSpan i
    have hpos := Nat.mul_pos hm hd
    have he := hOffset i
    omega
  · intro i j hij
    have hs := List.pairwise_iff_getElem.mp ((List.pairwise_lt_range (n:=k)).sublist hxs)
      _ _ i.isLt j.isLt hij
    exact consecutive_groups_disjoint g.atPos hGap hs (hIx j)
  · intro i
    exact ⟨c i,hDist i,(hLess i).le.trans (Nat.mul_le_mul_right _ (hSpan i).2.2)⟩
  · intro w _ _
    unfold WindowChange.imageRank
    exact ImageReturn.minimal_image_le K hRank (s w.word)

end P13.OneHole.Stage5
