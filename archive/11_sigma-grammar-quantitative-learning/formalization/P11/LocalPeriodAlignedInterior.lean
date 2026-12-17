import P11.LocalPeriodCellInstall

/-! A long framed occurrence contains a complete prescribed run of
copies in its actual subtree. Its two remaining strips join the
external frame pieces to become whole powers. -/

namespace P11.FixedTyping.LocalPeriod

variable {A : Type*}

theorem slice_add (w : List A) (i u v : ℕ) :
    slice w i (u+v)=slice w i u++slice w (i+u) v := by
  unfold slice
  rw [List.take_add,List.drop_drop]

theorem slice_length {w : List A} {i len : ℕ} (h : i+len≤w.length) : (slice w i len).length=len := by
  simp only [slice,List.length_take,List.length_drop]
  omega

theorem padRight_le (b d : ℕ) : padRight b d ≤ b := by
  exact (Nat.mod_le _ _).trans (Nat.sub_le _ _)

theorem dvd_right_rounded {b : ℕ} (hb : 0<b) (d : ℕ) :
    b∣d+padRight b d := by
  have he := Nat.mod_add_div d b
  by_cases hz : d%b=0
  · have hp : padRight b d=0 := by simp [padRight,hz]
    rw [hp,Nat.add_zero]
    have hf : d=b*(d/b) := by omega
    exact ⟨_,hf⟩
  · have hlt := Nat.mod_lt d hb
    have hp : padRight b d=b-d%b := by
      unfold padRight
      rw [Nat.mod_eq_of_lt (by omega : b-d%b<b)]
    rw [hp]
    exact ⟨d/b+1,by rw [Nat.mul_succ]; omega⟩

theorem dvd_left_rounded (b d : ℕ) : b∣d-d%b := by
  have hh := Nat.mod_add_div d b
  exact ⟨d/b,by omega⟩

theorem aligned_slice (a : List A) {copies i k : ℕ} (ha : 0<a.length)
    (hi : a.length∣i) (hk : a.length∣k) (h : i+k≤(powerWord a copies).length) :
    slice (powerWord a copies) i k = powerWord a (k/a.length) := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hk
  have hsum : u+v≤copies := by
    rw [hu,hv,powerWord_length,← Nat.mul_add] at h
    exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm a.length copies] using h) ha
  have hcopies : copies=u+v+(copies-(u+v)) := by omega
  have hpow : powerWord a copies =
      powerWord a u ++ powerWord a v ++ powerWord a (copies-(u+v)) := by
    conv_lhs => rw [hcopies,powerWord_add,powerWord_add]
  have hquot : k/a.length=v := by rw [hv,Nat.mul_div_cancel_left _ ha]
  rw [hpow,hquot,hu,hv]
  have hb : a.length*u=(powerWord a u).length+0 := by simp [powerWord_length,Nat.mul_comm]
  rw [hb, slice_middle]
  · simp [slice,powerWord_length,Nat.mul_comm]
  · simp [powerWord_length,Nat.mul_comm]

open BinaryCFG

namespace FramedSite

variable {N : Type*} {G : BinaryCFG N A} {X Y : N}
variable {p : Parse G X} {a : List A} {copies base : ℕ}

theorem old_spelling (v : FramedSite p Y a copies base) {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post) :
    v.site.before.yield=slice (powerWord a copies) v.offset v.width := by
  have hf : base+v.offset=v.site.context.prefixWord.length := Nat.add_sub_of_le v.insideLeft
  have hvR := v.insideRight
  change v.offset+v.width+v.paddedRight≤(powerWord a copies).length at hvR
  have hv₀ : v.offset+v.width≤(powerWord a copies).length := by omega
  have hslice := slice_middle pre (powerWord a copies) post hv₀
  have hco : pre.length+v.offset=v.site.context.prefixWord.length := by rw [hb,hf]
  rw [← hp,hco] at hslice
  have hy := v.site.context.plug_yield v.site.before
  rw [v.site.original] at hy
  rw [hy,List.append_assoc] at hslice
  unfold slice at hslice
  rw [List.drop_left] at hslice
  change (v.site.before.yield++v.site.context.suffixWord).take v.site.before.yield.length =
    slice (powerWord a copies) v.offset v.width at hslice
  rwa [List.take_left] at hslice

/-- The raw subtree has a run of B complete copies when its length
exceeds B+2 copies. The two leftover words become full powers after
being joined to the corresponding original fringe fragments. -/
theorem interior_factor (v : FramedSite p Y a copies base) {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (ha : 0<a.length) {B : ℕ} (hwide : a.length*(B+2)<v.width) :
    ∃ left right : List A, ∃ u w : ℕ,
      v.site.before.yield=left++powerWord a B++right ∧
      slice (powerWord a copies) (v.offset-v.paddedLeft) v.paddedLeft ++ left=powerWord a u ∧
      right++slice (powerWord a copies) (v.offset+v.width) v.paddedRight=powerWord a w := by
  let i := v.offset+padRight a.length v.offset
  let j := i+B*a.length
  let stop := v.offset+v.width+v.paddedRight
  let start := v.offset-v.paddedLeft
  have hvR : stop≤(powerWord a copies).length := v.insideRight
  have hleft : v.paddedLeft ≤ v.offset := Nat.mod_le _ _
  have hsym : a.length*(B+2)=B*a.length+2*a.length := by
    rw [Nat.mul_add,Nat.mul_comm a.length B,Nat.mul_comm a.length 2]
  have hpad := padRight_le a.length v.offset
  have hi : v.offset ≤ i := by unfold i; omega
  have hj : j ≤ v.offset+v.width := by
    rw [hsym] at hwide
    unfold j i
    omega
  have hstart : a.length∣start := dvd_left_rounded _ _
  have hstop : a.length∣stop := dvd_right_rounded ha _
  have hI : a.length∣i := dvd_right_rounded ha _
  have hJ : a.length∣j := dvd_add hI ⟨B,Nat.mul_comm _ _⟩
  let left := slice (powerWord a copies) v.offset (i-v.offset)
  let right := slice (powerWord a copies) j (v.offset+v.width-j)
  refine ⟨left,right,(i-start)/a.length,(stop-j)/a.length,?_,?_,?_⟩
  · rw [v.old_spelling hb hp]
    have htotal : v.width=(i-v.offset)+(B*a.length+(v.offset+v.width-j)) := by
      unfold j at hj ⊢
      omega
    have hmid : slice (powerWord a copies) i (B*a.length)=powerWord a B := by
      have hs : i+B*a.length≤(powerWord a copies).length := by
        change j≤(powerWord a copies).length
        unfold stop at hvR
        omega
      have h3 := aligned_slice a ha hI (show a.length∣B*a.length from ⟨B,Nat.mul_comm _ _⟩) hs
      simpa only [Nat.mul_div_cancel _ ha] using h3
    conv_lhs => rw [htotal,slice_add,show v.offset+(i-v.offset)=i by omega,slice_add,hmid]
    simp only [left,right,j,List.append_assoc]
  · have hs : start ≤ i := by unfold start; omega
    have hh : start+v.paddedLeft=v.offset := by unfold start; omega
    have he : v.paddedLeft+(i-v.offset)=i-start := by unfold start; omega
    have hu : start+(i-start)≤(powerWord a copies).length := by
      unfold stop at hvR
      unfold j at hj
      omega
    change slice (powerWord a copies) start v.paddedLeft ++ left=_
    calc
      _ = slice (powerWord a copies) start v.paddedLeft ++
        slice (powerWord a copies) (start+v.paddedLeft) (i-v.offset) := by rw [hh]
      _ = slice (powerWord a copies) start (i-start) := by rw [← slice_add,he]
      _ = _ := aligned_slice a ha hstart (Nat.dvd_sub hI hstart) hu
  · have hh : j+(v.offset+v.width-j)=v.offset+v.width := by omega
    have he : (v.offset+v.width-j)+v.paddedRight=stop-j := by unfold stop; omega
    have hu : j+(stop-j)≤(powerWord a copies).length := by unfold stop at *; omega
    calc
      _ = slice (powerWord a copies) j (v.offset+v.width-j) ++
        slice (powerWord a copies) (j+(v.offset+v.width-j)) v.paddedRight := by rw [hh]
      _ = slice (powerWord a copies) j (stop-j) := by rw [← slice_add,he]
      _ = _ := aligned_slice a ha hJ (Nat.dvd_sub hstop hJ) hu

end FramedSite

open FreeMonoid

private theorem absorb_left_powers {M : Type*} [Monoid M] {x y : M} (h : x*y=y) (i : ℕ) :
    x^i*y=y := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,ih,h]

private theorem absorb_right_powers {M : Type*} [Monoid M] {x y : M} (h : y*x=y) (i : ℕ) :
    y*x^i=y := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,← mul_assoc,ih,h]

open BinaryCFG

/-- Build the actual common-eligible alternative at one of the long
sites. The extended word, including both old fringe pieces, is
strictly shorter and still has the certified idempotent of the
minimal ideal. -/
theorem exists_minimal_framed_alternative
    {N S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    {G : BinaryCFG N A} {X Y : N} {p : Parse G X} {a : List A} {copies base : ℕ}
    {T r H : ℕ} (short : ShortChoice G T) (v : FramedSite p Y a copies base)
    {e : S} (he : e*e=e) (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition K s) (onto : Function.Surjective s)
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (hBest : p.typedShortest (extendTyping s)) (ha : 0<a.length)
    (hH : (2*v.site.before.height+1)*T≤H)
    (hwide : a.length*((r*Fintype.card S)*(H+3)+2)<v.width)
    (ht : extendTyping s (ofList a)=(e : WithOne S))
    (hr : 0<r) (hid : letI := Corner.monoid e he; ∀ x : Corner e, x^r*x^r=x^r) :
    ∃ (q : Parse G Y) (psi : PosWord A),
      v.replacement q=psi.val.toList ∧ s psi∈K.carrier ∧
      s psi*s psi=s psi ∧ e*s psi=s psi ∧ s psi*e=s psi ∧
      psi.val.length < v.paddedLeft+v.width+v.paddedRight := by
  obtain ⟨left,right,i,j,hOld,hLeft,hRight⟩ := v.interior_factor hb hp ha hwide
  have hBest' := v.site.context.typed_shortest_focus v.site.before (extendTyping s)
    (by rwa [v.site.original])
  obtain ⟨q,u,hq,hK,huId,huL,huR,hShort⟩ :=
    exists_power_cell_alternative he K s hF onto short v.site.before hBest'
      left a right ha hH hOld ht hr hid
  have hspell : v.replacement q=powerWord a i++u.val.toList++powerWord a j := by
    unfold FramedSite.replacement
    rw [hq]
    calc
      _ = (slice (powerWord a copies) (v.offset-v.paddedLeft) v.paddedLeft ++ left) ++
          u.val.toList ++ (right ++ slice (powerWord a copies) (v.offset+v.width) v.paddedRight) := by
        simp only [List.append_assoc]
      _ = _ := by rw [hLeft,hRight]
  have hLeft' : (e : WithOne S)*(s u : WithOne S)=(s u : WithOne S) := by rw [← WithOne.coe_mul,huL]
  have hRight' : (s u : WithOne S)*(e : WithOne S)=(s u : WithOne S) := by rw [← WithOne.coe_mul,huR]
  have hσ : extendTyping s (ofList (v.replacement q))=(s u : WithOne S) := by
    rw [hspell]
    simp only [ofList_append,powerWord_ofList,ofList_toList,map_mul,map_pow,ht,extendTyping_pos]
    rw [absorb_left_powers hLeft',absorb_right_powers hRight']
  have hpos : ofList (v.replacement q)≠1 := by
    intro h
    rw [h,map_one] at hσ
    exact WithOne.one_ne_coe hσ
  let psi : PosWord A := ⟨ofList (v.replacement q),hpos⟩
  have hType : s psi=s u := by
    change extendTyping s psi.val=(s u : WithOne S) at hσ
    rw [extendTyping_pos] at hσ
    exact WithOne.coe_inj.mp hσ
  refine ⟨q,psi,by simp [psi],hType ▸ hK,?_,?_,?_,?_⟩
  · rwa [hType]
  · rwa [hType]
  · rwa [hType]
  · have hR := v.insideRight
    change v.offset+v.width+v.paddedRight≤(powerWord a copies).length at hR
    have hleft := Nat.mod_le v.offset a.length
    have hpL : (slice (powerWord a copies) (v.offset-v.paddedLeft) v.paddedLeft).length=v.paddedLeft := by
      apply slice_length
      change (v.offset-v.offset%a.length)+v.offset%a.length≤(powerWord a copies).length
      omega
    have hpR := slice_length hR
    have hold := congrArg List.length hOld
    simp only [List.length_append,powerWord_length] at hold
    have hNew := congrArg List.length hq
    have hvLen : u.val.toList.length=u.val.length := rfl
    simp only [List.length_append,hvLen] at hNew
    change (v.replacement q).length < v.paddedLeft+v.width+v.paddedRight
    simp only [FramedSite.replacement,List.length_append,hpL,hpR]
    change v.paddedLeft+q.yield.length+v.paddedRight <
      v.paddedLeft+v.site.before.yield.length+v.paddedRight
    omega


private theorem site_subheight {N : Type*} {G : BinaryCFG N A} {X Y : N}
    (c : ParseContext G Y X) (q : Parse G Y) : q.height≤(c.plug q).height := by
  induction c with
  | hole => exact le_rfl
  | unit h c ih => exact ih.trans (by simp [ParseContext.plug,Parse.height])
  | left h c t ih =>
    exact ih.trans (Nat.le_succ_of_le (le_max_left _ _))
  | right h t c ih =>
    exact ih.trans (Nat.le_succ_of_le (le_max_right _ _))

private theorem raw_sites_disjoint {N : Type*} {G : BinaryCFG N A} {X Y : N}
    {p : Parse G X} {a : List A} {copies base : ℕ}
    {v w : FramedSite p Y a copies base} (h : v.hi≤w.lo) :
    v.site.context.prefixWord.length+v.site.before.yield.length≤w.site.context.prefixWord.length := by
  have hv : base+v.offset=v.site.context.prefixWord.length := Nat.add_sub_of_le v.insideLeft
  have hw : base+w.offset=w.site.context.prefixWord.length := Nat.add_sub_of_le w.insideLeft
  unfold FramedSite.hi FramedSite.lo FramedSite.width at h
  omega

/-- The complete common-alternative construction: pick one actual
long occurrence per lot, group, construct the shorter alternative
at one member, and reuse it for any selection in the group. The
resulting aligned word is identical at all members and has a minimal
idempotent type. -/
theorem common_minimal_sites_in_lots
    {N S : Type*} [Fintype N] [DecidableEq N] [Semigroup S] [Fintype S] [DecidableEq S]
    {G : BinaryCFG N A} {X : N} {T r H J n lot : ℕ}
    (short : ShortChoice G T) (p : Parse G X) (a pre post : List A) (copies : ℕ)
    (hp : p.yield=pre++powerWord a copies++post)
    {e : S} (he : e*e=e) (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition K s) (onto : Function.Surjective s)
    (hBest : p.typedShortest (extendTyping s)) (ha : 0<a.length)
    (hH : (2*p.height+1)*T≤H) (hJ : 0<J)
    (hEnough : a.length*((r*Fintype.card S)*(H+3)+2)≤J)
    (ht : extendTyping s (ofList a)=(e : WithOne S))
    (hr : 0<r) (hid : letI := Corner.monoid e he; ∀ x : Corner e, x^r*x^r=x^r)
    (hn : 0<n) (hfit : n*lot≤copies) (hsize : (2*p.height+1)*J<lot*a.length) :
    letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
    ∃ (Y : N) (g : List (FramedSite p Y a copies pre.length))
      (alt : Parse G Y) (psi : PosWord A) (m : Mark G p),
      g≠[] ∧ n≤g.length*(Fintype.card N*Fintype.card (WithOne S)*a.length) ∧
      g.Pairwise (fun v w => v.hi≤w.lo) ∧
      s psi∈K.carrier ∧ s psi*s psi=s psi ∧ e*s psi=s psi ∧ s psi*e=s psi ∧
      (∀ v ∈ g, v.replacement alt=psi.val.toList) ∧
      (∀ v ∈ g, ∀ w ∈ g, v.width=w.width ∧ v.offset%a.length=w.offset%a.length) ∧
      (∀ v ∈ g, psi.val.length<v.paddedLeft+v.width+v.paddedRight) ∧
      m.locations 0=(g.map FramedSite.site).map (BatchSite.location alt 0) ∧
      ∀ pick : ℕ → Bool, ∃ q : Parse G X,
        q.yield=(m.compile short).layout.mixedWord (fun _ => false) pick 0 := by
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  letI : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
  obtain ⟨Y,g,hg,hcard,hpair,hW,hkey,hrep⟩ :=
    aligned_lot_group short (extendTyping s) p a pre post copies hp hBest ha hn hfit hJ hsize
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil g hg
  have hheight := site_subheight v.site.context v.site.before
  rw [v.site.original] at hheight
  have hH' : (2*v.site.before.height+1)*T≤H :=
    (Nat.mul_le_mul_right T (by omega)).trans hH
  obtain ⟨alt,psi,hAbs,hK,hId,hLeft,hRight,hStrict⟩ :=
    exists_minimal_framed_alternative short v he K s hF onto rfl hp hBest ha
      hH' (hEnough.trans_lt (hW v hv).1) ht hr hid
  have hgroup : (g.map FramedSite.site).Pairwise
      (fun a b => a.context.prefixWord.length+a.before.yield.length≤b.context.prefixWord.length) := by
    rw [List.pairwise_map]
    exact hpair.imp (fun h => raw_sites_disjoint h)
  have hne : g.map FramedSite.site≠[] := by
    cases g <;> simp_all
  obtain ⟨m,hm,_,hReplay⟩ := BatchSite.same_alternative alt 0 (g.map FramedSite.site) hne hgroup short
  refine ⟨Y,g,alt,psi,m,hg,hcard,hpair,hK,hId,hLeft,hRight,
    fun w hw => (hrep w hw v hv alt).trans hAbs,hkey,?_,hm,fun pick => hReplay _ pick⟩
  intro w hw
  obtain ⟨hWidth,hPhase⟩ := hkey w hw v hv
  have hLeft' : w.paddedLeft=v.paddedLeft := hPhase
  have hRight' : w.paddedRight=v.paddedRight := by
    unfold FramedSite.paddedRight
    rw [hWidth,padRight_same_phase hPhase]
  rwa [hWidth,hLeft',hRight']

end P11.FixedTyping.LocalPeriod
