import P13.RankedGuardedGroup
import P13.DistributionalChange
import P13.ExchangeAC

/- The same placement argument for literal and collected changes.
   Coordinates in this module count copies, except at the parse boundary. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} {G : BinaryCFG N A} {X Z : N} {p : Parse G X}
variable [Semigroup S] [Fintype S] [Fintype N]

def OnCopies (p : Parse G X) (pre : List A) (a : PosWord A)
    (E : Word A → Word A → Prop) (i j : ℕ) (w : Word A) : Prop :=
  ∃ c : ParseChange p (pre.length+i*a.val.length) (pre.length+j*a.val.length),
    E (FreeMonoid.ofList c.factor) w

private theorem cut_gaps {D : Type*} (f : ℕ→D) {n i j : ℕ} (hi : i≤j) (hj : j≤n) :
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

set_option maxHeartbeats 1400000 in
theorem shifted_sites (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R K U T Λ n W : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (fit : K+3*U≤R)
    (short : ShortChoice G T) (E : Word A → Word A → Prop)
    (same : ∀ w, E w w) (sound : ∀ {u v}, E u v → WordDist G.lang u v)
    (join : ∀ {u v x y}, E u v → E x y → E (u*x) (v*y))
    (l r u : Fin n → ℕ)
    (inside : ∀ i, K+2*U≤l i ∧ l i+u i<r i ∧ r i≤K+3*U ∧ u i≤W)
    (ordered : ∀ i j, i<j → r i≤l j)
    (sites : ∀ i, OnCopies p pre a E (l i) (r i) (a.val^(u i)*z.val))
    (budget : siteQuota S*(z.val.length+(2*p.height+1)*T+W*a.val.length)≤Λ)
    (floor : ∀ i j, i≤j → ∀ gs, (displayed z.val gs).length≤Λ →
      OnCopies p pre a E (l i) (r j) (a.val^(u i)*displayed z.val gs) →
      (ImageReturn.image (s z : WithOne S)).ncard≤
      (ImageReturn.image (extendTyping s (displayed z.val gs))).ncard) :
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 := by
  classical
  let pos (i : ℕ) := pre.length+i*a.val.length
  let q (i : Fin n) := l i+u i
  have mono : Monotone pos := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have endok (i : Fin n) : pos (r i)≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (mono ((inside i).2.2.1.trans fit)).trans (Nat.le_add_right _ _)
  have valid (i : Fin n) : l i≤r i :=
    (Nat.le_add_right _ _).trans (inside i).2.1.le
  have inc : StrictMono q := fun i j h =>
    (inside i).2.1.trans_le ((ordered i j h).trans (Nat.le_add_right _ _))
  have cat {i j k : ℕ} {x y : Word A} (h : i≤j) (h' : j≤k)
      (hx : OnCopies p pre a E i j x) (hy : OnCopies p pre a E j k y) :
      OnCopies p pre a E i k (x*y) := by
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    refine ⟨c.append d (mono h) (mono h'),?_⟩
    rw [ParseChange.factor_append,FreeMonoid.ofList_append]
    exact join hc hd
  -- Keep the copies before a site. This single identity supplies both
  -- the comparison word and the short-context word of Exchange.
  have extend (j : Fin n) (t : ℕ) (ht : t≤l j) :
      OnCopies p pre a E t (r j) (a.val^(q j-t)*z.val) := by
    have hv : t+(l j-t)=l j := Nat.add_sub_of_le ht
    have ho : OnCopies p pre a E t (l j) (a.val^(l j-t)) := by
      have h := unchanged_aligned_power p pre a.val.toList post R t (l j-t) hWord
        (hv.le.trans ((valid j).trans ((inside j).2.2.1.trans fit)))
      rw [hv] at h
      refine ⟨ParseChange.unchanged p (pos t) (pos (l j)),?_⟩
      have he : (ParseChange.unchanged p (pos t) (pos (l j))).factor=powerWord a.val.toList (l j-t) := h
      rw [he,powerWord_ofList,FreeMonoid.ofList_toList]
      exact same _
    have h := cat ht (valid j) ho (sites j)
    rwa [←mul_assoc,←pow_add,show l j-t+u j=q j-t by unfold q; omega] at h
  have span (i j : Fin n) : q j-q i≤U := by
    have := inside i
    have := inside j
    unfold q
    omega
  refine exchange_bound s hSub a z idem haz q inc U Λ _ span
    (fun t v ht htv hv => distinct_powers_of_le_period s a hSub idem hR ht htv (by omega)) ?_ ?_
  case refine_2 =>
    intro i j hij
    let D := q j-q i
    have h1 := ordered i j hij
    have h2 := inside i
    have h3 := inside j
    have hd := span i j
    have hp : 2*D≤q j := by dsimp only [D,q] at *; omega
    have hle : q j-2*D≤l j := by dsimp only [D,q] at *; omega
    obtain ⟨c,hc⟩ := extend j _ hle
    obtain ⟨x,y,hb,hm⟩ := c.short_outer_context p C hZ short
      (mono (hle.trans (valid j))) (endok j)
    have hv := (sound hc x y).mp hm
    rw [Nat.sub_sub_self hp] at hv
    exact ⟨x,y,hb,by simpa only [D,mul_assoc] using hv⟩
  case refine_1 =>
    intro f
    let m := siteQuota S-1
    have hm : m+1=siteQuota S := by unfold m siteQuota; omega
    let atSite (i : ℕ) : Fin n := f ⟨min i m,by omega⟩
    have at_eq (i : Fin (siteQuota S)) : atSite i.val=f i := by
      have hh : i.val≤m := by have := i.isLt; omega
      exact congrArg f (Fin.ext (Nat.min_eq_left hh))
    have step (i : ℕ) (hi : i<m) : atSite i<atSite (i+1) := by
      apply f.strictMono
      change min i m<min (i+1) m
      omega
    let H := (2*p.height+1)*T
    have gap (i : ℕ) : ∃ g : Word A, g.length≤H ∧
        (i<m → OnCopies p pre a E (r (atSite i)) (l (atSite (i+1))) g) := by
      by_cases h : i<m
      · have hr := ordered _ _ (step i h)
        obtain ⟨c,hc⟩ := ParseChange.factor_short p short (mono hr)
          ((mono (valid _)).trans (endok _))
        exact ⟨FreeMonoid.ofList c.factor,hc,fun _ => ⟨c,same _⟩⟩
      · exact ⟨1,by simp,fun hi => (h hi).elim⟩
    choose g gl ge using gap
    let bridge (i : ℕ) := g i*a.val^(u (atSite (i+1)))
    let gs := (List.range' 0 m).map bridge
    have hgs : gs.length=m := by simp [gs]
    have len : (displayed z.val gs).length≤Λ := by
      have power (j : ℕ) : (a.val^j).length=j*a.val.length := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ,FreeMonoid.length_mul,ih,Nat.succ_mul]
      have hb (v : Word A) (hv : v∈gs) : v.length≤H+W*a.val.length := by
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
        rw [show bridge i=g i*a.val^(u (atSite (i+1))) from rfl,FreeMonoid.length_mul,power]
        exact Nat.add_le_add (gl i) (Nat.mul_le_mul_right _ (inside _).2.2.2)
      have hl := displayed_len_bound z.val gs _ hb
      rw [hgs,hm,←Nat.add_assoc] at hl
      exact hl.trans budget
    -- The next site's initial copies belong to the preceding gap.
    have run (i k : ℕ) (hk : i+k≤m) :
        l (atSite i)≤r (atSite (i+k)) ∧
        OnCopies p pre a E (l (atSite i)) (r (atSite (i+k)))
          (a.val^(u (atSite i))*displayed z.val ((List.range' i k).map bridge)) := by
      induction k generalizing i with
      | zero =>
        simp only [Nat.add_zero,List.range'_zero,List.map_nil,displayed,List.prod_nil,one_mul]
        exact ⟨valid _,sites _⟩
      | succ k ih =>
        have h : i<m := by omega
        have h₁ := valid (atSite i)
        have h₂ := ordered _ _ (step i h)
        obtain ⟨h₃,old⟩ := ih (i+1) (by omega)
        have he := cat (h₁.trans h₂) h₃ (cat h₁ h₂ (sites _) (ge i h)) old
        rw [show i+(k+1)=i+1+k by omega]
        refine ⟨(h₁.trans h₂).trans h₃,?_⟩
        simpa only [displayed,List.range'_succ,List.map_cons,List.prod_cons,bridge,mul_assoc] using he
    have sub (i j : ℕ) (hij : i≤j) (hj : j≤m) :
        OnCopies p pre a E (l (atSite i)) (r (atSite j))
          (a.val^(u (atSite i))*displayed z.val ((gs.take j).drop i)) := by
      have h := (run i (j-i) (by omega)).2
      rw [Nat.add_sub_of_le hij] at h
      unfold gs
      rwa [cut_gaps bridge hij hj]
    refine ⟨⟨gs,by omega,len,?_,?_⟩⟩
    · intro j hj
      have h := sub 0 j (by omega) (by omega)
      rw [List.drop_zero] at h
      have ho : atSite 0≤atSite j := f.monotone
        (show min 0 m≤min j m by omega)
      have lower := floor _ _ ho _ ((displayed_len_mono z.val (List.take_sublist _ _)).trans len) h
      refine le_antisymm ?_ lower
      rw [displayed_type]
      letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
      exact Set.ncard_le_ncard (ImageReturn.image_anchor_subset (s z) _) (Set.toFinite _)
    · intro i j hij
      have hj : j.val≤m := by have := j.isLt; omega
      have h := sub i.val j.val hij.le hj
      rw [at_eq i,at_eq j] at h
      have sep := ordered _ _ (f.strictMono hij)
      have before := (valid _).trans sep
      have h' := extend (f j) _ before
      have eq : q (f j)-l (f i)=u (f i)+(q (f j)-q (f i)) := by
        have := inc (f.strictMono hij)
        dsimp only [q] at *
        omega
      rw [eq,pow_add,mul_assoc] at h'
      obtain ⟨c,hc⟩ := h
      obtain ⟨e,he⟩ := h'
      have le := mono (before.trans (valid _))
      have h₁ := (sound hc _ _).mp (c.factor_mem_in_context C hZ short le)
      have h₂ := (sound he _ _).mp (e.factor_mem_in_context C hZ short le)
      simp only [←mul_assoc] at h₁ h₂
      exact ⟨_,_,h₁,by simpa only [mul_assoc] using h₂⟩

end P13.OneHole

namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N]
variable {G : BinaryCFG N A} {X Y Z : N} {p : Parse G X}

theorem guarded_group_bound (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (K U : ℕ) (hFit : K+3*U≤R)
    (gs : List (GuardedFrame p Y a.val.toList R pre.length)) (alt : Parse G Y)
    {T Λ₀ d : ℕ} (short : ShortChoice G T)
    (hWin : ∀ g∈gs, pre.length+(K+2*U)*a.val.length≤g.lo ∧
      g.hi≤pre.length+(K+3*U)*a.val.length ∧
      (g.lo-pre.length)%a.val.length=0 ∧ (g.hi-pre.length)%a.val.length=0)
    (hOrdered : gs.Pairwise fun u v => u.hi≤v.lo)
    (hCommon : ∀ g∈gs, paddedReplacement g.frame alt=z.val.toList)
    (hBudget : siteQuota S*(z.val.length+(2*p.height+1)*T)≤Λ₀)
    (hMin : ∀ v : WindowChange p (pre.length+K*a.val.length)
      (pre.length+(K+3*U)*a.val.length) Λ₀, (v.l-pre.length)%a.val.length=0 →
      (v.r-pre.length)%a.val.length=0 → d≤v.imageRank s)
    (hzRank : (ImageReturn.image (s z : WithOne S)).ncard≤d) :
    gs.length≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ₀+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 := by
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let l (i : Fin gs.length) := gs[i.val].copyPos
  let r (i : Fin gs.length) := (gs[i.val].hi-pre.length)/b
  have coords (i : Fin gs.length) : gs[i.val].lo=pre.length+l i*b ∧
      gs[i.val].hi=pre.length+r i*b := by
    obtain ⟨hl,_,hm,hn⟩ := hWin _ (List.getElem_mem i.isLt)
    have h₀ := (Nat.le_add_right pre.length _).trans hl
    refine ⟨gs[i.val].copyPos_eq h₀ hm,?_⟩
    have h₁ := h₀.trans (gs[i.val].lo_lt_hi hb).le
    have eq := Nat.mod_add_div (gs[i.val].hi-pre.length) b
    change (gs[i.val].hi-pre.length)%b=0 at hn
    rw [hn,Nat.zero_add,Nat.mul_comm] at eq
    unfold r
    omega
  have inside (i : Fin gs.length) : K+2*U≤l i ∧ l i+0<r i ∧ r i≤K+3*U ∧ 0≤(0:ℕ) := by
    obtain ⟨hl,hr,_,_⟩ := hWin _ (List.getElem_mem i.isLt)
    have h := gs[i.val].lo_lt_hi hb
    rw [(coords i).1] at hl h
    rw [(coords i).2] at hr h
    exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hl) hb,
      Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h),
      Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hr) hb,le_rfl⟩
  refine shifted_sites s hSub a z idem haz C hZ hR pre post hWord hFit short Eq
    (fun _ => rfl) (fun h => h ▸ WordDist.refl _) (fun h h' => congrArg₂ (· * ·) h h')
    l r (fun _ => 0) inside ?_ ?_ (by simpa using hBudget) ?_
  · intro i j hij
    have h := List.pairwise_iff_getElem.mp hOrdered _ _ i.isLt j.isLt hij
    rw [(coords i).2,(coords j).1] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left h) hb
  · intro i
    unfold OnCopies
    change ∃ c : ParseChange p (pre.length+l i*b) (pre.length+r i*b), _
    rw [←(coords i).1,←(coords i).2]
    refine ⟨gs[i.val].changeAt alt,?_⟩
    rw [GuardedFrame.changeAt_factor _ _ hb rfl hWord,hCommon _ (List.getElem_mem _),
      FreeMonoid.ofList_toList,pow_zero,one_mul]
  · intro i j hij gaps hlen hrep
    obtain ⟨c,hc⟩ := hrep
    rw [pow_zero,one_mul] at hc
    have hr : l i<r j := by
      rcases hij.lt_or_eq with h | rfl
      · have h' := List.pairwise_iff_getElem.mp hOrdered _ _ i.isLt j.isLt h
        rw [(coords i).2,(coords j).1] at h'
        have h'' := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left h') hb
        exact ((inside i).2.1.trans_le h'').trans (inside j).2.1
      · exact (inside i).2.1
    have hfit' : pre.length+(K+3*U)*b≤p.yield.length := by
      rw [hWord,List.length_append,List.length_append,powerWord_length]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hFit) _).trans (Nat.le_add_right _ _)
    have htop := Nat.add_le_add_left (Nat.mul_le_mul_right b (inside j).2.2.1) pre.length
    let w : WindowChange p (pre.length+K*b) (pre.length+(K+3*U)*b) Λ₀ :=
      ⟨_,_,Nat.add_le_add_left (Nat.mul_le_mul_right b
        ((Nat.le_add_right K _).trans (inside i).1)) pre.length,
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hr hb) pre.length,htop,htop.trans hfit',c,
        (congrArg FreeMonoid.length hc).trans_le hlen⟩
    have hmin := hMin w (by simp [w,b]) (by simp [w,b])
    rw [←hc]
    exact (hzRank.trans hmin).trans_eq
      (congrArg (fun x => (ImageReturn.image x).ncard) (extendTyping_pos s w.word).symm)

end P13.OneHole
