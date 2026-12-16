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

/-- Charge the front copies to each corresponding site, including the
first one. No separate bound on the number of front copies is needed. -/
theorem prefixed_display_length (a z : Word A) (H F : ℕ) (gs : List (Word A × ℕ))
    (u : ℕ) (first : (a^u*z).length≤F)
    (rest : ∀ g∈gs, g.1.length≤H ∧ (a^g.2*z).length≤F) :
    (a^u*displayed z (gs.map fun g => g.1*a^g.2)).length≤(gs.length+1)*(F+H) := by
  induction gs generalizing u with
  | nil =>
    simpa only [List.map_nil,displayed,List.prod_nil,one_mul,List.length_nil,zero_add,one_mul]
      using first.trans (Nat.le_add_right F H)
  | cons g gs ih =>
    obtain ⟨hG,hZ⟩ := rest g List.mem_cons_self
    have htail := ih g.2 hZ (fun v hv => rest v (List.mem_cons_of_mem _ hv))
    have eq : a^u*displayed z ((g::gs).map fun q => q.1*a^q.2) =
        (a^u*z)*g.1*(a^g.2*displayed z (gs.map fun q => q.1*a^q.2)) := by
      simp only [displayed,List.map_cons,List.prod_cons,mul_assoc]
    rw [eq,FreeMonoid.length_mul,FreeMonoid.length_mul,List.length_cons,
      show gs.length+1+1=(gs.length+1)+1 by rfl,Nat.add_mul,Nat.one_mul]
    omega

omit [Fintype S] in
theorem front_display_type (s : PosWord A →ₙ* S) (a z : PosWord A)
    (haz : s a*s z=s z) (u : ℕ) (gs : List (Word A)) :
    extendTyping s (a.val^u*displayed z.val gs)=extendTyping s (displayed z.val gs) := by
  have hHead : extendTyping s (a.val^u*z.val)=extendTyping s z.val := by
    rw [map_mul,map_pow,extendTyping_pos,extendTyping_pos]
    induction u with
    | zero => rw [pow_zero,one_mul]
    | succ k ih => rw [pow_succ,mul_assoc,←WithOne.coe_mul,haz,ih]
  cases gs with
  | nil => simpa only [displayed,List.map_nil,List.prod_nil,one_mul] using hHead
  | cons g gs =>
    have form : displayed z.val (g::gs)=z.val*(g*displayed z.val gs) := by
      simp only [displayed,List.map_cons,List.prod_cons,mul_assoc]
    rw [form,←mul_assoc,map_mul,hHead,map_mul]
    simp only [map_mul]

/-- A pair of short adjacent sites suffices: right multiplication by
each bridge followed by the anchor preserves the entire anchor image. -/
theorem display_image_of_pairs (s : PosWord A →ₙ* S) (z : PosWord A)
    (gs : List (Word A))
    (pair : ∀ g ∈ gs, (ImageReturn.image (s z : WithOne S)).ncard ≤
      (ImageReturn.image (extendTyping s (displayed z.val [g]))).ncard) :
    ImageReturn.image (extendTyping s (displayed z.val gs)) =
      ImageReturn.image (s z : WithOne S) := by
  let x : WithOne S := s z
  letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  have action (p b : WithOne S) :
      ImageReturn.image (p*b) = (fun y => y*b) '' ImageReturn.image p := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w*p,⟨w,rfl⟩,mul_assoc _ _ _⟩
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨w,(mul_assoc _ _ _).symm⟩
  have pair' (g : Word A) (hg : g ∈ gs) :
      ImageReturn.image (x*(extendTyping s g*x)) = ImageReturn.image x := by
    have h := pair g hg
    simp only [displayed,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,map_mul,extendTyping_pos,mul_assoc] at h
    exact Set.eq_of_subset_of_ncard_le
      (by rw [←mul_assoc]; exact ImageReturn.image_mul_subset _ _) h (Set.toFinite _)
  have aux (ws : List (Word A)) (hsub : ∀ g ∈ ws, g ∈ gs) (p : WithOne S)
      (hp : ImageReturn.image p = ImageReturn.image x) :
      ImageReturn.image (p*(ws.map fun g => extendTyping s g*x).prod) =
        ImageReturn.image x := by
    induction ws generalizing p with
    | nil => simpa using hp
    | cons g ws ih =>
      rw [List.map_cons,List.prod_cons,←mul_assoc]
      apply ih (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
      rw [action,hp,←action]
      exact pair' g (hsub g List.mem_cons_self)
  have shape (ws : List (Word A)) :
      extendTyping s (displayed z.val ws) =
        x*(ws.map fun g => extendTyping s g*x).prod := by
    induction ws with
    | nil => simp [displayed,x,extendTyping_pos]
    | cons g ws ih =>
      have he : displayed z.val (g::ws) = z.val*(g*displayed z.val ws) := by
        simp only [displayed,List.map_cons,List.prod_cons,mul_assoc]
      rw [he,map_mul,map_mul,ih,extendTyping_pos]
      simp only [List.map_cons,List.prod_cons,mul_assoc,x]
  rw [shape]
  exact aux gs (fun _ h => h) x rfl

set_option maxHeartbeats 1400000 in
private theorem shifted_sites_either_floor (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R K U T Λ n F : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (fit : K+3*U≤R)
    (short : ShortChoice G T) (E : Word A → Word A → Prop)
    (same : ∀ w, E w w) (sound : ∀ {u v}, E u v → WordDist G.lang u v)
    (join : ∀ {u v x y}, E u v → E x y → E (u*x) (v*y))
    (l r u : Fin n → ℕ)
    (inside : ∀ i, K+2*U≤l i ∧ l i+u i<r i ∧ r i≤K+3*U)
    (ordered : ∀ i j, i<j → r i≤l j)
    (sites : ∀ i, OnCopies p pre a E (l i) (r i) (a.val^(u i)*z.val))
    (cost : ∀ i, (a.val^(u i)*z.val).length≤F)
    (budget : siteQuota S*(F+(2*p.height+1)*T)≤Λ)
    (floor : ( ∀ i j, i≤j → ∀ gs, (a.val^(u i)*displayed z.val gs).length≤Λ →
      OnCopies p pre a E (l i) (r j) (a.val^(u i)*displayed z.val gs) →
      (ImageReturn.image (s z : WithOne S)).ncard≤
      (ImageReturn.image (extendTyping s (displayed z.val gs))).ncard) ∨ (∀ i j, i<j → ∀ g, (a.val^(u i)*displayed z.val [g]).length≤2*F+(2*p.height+1)*T →
      OnCopies p pre a E (l i) (r j) (a.val^(u i)*displayed z.val [g]) →
      (ImageReturn.image (s z : WithOne S)).ncard≤
      (ImageReturn.image (extendTyping s (displayed z.val [g]))).ncard)) :
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 := by
  classical
  let pos (i : ℕ) := pre.length+i*a.val.length
  let q (i : Fin n) := l i+u i
  have mono : Monotone pos := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have endok (i : Fin n) : pos (r i)≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (mono ((inside i).2.2.trans fit)).trans (Nat.le_add_right _ _)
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
        (hv.le.trans ((valid j).trans ((inside j).2.2.trans fit)))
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
    let pieces := (List.range' 0 m).map (fun i => (g i,u (atSite (i+1))))
    let bridge (i : ℕ) := g i*a.val^(u (atSite (i+1)))
    let gs := (List.range' 0 m).map bridge
    have hgs : gs.length=m := by simp [gs]
    have hpieces : pieces.length=m := by simp [pieces]
    have hmap : pieces.map (fun v => v.1*a.val^v.2)=gs := by
      simp only [pieces,gs,List.map_map,Function.comp_def,bridge]
    have len (j : ℕ) :
        (a.val^(u (atSite 0))*displayed z.val (gs.take j)).length≤Λ := by
      have hb (v : Word A × ℕ) (hv : v∈pieces.take j) :
          v.1.length≤H ∧ (a.val^v.2*z.val).length≤F := by
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv : v∈pieces)
        exact ⟨gl i,cost _⟩
      have hlen := prefixed_display_length a.val z.val H F (pieces.take j)
        (u (atSite 0)) (cost _) hb
      rw [List.map_take,hmap] at hlen
      have hcount : (pieces.take j).length+1≤siteQuota S := by
        rw [List.length_take,hpieces]
        omega
      exact hlen.trans ((Nat.mul_le_mul_right _ hcount).trans budget)
    have bare : (displayed z.val gs).length≤Λ := by
      have hlen := len m
      rw [List.take_of_length_le hgs.le,FreeMonoid.length_mul] at hlen
      omega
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
    refine ⟨⟨gs,by omega,bare,?_,?_⟩⟩
    · intro j hj
      rcases floor with floor | floor
      · have h := sub 0 j (by omega) (by omega)
        rw [List.drop_zero] at h
        have ho : atSite 0≤atSite j := f.monotone
          (show min 0 m≤min j m by omega)
        have lower := floor _ _ ho _ (len j) h
        refine le_antisymm ?_ lower
        rw [displayed_type]
        letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
        exact Set.ncard_le_ncard (ImageReturn.image_anchor_subset (s z) _) (Set.toFinite _)
      · apply congrArg Set.ncard
        apply display_image_of_pairs s z
        intro b hb
        have hb' : b ∈ gs := List.mem_of_mem_take hb
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb'
        have him : i<m := by simpa [List.mem_range'] using hi
        have hh := (run i 1 (by omega)).2
        have h : OnCopies p pre a E (l (atSite i)) (r (atSite (i+1)))
            (a.val^(u (atSite i))*displayed z.val [bridge i]) := by
          simpa [List.range'_succ] using hh
        apply floor _ _ (step i him) _ ?_ h
        have he : a.val^(u (atSite i))*displayed z.val [bridge i] =
            (a.val^(u (atSite i))*z.val)*g i*(a.val^(u (atSite (i+1)))*z.val) := by
          simp only [displayed,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
            mul_one,bridge,mul_assoc]
        rw [he,FreeMonoid.length_mul,FreeMonoid.length_mul]
        have := cost (atSite i)
        have := cost (atSite (i+1))
        have := gl i
        dsimp only [H] at *
        omega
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

set_option maxHeartbeats 1400000 in
theorem shifted_sites_charged (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R K U T Λ n F : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (fit : K+3*U≤R)
    (short : ShortChoice G T) (E : Word A → Word A → Prop)
    (same : ∀ w, E w w) (sound : ∀ {u v}, E u v → WordDist G.lang u v)
    (join : ∀ {u v x y}, E u v → E x y → E (u*x) (v*y))
    (l r u : Fin n → ℕ)
    (inside : ∀ i, K+2*U≤l i ∧ l i+u i<r i ∧ r i≤K+3*U)
    (ordered : ∀ i j, i<j → r i≤l j)
    (sites : ∀ i, OnCopies p pre a E (l i) (r i) (a.val^(u i)*z.val))
    (cost : ∀ i, (a.val^(u i)*z.val).length≤F)
    (budget : siteQuota S*(F+(2*p.height+1)*T)≤Λ)
    (floor : ∀ i j, i≤j → ∀ gs, (a.val^(u i)*displayed z.val gs).length≤Λ →
      OnCopies p pre a E (l i) (r j) (a.val^(u i)*displayed z.val gs) →
      (ImageReturn.image (s z : WithOne S)).ncard≤
      (ImageReturn.image (extendTyping s (displayed z.val gs))).ncard) :
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 :=
  shifted_sites_either_floor s hSub a z idem haz C hZ hR pre post hWord fit short E same sound join l r u inside ordered sites cost budget (Or.inl floor)

set_option maxHeartbeats 1400000 in
theorem shifted_sites_pair_floor (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R K U T Λ n F : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (fit : K+3*U≤R)
    (short : ShortChoice G T) (E : Word A → Word A → Prop)
    (same : ∀ w, E w w) (sound : ∀ {u v}, E u v → WordDist G.lang u v)
    (join : ∀ {u v x y}, E u v → E x y → E (u*x) (v*y))
    (l r u : Fin n → ℕ)
    (inside : ∀ i, K+2*U≤l i ∧ l i+u i<r i ∧ r i≤K+3*U)
    (ordered : ∀ i j, i<j → r i≤l j)
    (sites : ∀ i, OnCopies p pre a E (l i) (r i) (a.val^(u i)*z.val))
    (cost : ∀ i, (a.val^(u i)*z.val).length≤F)
    (budget : siteQuota S*(F+(2*p.height+1)*T)≤Λ)
    (floor : (∀ i j, i<j → ∀ g, (a.val^(u i)*displayed z.val [g]).length≤2*F+(2*p.height+1)*T →
      OnCopies p pre a E (l i) (r j) (a.val^(u i)*displayed z.val [g]) →
      (ImageReturn.image (s z : WithOne S)).ncard≤
      (ImageReturn.image (extendTyping s (displayed z.val [g]))).ncard)) :
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 :=
  shifted_sites_either_floor s hSub a z idem haz C hZ hR pre post hWord fit short E same sound join l r u inside ordered sites cost budget (Or.inr floor)

set_option maxHeartbeats 1400000 in
/-- Compatibility with the earlier budget charged via a uniform shift bound. -/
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
  let F := W*a.val.length+z.val.length
  refine shifted_sites_charged s hSub a z idem haz C hZ hR pre post hWord fit short E same
    sound join l r u (fun i => ⟨(inside i).1,(inside i).2.1,(inside i).2.2.1⟩)
    ordered sites (F:=F) ?_ ?_ ?_
  · intro i
    have hp (j : ℕ) : (a.val^j).length=j*a.val.length := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ,FreeMonoid.length_mul,ih,Nat.succ_mul]
    rw [FreeMonoid.length_mul,hp]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (inside i).2.2.2) _
  · simpa only [F,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using budget
  · intro i j h gs bound rep
    rw [FreeMonoid.length_mul] at bound
    exact floor i j h gs ((Nat.le_add_left _ _).trans bound) rep

/-- The comparison relation of the new argument. Its three fields
must not be inferred from one another: bare distributional equivalence
does not supply length or type preservation. -/
def TypedLengthDist (s : PosWord A →ₙ* S) (L : Set (Word A)) (v w : Word A) : Prop :=
  WordDist L v w ∧ extendTyping s v=extendTyping s w ∧ v.length=w.length

set_option maxHeartbeats 1200000 in
/-- The common short-change bound immediately after Lemma 5.5.
The image floor is applied to a genuine change with the full initial
power included in its budget. The normalized word has the same length
and type; only then is the leading power removed by absorption. -/
theorem common_short_changes (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R K U T Λ n F : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (fit : K+3*U≤R)
    (short : ShortChoice G T)
    (l r u : Fin n → ℕ)
    (inside : ∀ i, K+2*U≤l i ∧ l i+u i<r i ∧ r i≤K+3*U)
    (ordered : ∀ i j, i<j → r i≤l j)
    (sites : ∀ i, ∃ c : ParseChange p (pre.length+l i*a.val.length) (pre.length+r i*a.val.length),
      TypedLengthDist s G.lang (FreeMonoid.ofList c.factor) (a.val^(u i)*z.val) ∧ c.factor.length≤F)
    (budget : siteQuota S*(F+(2*p.height+1)*T)≤Λ)
    (floor : ∀ c : WindowChange p (pre.length+K*a.val.length) (pre.length+(K+3*U)*a.val.length) Λ,
      (c.l-pre.length)%a.val.length=0 → (c.r-pre.length)%a.val.length=0 →
      (ImageReturn.image (s z : WithOne S)).ncard≤c.imageRank s) :
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 := by
  refine shifted_sites_charged s hSub a z idem haz C hZ hR pre post hWord fit short
    (TypedLengthDist s G.lang) (fun w => ⟨WordDist.refl w,rfl,rfl⟩)
    (fun h => h.1) ?_ l r u inside ordered ?_ ?_ budget ?_
  · intro v w x y hv hx
    refine ⟨(hv.1.append_right _).trans (hx.1.append_left _),?_,?_⟩
    · rw [map_mul,map_mul,hv.2.1,hx.2.1]
    · rw [FreeMonoid.length_mul,FreeMonoid.length_mul,hv.2.2,hx.2.2]
  · intro i
    obtain ⟨c,hc,_⟩ := sites i
    exact ⟨c,hc⟩
  · intro i
    obtain ⟨c,hc,hf⟩ := sites i
    exact hc.2.2 ▸ hf
  · intro i j hij gs bound hrep
    obtain ⟨c,hc⟩ := hrep
    let b := a.val.length
    have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
    have hr : l i<r j := by
      rcases hij.lt_or_eq with h | rfl
      · exact ((Nat.le_add_right _ _).trans_lt (inside i).2.1).trans_le
          ((ordered i j h).trans ((Nat.le_add_right _ _).trans (inside j).2.1.le))
      · exact (Nat.le_add_right _ _).trans_lt (inside i).2.1
    have hfit : pre.length+(K+3*U)*b≤p.yield.length := by
      rw [hWord,List.length_append,List.length_append,powerWord_length]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right b fit) _).trans (Nat.le_add_right _ _)
    have hstop := Nat.add_le_add_left (Nat.mul_le_mul_right b (inside j).2.2) pre.length
    let w : WindowChange p (pre.length+K*b) (pre.length+(K+3*U)*b) Λ :=
      ⟨_,_,Nat.add_le_add_left (Nat.mul_le_mul_right b
        ((Nat.le_add_right K _).trans (inside i).1)) pre.length,
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hr hb) pre.length,hstop,hstop.trans hfit,c,
        hc.2.2.trans_le bound⟩
    have hfloor := floor w (by simp [w,b]) (by simp [w,b])
    have hType : (s w.word : WithOne S)=extendTyping s (displayed z.val gs) := by
      rw [←extendTyping_pos s w.word]
      change extendTyping s (FreeMonoid.ofList c.factor)=extendTyping s (displayed z.val gs)
      exact hc.2.1.trans (front_display_type s a z haz (u i) gs)
    unfold WindowChange.imageRank at hfloor
    rwa [hType] at hfloor


set_option maxHeartbeats 1200000 in
/-- Lemma 5.4 uses only short changes of pairs of sites, not a floor on
a whole display. The floor applies to actual aligned parse changes. -/
theorem few_sites_pair_floor (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R K U T Λ n F : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (fit : K+3*U≤R)
    (short : ShortChoice G T)
    (l r u : Fin n → ℕ)
    (inside : ∀ i, K+2*U≤l i ∧ l i+u i<r i ∧ r i≤K+3*U)
    (ordered : ∀ i j, i<j → r i≤l j)
    (sites : ∀ i, ∃ c : ParseChange p (pre.length+l i*a.val.length) (pre.length+r i*a.val.length),
      TypedLengthDist s G.lang (FreeMonoid.ofList c.factor) (a.val^(u i)*z.val) ∧ c.factor.length≤F)
    (budget : siteQuota S*(F+(2*p.height+1)*T)≤Λ)
    (floor : ∀ c : WindowChange p (pre.length+K*a.val.length) (pre.length+(K+3*U)*a.val.length) (2*F+(2*p.height+1)*T),
      (c.l-pre.length)%a.val.length=0 → (c.r-pre.length)%a.val.length=0 →
      (ImageReturn.image (s z : WithOne S)).ncard≤c.imageRank s) :
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 := by
  refine shifted_sites_pair_floor s hSub a z idem haz C hZ hR pre post hWord fit short
    (TypedLengthDist s G.lang) (fun w => ⟨WordDist.refl w,rfl,rfl⟩)
    (fun h => h.1) ?_ l r u inside ordered ?_ ?_ budget ?_
  · intro v w x y hv hx
    refine ⟨(hv.1.append_right _).trans (hx.1.append_left _),?_,?_⟩
    · rw [map_mul,map_mul,hv.2.1,hx.2.1]
    · rw [FreeMonoid.length_mul,FreeMonoid.length_mul,hv.2.2,hx.2.2]
  · intro i
    obtain ⟨c,hc,_⟩ := sites i
    exact ⟨c,hc⟩
  · intro i
    obtain ⟨c,hc,hf⟩ := sites i
    exact hc.2.2 ▸ hf
  · intro i j hij gs bound hrep
    obtain ⟨c,hc⟩ := hrep
    let b := a.val.length
    have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
    have hr : l i<r j := by
      rcases hij.le.lt_or_eq with h | rfl
      · exact ((Nat.le_add_right _ _).trans_lt (inside i).2.1).trans_le
          ((ordered i j h).trans ((Nat.le_add_right _ _).trans (inside j).2.1.le))
      · exact (Nat.le_add_right _ _).trans_lt (inside i).2.1
    have hfit : pre.length+(K+3*U)*b≤p.yield.length := by
      rw [hWord,List.length_append,List.length_append,powerWord_length]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right b fit) _).trans (Nat.le_add_right _ _)
    have hstop := Nat.add_le_add_left (Nat.mul_le_mul_right b (inside j).2.2) pre.length
    let w : WindowChange p (pre.length+K*b) (pre.length+(K+3*U)*b) (2*F+(2*p.height+1)*T) :=
      ⟨_,_,Nat.add_le_add_left (Nat.mul_le_mul_right b
        ((Nat.le_add_right K _).trans (inside i).1)) pre.length,
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hr hb) pre.length,hstop,hstop.trans hfit,c,
        hc.2.2.trans_le bound⟩
    have hfloor := floor w (by simp [w,b]) (by simp [w,b])
    have hType : (s w.word : WithOne S)=extendTyping s (displayed z.val [gs]) := by
      rw [←extendTyping_pos s w.word]
      change extendTyping s (FreeMonoid.ofList c.factor)=extendTyping s (displayed z.val [gs])
      exact hc.2.1.trans (front_display_type s a z haz (u i) [gs])
    unfold WindowChange.imageRank at hfloor
    rwa [hType] at hfloor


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
  have inside (i : Fin gs.length) : K+2*U≤l i ∧ l i+0<r i ∧ r i≤K+3*U := by
    obtain ⟨hl,hr,_,_⟩ := hWin _ (List.getElem_mem i.isLt)
    have h := gs[i.val].lo_lt_hi hb
    rw [(coords i).1] at hl h
    rw [(coords i).2] at hr h
    exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hl) hb,
      Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h),
      Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hr) hb⟩
  refine common_short_changes s hSub a z idem haz C hZ hR pre post hWord hFit short
    l r (fun _ => 0) inside ?_ ?_ hBudget ?_
  · intro i j hij
    have h := List.pairwise_iff_getElem.mp hOrdered _ _ i.isLt j.isLt hij
    rw [(coords i).2,(coords j).1] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left h) hb
  · intro i
    change ∃ c : ParseChange p (pre.length+l i*b) (pre.length+r i*b), _
    rw [←(coords i).1,←(coords i).2]
    let c := gs[i.val].changeAt alt
    have hc : FreeMonoid.ofList c.factor=z.val := by
      rw [GuardedFrame.changeAt_factor _ _ hb rfl hWord,hCommon _ (List.getElem_mem _),
        FreeMonoid.ofList_toList]
    refine ⟨c,?_,(congrArg FreeMonoid.length hc).le⟩
    simp only [pow_zero,one_mul,hc,TypedLengthDist]
    exact ⟨WordDist.refl _,True.intro,True.intro⟩
  · intro c hL hR
    exact hzRank.trans (hMin c hL hR)

end P13.OneHole
