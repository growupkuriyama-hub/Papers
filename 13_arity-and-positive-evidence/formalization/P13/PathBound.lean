import P13.PathCount

/-! Lemma "Counting paths of four edges" of the edition of 25 December
2026 (evening), assembled from the path count and the subtree exchange. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Transient

/-- The labels are read in the order 2,4,1,3. -/
def edgeOrder : Fin 4 → Fin 4 := ![1,3,0,2]
/-- The vertex omitted from the record, by the place of the label. -/
def omittedVertex : Fin 4 → Fin 5 := ![1,3,1,2]

theorem omitted_inner : ∀ side, omittedVertex side≠0 ∧ omittedVertex side≠4 := by decide

/-- Neighbouring labels do not use the omitted vertex. -/
theorem neighbours_avoid : ∀ side j : Fin 4, (j.val+1=side.val ∨ j.val=side.val+1) →
    (edgeOrder j).castSucc≠omittedVertex side ∧ (edgeOrder j).succ≠omittedVertex side := by decide

def edgeLength (p : Fin 5 → ℕ) (j : Fin 4) : ℕ := p (edgeOrder j).succ-p (edgeOrder j).castSucc

/-- The exponent after exchanging one label. -/
theorem exchange_exponent {p q : Fin 5 → ℕ} (hp : StrictMono p) (hq : StrictMono q) (side : Fin 4)
    (agree : ∀ i, i≠omittedVertex side → p i=q i) :
    let c := Function.update (edgeLength p) side (edgeLength q side)
    0 < c 0+(c 1+(c 2+c 3)) ∧ c 0+(c 1+(c 2+c 3))≤2*(p 4-p 0) ∧
      (c 0+(c 1+(c 2+c 3))=p 4-p 0 → p (omittedVertex side)=q (omittedVertex side)) := by
  have p0 : p 0<p 1 := hp (by decide)
  have p1 : p 1<p 2 := hp (by decide)
  have p2 : p 2<p 3 := hp (by decide)
  have p3 : p 3<p 4 := hp (by decide)
  have q0 : q 0<q 1 := hq (by decide)
  have q1 : q 1<q 2 := hq (by decide)
  have q2 : q 2<q 3 := hq (by decide)
  have q3 : q 3<q 4 := hq (by decide)
  have a0 := agree 0 (omitted_inner side).1.symm
  have a4 := agree 4 (omitted_inner side).2.symm
  have l0 (t : Fin 5 → ℕ) : edgeLength t 0=t 2-t 1 := rfl
  have l1 (t : Fin 5 → ℕ) : edgeLength t 1=t 4-t 3 := rfl
  have l2 (t : Fin 5 → ℕ) : edgeLength t 2=t 1-t 0 := rfl
  have l3 (t : Fin 5 → ℕ) : edgeLength t 3=t 3-t 2 := rfl
  intro c
  have hc (j : Fin 4) : c j=if j=side then edgeLength q side else edgeLength p j := by
    dsimp only [c]
    rw [Function.update_apply]
  have hs : side=0 ∨ side=1 ∨ side=2 ∨ side=3 :=
    (by decide : ∀ t : Fin 4, t=0 ∨ t=1 ∨ t=2 ∨ t=3) side
  rw [hc 0,hc 1,hc 2,hc 3]
  rcases hs with rfl|rfl|rfl|rfl
  · have a2 := agree 2 (by decide)
    have a3 := agree 3 (by decide)
    rw [if_pos rfl,if_neg (by decide),if_neg (by decide),if_neg (by decide)]
    rw [l0,l1,l2,l3]
    change _ ∧ _ ∧ (_ → p 1=q 1)
    omega
  · have a1 := agree 1 (by decide)
    have a2 := agree 2 (by decide)
    rw [if_neg (by decide),if_pos rfl,if_neg (by decide),if_neg (by decide)]
    rw [l0,l1,l2,l3]
    change _ ∧ _ ∧ (_ → p 3=q 3)
    omega
  · have a2 := agree 2 (by decide)
    have a3 := agree 3 (by decide)
    rw [if_neg (by decide),if_neg (by decide),if_pos rfl,if_neg (by decide)]
    rw [l0,l1,l2,l3]
    change _ ∧ _ ∧ (_ → p 1=q 1)
    omega
  · have a1 := agree 1 (by decide)
    have a3 := agree 3 (by decide)
    rw [if_neg (by decide),if_neg (by decide),if_neg (by decide),if_pos rfl]
    rw [l0,l1,l2,l3]
    change _ ∧ _ ∧ (_ → p 2=q 2)
    omega

theorem path_exponent {p : Fin 5 → ℕ} (hp : StrictMono p) :
    edgeLength p 0+(edgeLength p 1+(edgeLength p 2+edgeLength p 3))=p 4-p 0 := by
  have p0 : p 0<p 1 := hp (by decide)
  have p1 : p 1<p 2 := hp (by decide)
  have p2 : p 2<p 3 := hp (by decide)
  have p3 : p 3<p 4 := hp (by decide)
  change (p 2-p 1)+((p 4-p 3)+((p 1-p 0)+(p 3-p 2)))=_
  omega

variable {A N S : Type*} {G : BinaryCFG N A}

/-- The word with four labels is equivalent to a single power. -/
theorem path_word_mem {L : Set (Word A)} (a z u v : Word A) (x : Fin 4 → Word A) (c : Fin 4 → ℕ)
    (hd : ∀ i, WordDist L (z*x i) (a^c i*z)) :
    FreeMonoid.ofList (pathWord (u*z).toList v.toList fun i => (x i).toList)∈L ↔
      u*a^(c 0+(c 1+(c 2+c 3)))*(z*v)∈L := by
  have h := label_append (hd 0) (label_append (hd 1) (label_append (hd 2) (hd 3))) u v
  have e1 : FreeMonoid.ofList (pathWord (u*z).toList v.toList fun i => (x i).toList)=
      u*(z*(x 0*(x 1*(x 2*x 3))))*v := by
    simp only [pathWord,FreeMonoid.ofList_append,FreeMonoid.ofList_toList,mul_assoc]
  have e2 : u*a^(c 0+(c 1+(c 2+c 3)))*(z*v)=u*(a^(c 0+(c 1+(c 2+c 3)))*z)*v := by
    simp only [mul_assoc]
  rw [e1,e2]
  exact h

theorem links_length_bare {z : Word A} {g : ℕ → Word A} {F H : ℕ} (hz : z.length≤F)
    (hg : ∀ i, (g i).length≤H) (i n : ℕ) : (links z g i n).length≤n*(F+H) := by
  induction n with
  | zero =>
    change (1 : Word A).length≤_
    rw [FreeMonoid.length_one]
    exact Nat.zero_le _
  | succ n ih =>
    change (links z g i n*(g (i+n)*z)).length≤_
    have h := hg (i+n)
    rw [FreeMonoid.length_mul,FreeMonoid.length_mul (g _),Nat.succ_mul]
    omega

variable [Semigroup S] [Fintype S] {X : N} {p : Parse G X}

/-- An edge of the printed proof: one label a of length at most B. -/
def Edge (L : Set (Word A)) (a z : Word A) (l : ℕ → ℕ) (B : ℕ) (i j : ℕ) : Prop :=
  ∃ x : Word A, x≠1 ∧ x.length≤B ∧ WordDist L (z*x) (a^(l j-l i)*z)

theorem extend_site (a z : PosWord A) {ν : ℕ} (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList ν++post) {lj rj t : ℕ} (h : lj<rj) (hν : rj≤ν)
    (site : Realizes p pre.length a.val.length lj rj z.val) (ht : t≤lj) :
    Realizes p pre.length a.val.length t rj (a.val^(lj-t)*z.val) := by
  have h1 := realizes_copies (p:=p) pre post a hWord (i:=t) (k:=lj-t) (by omega)
  rw [Nat.add_sub_of_le ht] at h1
  exact h1.append site ht h.le

set_option maxHeartbeats 1000000 in
/-- "Edges": any |S|+1 intervals contain an edge. -/
theorem edge_exists (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z) (hz : s z∈I.carrier)
    (hX : X∈G.initial) {ν T F H : ℕ} (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    (short : ShortChoice G T) (hH : (2*p.height+1)*T≤H) (D : Finset ℕ) (l r : ℕ → ℕ)
    (inside : ∀ i∈D, l i<r i ∧ r i≤ν) (ordered : ∀ i∈D, ∀ j∈D, i<j → r i≤l j)
    (sites : ∀ i∈D, Realizes p pre.length a.val.length (l i) (r i) z.val) (hF : z.val.length≤F)
    (E : Finset ℕ) (hE : E⊆D) (hcard : Fintype.card S<E.card) :
    ∃ i∈E, ∃ j∈E, i<j ∧ Edge G.lang a.val z.val l (Fintype.card S*(F+H)) i j := by
  classical
  let k := Fintype.card S
  let b := a.val.length
  let base := pre.length
  have hYield : p.yield.length=base+ν*b+post.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    rfl
  have mono {i j : ℕ} (h : i≤j) : base+i*b≤base+j*b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right b h) _
  have fit {j : ℕ} (h : j≤ν) : base+j*b≤p.yield.length := by
    rw [hYield]
    exact (mono h).trans (Nat.le_add_right _ _)
  have zlen : 0<z.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr z.property)
  have absorb (d : ℕ) : extendTyping s (a.val^d*z.val)=(s z : WithOne S) := by
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · rw [pow_zero,one_mul,extendTyping_pos]
    · rw [map_mul,type_pow s idem hd,extendTyping_pos,←WithOne.coe_mul,haz]
  let f := E.orderEmbOfFin rfl
  have hfE (i : Fin E.card) : f i∈E := Finset.orderEmbOfFin_mem E rfl i
  let at' (i : ℕ) : ℕ := f ⟨min i k,by omega⟩
  have hat (i : ℕ) : at' i∈D := hE (hfE _)
  have lt_at {i j : ℕ} (h : i<j) (hj : j≤k) : at' i<at' j := by
    apply f.strictMono
    change min i k<min j k
    omega
  have gap (i : ℕ) : ∃ g : Word A, g.length≤H ∧
      (i<k → Realizes p base b (r (at' i)) (l (at' (i+1))) g) := by
    by_cases h : i<k
    · have ho := ordered _ (hat i) _ (hat (i+1)) (lt_at (Nat.lt_succ_self i) h)
      have hi := inside _ (hat (i+1))
      obtain ⟨c,hc⟩ := ParseChange.factor_short p short (mono ho) (fit (by omega))
      exact ⟨FreeMonoid.ofList c.factor,hc.trans hH,fun _ => ⟨c,rfl⟩⟩
    · exact ⟨1,by rw [FreeMonoid.length_one]; exact Nat.zero_le _,fun hi => (h hi).elim⟩
  choose g hg hreal using gap
  have run (i n : ℕ) (hn : i+n≤k) : l (at' i)≤r (at' (i+n)) ∧
      Realizes p base b (l (at' i)) (r (at' (i+n))) (z.val*links z.val g i n) := by
    induction n with
    | zero =>
      refine ⟨(inside _ (hat i)).1.le,?_⟩
      change Realizes p base b _ _ (z.val*1)
      rw [mul_one]
      exact sites _ (hat i)
    | succ n ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      have ho := ordered _ (hat (i+n)) _ (hat (i+n+1)) (lt_at (Nat.lt_succ_self _) (by omega))
      have hi := (inside _ (hat (i+n+1))).1.le
      refine ⟨h1.trans (ho.trans hi),?_⟩
      have h3 := (h2.append (hreal (i+n) (by omega)) h1 ho).append (sites _ (hat (i+n+1)))
        (h1.trans ho) hi
      have he : z.val*links z.val g i (n+1)=z.val*links z.val g i n*g (i+n)*z.val := by
        change z.val*(links z.val g i n*(g (i+n)*z.val))=_
        simp only [mul_assoc]
      rw [he]
      exact h3
  have ne (i n : ℕ) : z.val*links z.val g i n≠1 := by
    intro h
    have hl := congrArg FreeMonoid.length h
    rw [FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    omega
  let φ (j : Fin (k+1)) : S := s ⟨z.val*links z.val g 0 j.val,ne _ _⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  wlog hlt : i.val<j.val generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h => hne (Fin.ext h.symm)))
  obtain ⟨n,hn⟩ : ∃ n, j.val=i.val+(n+1) := ⟨j.val-i.val-1,by omega⟩
  have hjk := j.isLt
  let x := links z.val g i.val (n+1)
  obtain ⟨u,hu⟩ := links_end s z g 0 i.val
  have hret : u*(s z : WithOne S)*extendTyping s x=u*s z := by
    have h1 : extendTyping s (z.val*links z.val g 0 j.val)=
        extendTyping s (z.val*links z.val g 0 i.val) := by
      have h := congrArg (fun x : S => (x : WithOne S)) he
      change ((s _ : S) : WithOne S)=((s _ : S) : WithOne S) at h
      rw [←extendTyping_pos,←extendTyping_pos] at h
      exact h.symm
    rw [hn,links_split,Nat.zero_add,←mul_assoc,map_mul,hu] at h1
    exact h1
  have hx := (minimal_cancellation I hz u).2 _ hret
  have hij : at' i.val<at' j.val := lt_at hlt (by omega)
  refine ⟨at' i.val,hfE _,at' j.val,hfE _,hij,x,?_,?_,?_⟩
  · intro h
    have hl := congrArg FreeMonoid.length h
    change (links z.val g i.val n*(g (i.val+n)*z.val)).length=_ at hl
    rw [FreeMonoid.length_mul,FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    omega
  · exact (links_length_bare hF hg i.val (n+1)).trans (Nat.mul_le_mul_right _ (by omega))
  · have hrun := run i.val (n+1) (by omega)
    rw [←hn] at hrun
    obtain ⟨hle,c,hc⟩ := hrun
    have hj' := inside _ (hat j.val)
    have hlt' : l (at' i.val)≤l (at' j.val) := by
      have h1 := inside _ (hat i.val)
      have h2 := ordered _ (hat i.val) _ (hat j.val) hij
      omega
    obtain ⟨d,hd⟩ := extend_site a z pre post hWord hj'.1 hj'.2 (sites _ (hat j.val)) hlt'
    have m1 := c.factor_mem_shared (mono hle) hX short
    have m2 := d.factor_mem_shared (mono hle) hX short
    rw [hc] at m1
    rw [hd] at m2
    have hpos : a.val^(l (at' j.val)-l (at' i.val))*z.val≠1 := by
      intro h
      have hl := congrArg FreeMonoid.length h
      rw [FreeMonoid.length_mul,FreeMonoid.length_one] at hl
      omega
    refine hSub (x:=⟨_,ne i.val (n+1)⟩) (y:=⟨_,hpos⟩) ?_ ⟨_,_,m1,m2⟩
    apply WithOne.coe_inj.mp
    rw [←extendTyping_pos,←extendTyping_pos]
    change extendTyping s (z.val*x)=extendTyping s (a.val^_*z.val)
    rw [absorb,map_mul,extendTyping_pos]
    exact hx

/-- The bound for one half of the power. -/
def pathConstant (S : Type*) [Fintype S] : ℕ := (5*(4*Fintype.card S+1))^5

set_option maxHeartbeats 2000000 in
theorem half_power_bound [Fintype N] (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z) (hz : s z∈I.carrier)
    (hX : X∈G.initial) {ν T F H : ℕ} (hT : Tight G.lang s a ν) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    (short : ShortChoice G T) (hH : (2*p.height+1)*T≤H) (D : Finset ℕ) (l r : ℕ → ℕ)
    (inside : ∀ i∈D, l i<r i ∧ r i≤ν) (ordered : ∀ i∈D, ∀ j∈D, i<j → r i≤l j)
    (sites : ∀ i∈D, Realizes p pre.length a.val.length (l i) (r i) z.val) (hF : z.val.length≤F)
    (half : ∀ i∈D, ∀ j∈D, 2*(l j-l i)≤ν) :
    D.card≤pathConstant S*(4*Fintype.card N*(6*(Fintype.card S*(F+H))+1)^2) := by
  classical
  let k := Fintype.card S
  let B := k*(F+H)
  let Λ := 6*B
  let L := G.lang
  letI : Nonempty N := ⟨X⟩
  letI : Nonempty S := ⟨s a⟩
  have hk : 1≤k := Fintype.card_pos
  have hN : 1≤Fintype.card N := Fintype.card_pos
  have hFB : F+H≤B := Nat.le_mul_of_pos_left _ hk
  let Q := 4*Fintype.card N*(Λ+1)^2
  have hQ : 1≤Q := Nat.mul_pos (Nat.mul_pos (by omega) hN) (pow_pos (Nat.succ_pos _) 2)
  change D.card≤pathConstant S*Q
  by_cases hsmall : D.card<4*k+1
  · have h1 : 4*k+1≤pathConstant S := by
      have h2 : 4*k+1≤5*(4*k+1) := by omega
      exact h2.trans (Nat.le_self_pow (by omega) _)
    exact (hsmall.le.trans h1).trans (Nat.le_mul_of_pos_right _ hQ)
  let R := Edge L a.val z.val l B
  have linc {x y : ℕ} (hx : x∈D) (hy : y∈D) (h : x<y) : l x<l y :=
    (inside x hx).1.trans_le (ordered x hx y hy h)
  let P := (Fintype.piFinset fun _ : Fin 5 => D).filter (IsPath R)
  have memP (f : Fin 5 → ℕ) : f∈P ↔ IsPath R f ∧ ∀ i, f i∈D := by
    dsimp only [P]
    rw [Finset.mem_filter,Fintype.mem_piFinset]
    exact And.comm
  -- the lower bound
  have low := many_paths R D P (fun f h1 h2 => (memP f).mpr ⟨h1,h2⟩) (fun f h => (memP f).mp h)
    (fun E hE hc => edge_exists I s hSub a z idem haz hz hX pre post hWord short hH D l r inside
      ordered sites hF E hE hc) hk (Nat.le_of_not_lt hsmall)
  -- fixed labels and exteriors
  have labels (i j : ℕ) : ∃ x : Word A, R i j → x≠1 ∧ x.length≤B ∧ WordDist L (z.val*x) (a.val^(l j-l i)*z.val) := by
    by_cases h : R i j
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose lab hlab using labels
  let b := a.val.length
  have mono {i j : ℕ} (h : i≤j) : pre.length+i*b≤pre.length+j*b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right b h) _
  have exteriors (i j : ℕ) : ∃ uv : Word A×Word A, i∈D → j∈D → i<j →
      uv.1.length+uv.2.length≤2*H ∧ uv.1*a.val^(l j-l i)*(z.val*uv.2)∈L := by
    by_cases h : i∈D ∧ j∈D ∧ i<j
    · obtain ⟨hi,hj,hij⟩ := h
      have h1 := inside j hj
      obtain ⟨d,hd⟩ := extend_site a z pre post hWord h1.1 h1.2 (sites j hj) (linc hi hj hij).le
      obtain ⟨u,v,hl,hm⟩ := short_exterior hX short hH d (mono ((linc hi hj hij).le.trans h1.1.le)) (by
        rw [hWord,List.length_append,List.length_append,powerWord_length]
        exact (mono h1.2).trans (Nat.le_add_right _ _))
      rw [hd] at hm
      exact ⟨(u,v),fun _ _ _ => ⟨hl,by simpa only [mul_assoc] using hm⟩⟩
    · exact ⟨(1,1),fun h1 h2 h3 => (h ⟨h1,h2,h3⟩).elim⟩
  choose uv huv using exteriors
  let Pre (i j : ℕ) : List A := ((uv i j).1*z.val).toList
  let Post (i j : ℕ) : List A := (uv i j).2.toList
  let x (f : Fin 5 → ℕ) (j : Fin 4) : Word A := lab (f (edgeOrder j).castSucc) (f (edgeOrder j).succ)
  have hx (f : Fin 5 → ℕ) (hf : f∈P) (j : Fin 4) : x f j≠1 ∧ (x f j).length≤B ∧
      WordDist L (z.val*x f j) (a.val^(edgeLength (fun i => l (f i)) j)*z.val) :=
    hlab _ _ (((memP f).mp hf).1.2 (edgeOrder j))
  have lmono (f : Fin 5 → ℕ) (hf : f∈P) : StrictMono fun i => l (f i) := by
    obtain ⟨h1,h2⟩ := (memP f).mp hf
    intro i j hij
    exact linc (h2 i) (h2 j) (h1.1 hij)
  have ends (f : Fin 5 → ℕ) (hf : f∈P) := huv (f 0) (f 4) (((memP f).mp hf).2 0) (((memP f).mp hf).2 4)
    (((memP f).mp hf).1.1 (by decide))
  have cuts (f : Fin 5 → ℕ) : ∃ κ : Fin 4×N×Fin (Λ+1)×Fin (Λ+1), f∈P →
      ∃ c : Crossing.Cut G (pathLayout (Pre (f 0) (f 4)) (Post (f 0) (f 4)) (fun j => (x f j).toList) κ.1) Λ,
        c.label=κ.2.1 ∧ c.leftOffset=κ.2.2.1 ∧ c.rightOffset=κ.2.2.2 := by
    by_cases hf : f∈P
    · obtain ⟨h1,h2⟩ := ends f hf
      have hmem : FreeMonoid.ofList (pathWord (Pre (f 0) (f 4)) (Post (f 0) (f 4))
          fun j => (x f j).toList)∈L := by
        refine (path_word_mem a.val z.val _ _ (x f) _ fun j => (hx f hf j).2.2).mpr ?_
        rw [path_exponent (lmono f hf)]
        exact h2
      have hlen : (pathWord (Pre (f 0) (f 4)) (Post (f 0) (f 4)) fun j => (x f j).toList).length≤Λ := by
        have x0 := (hx f hf 0).2.1
        have x1 := (hx f hf 1).2.1
        have x2 := (hx f hf 2).2.1
        have x3 := (hx f hf 3).2.1
        have e0 : (Pre (f 0) (f 4)).length=(uv (f 0) (f 4)).1.length+z.val.length := FreeMonoid.length_mul _ _
        have e1 : (Post (f 0) (f 4)).length=(uv (f 0) (f 4)).2.length := rfl
        have e2 (j : Fin 4) : (x f j).toList.length=(x f j).length := rfl
        simp only [pathWord,List.length_append,e0,e1,e2]
        dsimp only [Λ]
        omega
      obtain ⟨side,⟨c⟩⟩ := path_has_cut (G:=G) _ _ _ (fun j h => (hx f hf j).1 (by
        have h' := congrArg FreeMonoid.ofList h
        exact h')) hmem hlen
      exact ⟨(side,c.label,c.leftOffset,c.rightOffset),fun _ => ⟨c,rfl,rfl,rfl⟩⟩
    · exact ⟨(0,Classical.arbitrary N,0,0),fun h => (hf h).elim⟩
  choose key hkey using cuts
  -- the upper bound
  have high := paths_from_records D P (fun f hf => ((memP f).mp hf).2) key
    (fun κ => omittedVertex κ.1) (by
      intro f hf g hg he agree
      have ha := hkey f hf
      have hb := hkey g hg
      rw [←he] at hb
      generalize key f=κ at ha hb agree
      obtain ⟨side,Y,o1,o2⟩ := κ
      change ∀ i, i≠omittedVertex side → f i=g i at agree
      have e0 : g 0=f 0 := (agree 0 (omitted_inner side).1.symm).symm
      have e4 : g 4=f 4 := (agree 4 (omitted_inner side).2.symm).symm
      rw [e0,e4] at hb
      obtain ⟨c,c1,c2,c3⟩ := ha
      obtain ⟨d,d1,d2,d3⟩ := hb
      have hw := path_exchange _ _ _ _ side c d (c1.trans d1.symm) (c2.trans d2.symm) (c3.trans d3.symm)
        (by
          intro j hj
          obtain ⟨n1,n2⟩ := neighbours_avoid side j hj
          change (lab _ _).toList=(lab _ _).toList
          rw [agree _ n1,agree _ n2])
      let p' : Fin 5 → ℕ := fun i => l (f i)
      let q' : Fin 5 → ℕ := fun i => l (g i)
      let y := Function.update (x f) side (x g side)
      let e := Function.update (edgeLength p') side (edgeLength q' side)
      have hy : Function.update (fun j => (x f j).toList) side (x g side).toList=fun j => (y j).toList := by
        funext j
        dsimp only [y]
        rw [Function.update_apply,Function.update_apply]
        split_ifs <;> rfl
      have hyd (j : Fin 4) : WordDist L (z.val*y j) (a.val^(e j)*z.val) := by
        dsimp only [y,e]
        rw [Function.update_apply,Function.update_apply]
        by_cases h : j=side
        · rw [if_pos h,if_pos h]
          exact (hx g hg side).2.2
        · rw [if_neg h,if_neg h]
          exact (hx f hf j).2.2
      have hw' := (path_word_mem a.val z.val _ _ y e hyd).mp (hy ▸ hw)
      obtain ⟨n1,n2,n3⟩ := exchange_exponent (lmono f hf) (lmono g hg) side
        (fun i hi => congrArg l (agree i hi))
      have hold := (ends f hf).2
      have hhalf := half (f 0) (((memP f).mp hf).2 0) (f 4) (((memP f).mp hf).2 4)
      have hpos : 0 < l (f 4)-l (f 0) := Nat.sub_pos_of_lt (lmono f hf (by decide : (0 : Fin 5)<4))
      have hexp : e 0+(e 1+(e 2+e 3))=l (f 4)-l (f 0) := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h|h
        · exact hT.distinct idem n1 h (by omega) _ _ ⟨hw',hold⟩
        · exact hT.distinct idem hpos h (n2.trans hhalf) _ _ ⟨hold,hw'⟩
      have hom : l (f (omittedVertex side))=l (g (omittedVertex side)) := n3 hexp
      funext i
      by_cases hi : i=omittedVertex side
      · rw [hi]
        have m1 := ((memP f).mp hf).2 (omittedVertex side)
        have m2 := ((memP g).mp hg).2 (omittedVertex side)
        rcases lt_trichotomy (f (omittedVertex side)) (g (omittedVertex side)) with h|h|h
        · exact ((linc m1 m2 h).ne hom).elim
        · exact h
        · exact ((linc m2 m1 h).ne hom.symm).elim
      · exact agree i hi)
  have hK : Fintype.card (Fin 4×N×Fin (Λ+1)×Fin (Λ+1))=Q := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    dsimp only [Q]
    ring
  rw [hK] at high
  have ht : 0 < D.card := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 4)
  calc
    D.card*D.card^4 = D.card^5 := by ring
    _ ≤ pathConstant S*P.card := low
    _ ≤ pathConstant S*(Q*D.card^4) := Nat.mul_le_mul_left _ high
    _ = pathConstant S*Q*D.card^4 := (Nat.mul_assoc _ _ _).symm

/-- Lemma "Counting paths of four edges": disjoint intervals anywhere in
the power that admit a change to one word z number O(N(|z|+H)²). -/
theorem four_edge_paths [Fintype N] (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z) (hz : s z∈I.carrier)
    (hX : X∈G.initial) {ν T F H : ℕ} (hT : Tight G.lang s a ν) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    (short : ShortChoice G T) (hH : (2*p.height+1)*T≤H) (D : Finset ℕ) (l r : ℕ → ℕ)
    (inside : ∀ i∈D, l i<r i ∧ r i≤ν) (ordered : ∀ i∈D, ∀ j∈D, i<j → r i≤l j)
    (sites : ∀ i∈D, Realizes p pre.length a.val.length (l i) (r i) z.val) (hF : z.val.length≤F) :
    D.card≤2*(pathConstant S*(4*Fintype.card N*(6*(Fintype.card S*(F+H))+1)^2)) := by
  classical
  have part (E : Finset ℕ) (hE : E⊆D) (half : ∀ i∈E, ∀ j∈E, 2*(l j-l i)≤ν) :=
    half_power_bound I s hSub a z idem haz hz hX hT pre post hWord short hH E l r
      (fun i hi => inside i (hE hi)) (fun i hi j hj => ordered i (hE hi) j (hE hj))
      (fun i hi => sites i (hE hi)) hF half
  have h1 := part (D.filter fun i => 2*l i<ν) (Finset.filter_subset _ _) (by
    intro i hi j hj
    have h := (Finset.mem_filter.mp hj).2
    omega)
  have h2 := part (D.filter fun i => ¬2*l i<ν) (Finset.filter_subset _ _) (by
    intro i hi j hj
    have h := (Finset.mem_filter.mp hi).2
    have h' := inside j (Finset.mem_filter.mp hj).1
    omega)
  have h3 := Finset.filter_card_add_filter_neg_card_eq_card (s:=D) (fun i => 2*l i<ν)
  omega

end P13.OneHole
