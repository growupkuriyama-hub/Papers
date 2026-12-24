import P13.TransientWords
import P13.ExchangeCrossing
import P13.ShortestPowerSlot

/-! Section 6.4 of the edition of 25 December 2026, first part. The
power lies in a slot of a shortest completion, so no period occurs.
`Tight` is the only use of minimality. The lemma "Few places" follows
the printed steps: short pieces between two intervals, two passes that
fix the endpoints, a short exterior, and the interchange bound. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Transient

variable {A N S : Type*} [Semigroup S]

/-- A word of the type of w that shares a context with w^k, k≤ν, is not
shorter than w^k. -/
def Tight (L : Set (Word A)) (s : PosWord A →ₙ* S) (a : PosWord A) (ν : ℕ) : Prop :=
  ∀ (y : PosWord A) (k : ℕ), 0<k → k≤ν → s y=s a →
    (∃ l r, l*y.val*r∈L ∧ l*a.val^k*r∈L) → k*a.val.length≤y.val.length

theorem pow_ne_one (a : PosWord A) {k : ℕ} (hk : 0<k) : a.val^k≠1 := by
  intro h
  have hl := congrArg FreeMonoid.length h
  rw [length_word_pow,FreeMonoid.length_one] at hl
  exact Nat.ne_of_gt (Nat.mul_pos hk (Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property))) hl

theorem type_pow (s : PosWord A →ₙ* S) {a : PosWord A} (idem : s a*s a=s a) {k : ℕ} (hk : 0<k) :
    extendTyping s (a.val^k)=(s a : WithOne S) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [map_pow,extendTyping_pos]
  exact IsIdempotentElem.pow_succ_eq n (show (s a : WithOne S)*s a=s a by rw [←WithOne.coe_mul,idem])

theorem type_posPow (s : PosWord A →ₙ* S) {a : PosWord A} (idem : s a*s a=s a) {k : ℕ} (hk : 0<k) :
    s ⟨a.val^k,pow_ne_one a hk⟩=s a := by
  apply WithOne.coe_inj.mp
  rw [←extendTyping_pos]
  exact type_pow s idem hk

/-- Display (3) comes from Lemma 4.1: a power inside a slot of a
shortest completion is tight. -/
theorem SlotMinimum.tight {L : Set (Word A)} {s : PosWord A →ₙ* S} (hSub : SubOne L s)
    {a : PosWord A} (idem : s a*s a=s a) {ν : ℕ} (hMin : SlotMinimum s L (a.val^ν)) :
    Tight L s a ν := by
  intro y k hk hkν ht hc
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkν
  have hd : WordDist L (a.val^k) y.val := by
    obtain ⟨l,r,h1,h2⟩ := hc
    exact hSub (x:=⟨a.val^k,pow_ne_one a hk⟩) (y:=y) ((type_posPow s idem hk).trans ht.symm) ⟨l,r,h2,h1⟩
  have h := hMin (y.val*a.val^m) (by rw [pow_add]; exact hd.append_right _)
    (by rw [pow_add,map_mul,map_mul,extendTyping_pos,ht,type_pow s idem hk])
  rw [pow_add,FreeMonoid.length_mul,FreeMonoid.length_mul,length_word_pow a.val k] at h
  omega

theorem Tight.distinct {L : Set (Word A)} {s : PosWord A →ₙ* S} {a : PosWord A} {ν : ℕ}
    (h : Tight L s a ν) (idem : s a*s a=s a) {j k : ℕ} (hj : 0<j) (hjk : j<k) (hk : k≤ν)
    (l r : Word A) : ¬(l*a.val^j*r∈L ∧ l*a.val^k*r∈L) := by
  intro hc
  have hl := h ⟨a.val^j,pow_ne_one a hj⟩ k (hj.trans hjk) hk (type_posPow s idem hj) ⟨l,r,hc⟩
  change k*a.val.length≤(a.val^j).length at hl
  rw [length_word_pow] at hl
  have ha : 0<a.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  exact Nat.not_le_of_gt hjk (Nat.le_of_mul_le_mul_right hl ha)

section Passes
/-- Pass from left to right. -/
theorem kept_left (R : ℕ → ℕ → Prop) (D : Finset ℕ) :
    ∃ K⊆D, (∀ i∈K, ∀ j∈K, i<j → ¬R i j) ∧ ∀ b∈D, b∉K → ∃ a∈K, a<b ∧ R a b := by
  classical
  induction D using Finset.induction_on_max with
  | h0 => exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩
  | step b D hb ih =>
    obtain ⟨K,hK,hn,hc⟩ := ih
    by_cases h : ∃ a∈K, R a b
    · obtain ⟨a,ha,hr⟩ := h
      refine ⟨K,hK.trans (Finset.subset_insert _ _),hn,?_⟩
      intro x hx hxK
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨a,ha,hb a (hK ha),hr⟩
      · exact hc x hx hxK
    · refine ⟨insert b K,Finset.insert_subset_insert _ hK,?_,?_⟩
      · intro i hi j hj hij hr
        rcases Finset.mem_insert.mp hi with hi'|hi'
        · rcases Finset.mem_insert.mp hj with hj'|hj'
          · omega
          · have := hb j (hK hj')
            omega
        · rcases Finset.mem_insert.mp hj with hj'|hj'
          · exact h ⟨i,hi',hj' ▸ hr⟩
          · exact hn i hi' j hj' hij hr
      · intro x hx hxK
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact (hxK (Finset.mem_insert_self _ _)).elim
        · obtain ⟨a,ha,h1⟩ := hc x hx (fun h => hxK (Finset.mem_insert_of_mem h))
          exact ⟨a,Finset.mem_insert_of_mem ha,h1⟩

/-- Pass from right to left. -/
theorem kept_right (R : ℕ → ℕ → Prop) (D : Finset ℕ) :
    ∃ K⊆D, (∀ i∈K, ∀ j∈K, i<j → ¬R i j) ∧ ∀ b∈D, b∉K → ∃ c∈K, b<c ∧ R b c := by
  classical
  induction D using Finset.induction_on_min with
  | h0 => exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩
  | step b D hb ih =>
    obtain ⟨K,hK,hn,hc⟩ := ih
    by_cases h : ∃ a∈K, R b a
    · obtain ⟨a,ha,hr⟩ := h
      refine ⟨K,hK.trans (Finset.subset_insert _ _),hn,?_⟩
      intro x hx hxK
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨a,ha,hb a (hK ha),hr⟩
      · exact hc x hx hxK
    · refine ⟨insert b K,Finset.insert_subset_insert _ hK,?_,?_⟩
      · intro i hi j hj hij hr
        rcases Finset.mem_insert.mp hi with hi'|hi'
        · rcases Finset.mem_insert.mp hj with hj'|hj'
          · omega
          · exact h ⟨j,hj',hi' ▸ hr⟩
        · rcases Finset.mem_insert.mp hj with hj'|hj'
          · have := hb i (hK hi')
            omega
          · exact hn i hi' j hj' hij hr
      · intro x hx hxK
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact (hxK (Finset.mem_insert_self _ _)).elim
        · obtain ⟨a,ha,h1⟩ := hc x hx (fun h => hxK (Finset.mem_insert_of_mem h))
          exact ⟨a,Finset.mem_insert_of_mem ha,h1⟩

/-- Step 2 of "Few places": if any k+1 indices contain an arrow and any
two endpoints have at most M common middles, there are at most
2k+k²M indices. -/
theorem two_passes (R : ℕ → ℕ → Prop) (D : Finset ℕ) {k M : ℕ}
    (arrow : ∀ E⊆D, k<E.card → ∃ i∈E, ∃ j∈E, i<j ∧ R i j)
    (middles : ∀ a∈D, ∀ c∈D, ∀ E⊆D, (∀ b∈E, a<b ∧ b<c ∧ R a b ∧ R b c) → E.card≤M) :
    D.card≤2*k+k^2*M := by
  classical
  obtain ⟨P,hP,hPn,hPc⟩ := kept_left R D
  obtain ⟨Q,hQ,hQn,hQc⟩ := kept_right R D
  have hPk : P.card≤k := by
    by_contra h
    obtain ⟨i,hi,j,hj,hij,hr⟩ := arrow P hP (Nat.lt_of_not_le h)
    exact hPn i hi j hj hij hr
  have hQk : Q.card≤k := by
    by_contra h
    obtain ⟨i,hi,j,hj,hij,hr⟩ := arrow Q hQ (Nat.lt_of_not_le h)
    exact hQn i hi j hj hij hr
  let mid (q : ℕ×ℕ) := D.filter fun b => q.1<b ∧ b<q.2 ∧ R q.1 b ∧ R b q.2
  have hcover : D⊆(P∪Q)∪(P×ˢQ).biUnion mid := by
    intro b hb
    by_cases h1 : b∈P
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    by_cases h2 : b∈Q
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    obtain ⟨a,ha,hab,hr⟩ := hPc b hb h1
    obtain ⟨c,hc,hbc,hr'⟩ := hQc b hb h2
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(a,c),Finset.mem_product.mpr ⟨ha,hc⟩,Finset.mem_filter.mpr ⟨hb,hab,hbc,hr,hr'⟩⟩)
  have hmid : ((P×ˢQ).biUnion mid).card≤(P×ˢQ).card*M := by
    apply Finset.card_biUnion_le_card_mul
    intro q hq
    obtain ⟨ha,hc⟩ := Finset.mem_product.mp hq
    exact middles q.1 (hP ha) q.2 (hQ hc) _ (Finset.filter_subset _ _)
      (fun b hb => (Finset.mem_filter.mp hb).2)
  have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le P Q
  have h3 : (P×ˢQ).card*M≤k^2*M := by
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hPk hQk)
  omega
end Passes

variable {G : BinaryCFG N A} {X : N} {p : Parse G X}

/-- Both sides of a change in a successful tree are reduced by covers. -/
theorem short_exterior {l r T H : ℕ} (hX : X∈G.initial) (short : ShortChoice G T)
    (hH : (2*p.height+1)*T≤H) (d : ParseChange p l r) (hlr : l≤r) (hr : r≤p.yield.length) :
    ∃ u v : Word A, u.length+v.length≤2*H ∧ u*FreeMonoid.ofList d.factor*v∈G.lang := by
  obtain ⟨f,hf⟩ := ParseChange.factor_short p short (l:=0) (r:=l) (Nat.zero_le _) (hlr.trans hr)
  obtain ⟨g,hg⟩ := ParseChange.factor_short p short (l:=r) (r:=p.yield.length) hr le_rfl
  let all := (f.append d (Nat.zero_le _) hlr).append g (Nat.zero_le _) hr
  have hw := all.factor_mem_shared (Nat.zero_le _) hX short
  have hfactors : all.factor=f.factor++d.factor++g.factor := by
    simp only [all,ParseChange.factor_append]
  rw [hfactors,List.take_zero,List.drop_length] at hw
  refine ⟨FreeMonoid.ofList f.factor,FreeMonoid.ofList g.factor,?_,?_⟩
  · change f.factor.length+g.factor.length≤_
    omega
  · simpa only [FreeMonoid.ofList_append,FreeMonoid.ofList_nil,one_mul,mul_one] using hw

/-- The words of Step 1. The bridge i is a covered gap followed by z. -/
def links (z : Word A) (g : ℕ → Word A) (i : ℕ) : ℕ → Word A
  | 0 => 1
  | n+1 => links z g i n*(g (i+n)*z)

theorem links_split (z : Word A) (g : ℕ → Word A) (i n m : ℕ) :
    links z g i (n+m)=links z g i n*links z g (i+n) m := by
  induction m with
  | zero => exact (mul_one _).symm
  | succ m ih =>
    change links z g i (n+m)*(g (i+(n+m))*z)=links z g i n*(links z g (i+n) m*(g (i+n+m)*z))
    rw [ih,mul_assoc,Nat.add_assoc]

theorem links_length {z : Word A} {g : ℕ → Word A} {F H : ℕ} (hz : z.length≤F)
    (hg : ∀ i, (g i).length≤H) (i n : ℕ) : (z*links z g i n).length≤(n+1)*(F+H) := by
  induction n with
  | zero =>
    change (z*1).length≤_
    rw [mul_one]
    omega
  | succ n ih =>
    change (z*(links z g i n*(g (i+n)*z))).length≤_
    have h := hg (i+n)
    rw [←mul_assoc,FreeMonoid.length_mul,FreeMonoid.length_mul (g _),Nat.succ_mul (n+1)]
    omega

theorem links_end (s : PosWord A →ₙ* S) (z : PosWord A) (g : ℕ → Word A) (i n : ℕ) :
    ∃ u : WithOne S, extendTyping s (z.val*links z.val g i n)=u*(s z : WithOne S) := by
  cases n with
  | zero => exact ⟨1,by change extendTyping s (z.val*1)=_; rw [mul_one,one_mul,extendTyping_pos]⟩
  | succ n =>
    refine ⟨extendTyping s (z.val*links z.val g i n*g (i+n)),?_⟩
    change extendTyping s (z.val*(links z.val g i n*(g (i+n)*z.val)))=_
    rw [←extendTyping_pos s z,←map_mul]
    simp only [mul_assoc]

variable [Fintype S]

set_option maxHeartbeats 1000000 in
/-- Lemma "Few places". Here H bounds (2h+1)T, and the intervals carry
indices from a finite set D of naturals. -/
theorem few_places [Fintype N] (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z) (hz : s z∈I.carrier)
    (hX : X∈G.initial) {ν U T F H : ℕ} (hT : Tight G.lang s a ν) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList ν++post) (hU : 3*U≤ν)
    (short : ShortChoice G T) (hH : (2*p.height+1)*T≤H) (D : Finset ℕ) (l r : ℕ → ℕ)
    (inside : ∀ i∈D, 2*U≤l i ∧ l i<r i ∧ r i≤3*U)
    (ordered : ∀ i∈D, ∀ j∈D, i<j → r i≤l j)
    (sites : ∀ i∈D, Realizes p pre.length a.val.length (l i) (r i) z.val)
    (hF : z.val.length≤F) :
    let k := Fintype.card S
    D.card≤2*k+k^2*(3*Fintype.card N*(5*((k+1)*(F+H))+2*H+1)^2) := by
  classical
  intro k
  let b := a.val.length
  let Λ := (k+1)*(F+H)
  let base := pre.length
  have hYield : p.yield.length=base+ν*b+post.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    rfl
  have mono {i j : ℕ} (h : i≤j) : base+i*b≤base+j*b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right b h) _
  have fit {j : ℕ} (h : j≤ν) : base+j*b≤p.yield.length := by
    rw [hYield]
    exact (mono h).trans (Nat.le_add_right _ _)
  have zpos (w : Word A) : w*z.val≠1 := by
    intro h
    have hl := congrArg FreeMonoid.length h
    have hp := FreeMonoid.length_eq_zero.not.mpr z.property
    rw [FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    omega
  have absorb (d : ℕ) : extendTyping s (a.val^d*z.val)=(s z : WithOne S) := by
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · rw [pow_zero,one_mul,extendTyping_pos]
    · rw [map_mul,type_pow s idem hd,extendTyping_pos,←WithOne.coe_mul,haz]
  -- change only the interval j
  have extend {j : ℕ} (hj : j∈D) {t : ℕ} (ht : t≤l j) :
      Realizes p base b t (r j) (a.val^(l j-t)*z.val) := by
    have hi := inside j hj
    have h := realizes_copies (p:=p) pre post a hWord (i:=t) (k:=l j-t) (by omega)
    rw [Nat.add_sub_of_le ht] at h
    exact h.append (sites j hj) ht hi.2.1.le
  let R (i j : ℕ) : Prop := ∃ γ : Word A, (∃ w, γ=z.val*w) ∧ γ.length≤Λ ∧
    WordDist G.lang (γ*z.val) (a.val^(l j-l i)*z.val)
  apply two_passes R D
  · -- Step 1
    intro E hE hcard
    let f := E.orderEmbOfFin rfl
    have hfE (i : Fin E.card) : f i∈E := Finset.orderEmbOfFin_mem E rfl i
    let at' (i : ℕ) : ℕ := f ⟨min i k,by omega⟩
    have hat (i : ℕ) : at' i∈D := hE (hfE _)
    have step (i : ℕ) (hi : i<k) : at' i<at' (i+1) := by
      apply f.strictMono
      change min i k<min (i+1) k
      omega
    have gap (i : ℕ) : ∃ g : Word A, g.length≤H ∧
        (i<k → Realizes p base b (r (at' i)) (l (at' (i+1))) g) := by
      by_cases h : i<k
      · have ho := ordered _ (hat i) _ (hat (i+1)) (step i h)
        have hi := inside _ (hat (i+1))
        obtain ⟨c,hc⟩ := ParseChange.factor_short p short (mono ho) (fit (by omega))
        exact ⟨FreeMonoid.ofList c.factor,hc.trans hH,fun _ => ⟨c,rfl⟩⟩
      · exact ⟨1,by rw [FreeMonoid.length_one]; exact Nat.zero_le _,fun hi => (h hi).elim⟩
    choose g hg hreal using gap
    have run (i n : ℕ) (hn : i+n≤k) : l (at' i)≤r (at' (i+n)) ∧
        Realizes p base b (l (at' i)) (r (at' (i+n))) (z.val*links z.val g i n) := by
      induction n with
      | zero =>
        refine ⟨(inside _ (hat i)).2.1.le,?_⟩
        change Realizes p base b _ _ (z.val*1)
        rw [mul_one]
        exact sites _ (hat i)
      | succ n ih =>
        obtain ⟨h1,h2⟩ := ih (by omega)
        have ho := ordered _ (hat (i+n)) _ (hat (i+n+1)) (step (i+n) (by omega))
        have hi := (inside _ (hat (i+n+1))).2.1.le
        refine ⟨h1.trans (ho.trans hi),?_⟩
        have h3 := (h2.append (hreal (i+n) (by omega)) h1 ho).append (sites _ (hat (i+n+1)))
          (h1.trans ho) hi
        have he : z.val*links z.val g i (n+1)=z.val*links z.val g i n*g (i+n)*z.val := by
          change z.val*(links z.val g i n*(g (i+n)*z.val))=_
          simp only [mul_assoc]
        rw [he]
        exact h3
    have ne (n : ℕ) : z.val*links z.val g 0 n≠1 := by
      intro h
      have hl := congrArg FreeMonoid.length h
      have hp := FreeMonoid.length_eq_zero.not.mpr z.property
      rw [FreeMonoid.length_mul,FreeMonoid.length_one] at hl
      omega
    let φ (j : Fin (k+1)) : S := s ⟨z.val*links z.val g 0 j.val,ne _⟩
    obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
    wlog hlt : i.val<j.val generalizing i j
    · exact this j i hne.symm he.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (fun h => hne (Fin.ext h.symm)))
    obtain ⟨n,hn⟩ : ∃ n, j.val=i.val+(n+1) := ⟨j.val-i.val-1,by omega⟩
    have hjk := j.isLt
    let μ := extendTyping s (links z.val g i.val (n+1))
    obtain ⟨u,hu⟩ := links_end s z g 0 i.val
    have hret : u*(s z : WithOne S)*μ=u*s z := by
      have h1 : extendTyping s (z.val*links z.val g 0 j.val)=
          extendTyping s (z.val*links z.val g 0 i.val) := by
        have h := congrArg (fun x : S => (x : WithOne S)) he
        change ((s _ : S) : WithOne S)=((s _ : S) : WithOne S) at h
        rw [←extendTyping_pos,←extendTyping_pos] at h
        exact h.symm
      rw [hn,links_split,Nat.zero_add,←mul_assoc,map_mul,hu] at h1
      exact h1
    have hμ := (minimal_cancellation I hz u).2 μ hret
    let γ := z.val*links z.val g i.val n*g (i.val+n)
    have hγ : γ*z.val=z.val*links z.val g i.val (n+1) := by
      change _=z.val*(links z.val g i.val n*(g (i.val+n)*z.val))
      simp only [γ,mul_assoc]
    refine ⟨at' i.val,hfE _,at' j.val,hfE _,?_,γ,⟨links z.val g i.val n*g (i.val+n),mul_assoc _ _ _⟩,?_,?_⟩
    · apply f.strictMono
      change min i.val k<min j.val k
      omega
    · have h1 := links_length hF hg i.val (n+1)
      rw [←hγ,FreeMonoid.length_mul] at h1
      have h2 : (n+1+1)*(F+H)≤Λ := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hrun := run i.val (n+1) (by omega)
      rw [←hn] at hrun
      obtain ⟨hle,c,hc⟩ := hrun
      have hlt' : l (at' i.val)≤l (at' j.val) := by
        have h1 := inside _ (hat i.val)
        have h2 := ordered _ (hat i.val) _ (hat j.val) (by
          apply f.strictMono
          change min i.val k<min j.val k
          omega)
        omega
      obtain ⟨d,hd⟩ := extend (hat j.val) hlt'
      have m1 := c.factor_mem_shared (mono hle) hX short
      have m2 := d.factor_mem_shared (mono hle) hX short
      rw [hc] at m1
      rw [hd] at m2
      rw [hγ]
      have hpos : z.val*links z.val g i.val (n+1)≠1 := hγ ▸ zpos γ
      refine hSub (x:=⟨_,hpos⟩) (y:=⟨_,zpos _⟩) ?_ ⟨_,_,m1,m2⟩
      apply WithOne.coe_inj.mp
      rw [←extendTyping_pos,←extendTyping_pos]
      change extendTyping s (z.val*links z.val g i.val (n+1))=extendTyping s (a.val^_*z.val)
      rw [absorb,map_mul,extendTyping_pos]
      exact hμ
  · -- Steps 3 and 4
    intro i hi c hc E hE hmid
    rcases E.eq_empty_or_nonempty with rfl|hNE
    · exact Nat.zero_le _
    let e := E.equivFin
    let m (j : Fin E.card) : ℕ := (e.symm j).val
    have hm (j : Fin E.card) : m j∈E := (e.symm j).property
    have linc {x y : ℕ} (hx : x∈D) (hy : y∈D) (h : x<y) : l x<l y :=
      (inside x hx).2.1.trans_le (ordered x hx y hy h)
    let Δ := l c-l i
    let δ (j : Fin E.card) := l (m j)-l i
    have hδ (j : Fin E.card) : 0<δ j ∧ δ j<Δ := by
      have h1 := linc hi (hE (hm j)) (hmid _ (hm j)).1
      have h2 := linc (hE (hm j)) hc (hmid _ (hm j)).2.1
      dsimp only [δ,Δ]
      omega
    have hInj : Function.Injective δ := by
      intro x y h
      have h1 := linc hi (hE (hm x)) (hmid _ (hm x)).1
      have h2 := linc hi (hE (hm y)) (hmid _ (hm y)).1
      have h3 : l (m x)=l (m y) := by dsimp only [δ] at h; omega
      have h4 : m x=m y := by
        rcases lt_trichotomy (m x) (m y) with h|h|h
        · exact ((linc (hE (hm x)) (hE (hm y)) h).ne h3).elim
        · exact h
        · exact ((linc (hE (hm y)) (hE (hm x)) h).ne h3.symm).elim
      exact e.symm.injective (Subtype.ext h4)
    choose α hα hαl hαd using fun j => (hmid _ (hm j)).2.2.1
    choose β hβ hβl hβd using fun j => (hmid _ (hm j)).2.2.2
    have hβd' (j : Fin E.card) : WordDist G.lang (β j*z.val) (a.val^(Δ-δ j)*z.val) := by
      have h1 := linc hi (hE (hm j)) (hmid _ (hm j)).1
      have h2 := linc (hE (hm j)) hc (hmid _ (hm j)).2.1
      have he : l c-l (m j)=Δ-δ j := by dsimp only [δ,Δ]; omega
      rw [←he]
      exact hβd j
    have hic := inside i hi
    have hcc := inside c hc
    have hΔ : Δ≤U := by dsimp only [Δ]; omega
    obtain ⟨d,hd⟩ := extend hc (t:=l c-2*Δ) (Nat.sub_le _ _)
    rw [show l c-(l c-2*Δ)=2*Δ by omega] at hd
    obtain ⟨u,v,hE',hGood⟩ := short_exterior hX short hH d
      (mono ((Nat.sub_le _ _).trans hcc.2.1.le)) (fit (by omega))
    rw [hd] at hGood
    have hGood' : u*a.val^(2*Δ)*z.val*v∈G.lang := by simpa only [mul_assoc] using hGood
    refine middle_sites_bound_of_excluded a z u v α β δ Δ Λ (2*H) hδ hInj hα hβ
      hαd hβd' hαl hβl ?_ hE' ?_ hGood'
    · have h1 : 1*(F+H)≤Λ := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
      omega
    · intro q hq hq3 hne hyes
      have h1 : u*a.val^q*(z.val*v)∈G.lang := by simpa only [mul_assoc] using hyes
      have h2 : u*a.val^(2*Δ)*(z.val*v)∈G.lang := by simpa only [mul_assoc] using hGood
      rcases Nat.lt_or_gt_of_ne hne with h|h
      · exact hT.distinct idem hq h (by omega) _ _ ⟨h1,h2⟩
      · exact hT.distinct idem (by omega) h (by omega) _ _ ⟨h2,h1⟩

end P13.OneHole
