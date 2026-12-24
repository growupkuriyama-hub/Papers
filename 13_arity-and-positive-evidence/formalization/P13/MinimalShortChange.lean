import P13.CopyChange
import P13.GuardedGroupBound
import P13.FactorialPower
import P11.TransientFibreCondition

/-! Lemma "A short change into the minimal ideal" of the edition of
24 December 2026. A single pigeonhole over prefix types and lengths
modulo |w| replaces the former descent in image size. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

section Words
variable {A : Type*}

theorem length_word_pow (a : Word A) (n : ℕ) : (a^n).length=n*a.length := by
  induction n with
  | zero => simp only [pow_zero,FreeMonoid.length_one,Nat.zero_mul]
  | succ n ih => rw [pow_succ,FreeMonoid.length_mul,ih,Nat.succ_mul]

theorem word_mul_inj {x y u v : Word A} (hl : x.length=y.length) (h : x*u=y*v) : x=y := by
  have hh : x.toList++u.toList=y.toList++v.toList := congrArg FreeMonoid.toList h
  exact FreeMonoid.toList.injective (List.append_inj_left hh hl)

/-- A word commuting with w through a positive power, whose length
is a multiple of |w|, is a power of w itself. -/
theorem eq_pow_of_commuting_power {w v : Word A} {k m : ℕ} (hw : w≠1)
    (hl : v.length=k*w.length) (hc : v^(m+1)*w=w*v^(m+1)) : v=w^k := by
  obtain ⟨r,i,j,hi,hj⟩ := commute_common_power _ _ hc
  have hr : 0<r.length := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hw
    rw [hj,FreeMonoid.length_eq_zero.mp h,one_pow]
  have hlen := congrArg FreeMonoid.length hi
  have hwlen := congrArg FreeMonoid.length hj
  rw [length_word_pow,length_word_pow,hl] at hlen
  rw [length_word_pow] at hwlen
  have hij : i=j*(k*(m+1)) := by
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [←hlen,hwlen]
    ac_rfl
  have hp : v^(m+1)=(w^k)^(m+1) := by
    rw [hi,hij,hj,←pow_mul,←pow_mul]
  rw [pow_succ',pow_succ'] at hp
  exact word_mul_inj (by rw [hl,length_word_pow]) hp

end Words

section Segments
variable {A S : Type*} [Semigroup S]

/-- The product of n+1 consecutive positive words from index i. -/
def segment (z : ℕ → PosWord A) (i : ℕ) : ℕ → PosWord A
  | 0 => z i
  | n+1 => segment z i n*z (i+n+1)

theorem segment_split (z : ℕ → PosWord A) (i n m : ℕ) :
    segment z i (n+1+m)=segment z i n*segment z (i+n+1) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change segment z i (n+1+m)*z (i+(n+1+m)+1)=
      segment z i n*(segment z (i+n+1) m*z (i+n+1+m+1))
    rw [ih,mul_assoc,show i+(n+1+m)+1=i+n+1+m+1 by omega]

theorem segment_length_le {z : ℕ → PosWord A} {F : ℕ} (h : ∀ i, (z i).val.length≤F) (i n : ℕ) :
    (segment z i n).val.length≤(n+1)*F := by
  induction n with
  | zero => simpa only [segment,Nat.zero_add,Nat.one_mul] using h i
  | succ n ih =>
    have hz := h (i+n+1)
    rw [segment,PosWord.val_mul,FreeMonoid.length_mul,Nat.succ_mul (n+1) F]
    exact Nat.add_le_add ih hz

theorem segment_absorb (s : PosWord A →ₙ* S) {e : S} {z : ℕ → PosWord A}
    (h : ∀ i, e*s (z i)=s (z i)) (i n : ℕ) : e*s (segment z i n)=s (segment z i n) := by
  induction n with
  | zero => exact h i
  | succ n ih => rw [segment,map_mul,←mul_assoc,ih]

theorem powSucc_absorb (s : PosWord A →ₙ* S) {e : S} {v : PosWord A} (h : e*s v=s v) (m : ℕ) :
    e*s (PosWord.powSucc v m)=s (PosWord.powSucc v m) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [PosWord.powSucc,map_mul,←mul_assoc,ih]

theorem powSucc_return (s : PosWord A →ₙ* S) {x : S} {v : PosWord A} (h : x*s v=x) (m : ℕ) :
    x*s (PosWord.powSucc v m)=x := by
  induction m with
  | zero => exact h
  | succ m ih => rw [PosWord.powSucc,map_mul,←mul_assoc,ih,h]

theorem exists_idempotent_powSucc [Fintype S] (s : PosWord A →ₙ* S) (v : PosWord A) :
    ∃ m, s (PosWord.powSucc v m)*s (PosWord.powSucc v m)=s (PosWord.powSucc v m) := by
  let m := (Fintype.card S).factorial
  have hm : 0<m := Nat.factorial_pos _
  have hid := Observation.factorial_idempotent (s v)
  refine ⟨m-1,?_⟩
  have he : (s (PosWord.powSucc v (m-1)) : WithOne S)=(s v : WithOne S)^m := by
    rw [←extendTyping_pos,PosWord.val_powSucc,map_pow,extendTyping_pos,Nat.sub_add_cancel hm]
  apply WithOne.coe_inj.mp
  rw [WithOne.coe_mul,he]
  exact hid

end Segments

variable {A N S : Type*} [Semigroup S]
variable {G : BinaryCFG N A} {X Z : N} {p : Parse G X}

/-- An actual aligned change with the literal word w. -/
def Realizes (p : Parse G X) (base b i j : ℕ) (w : Word A) : Prop :=
  ∃ c : ParseChange p (base+i*b) (base+j*b), FreeMonoid.ofList c.factor=w

theorem Realizes.append {base b i j k : ℕ} {u v : Word A}
    (hu : Realizes p base b i j u) (hv : Realizes p base b j k v) (h : i≤j) (h' : j≤k) :
    Realizes p base b i k (u*v) := by
  obtain ⟨c,hc⟩ := hu
  obtain ⟨d,hd⟩ := hv
  have mono {x y : ℕ} (hxy : x≤y) : base+x*b≤base+y*b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right b hxy) base
  refine ⟨c.append d (mono h) (mono h'),?_⟩
  rw [ParseChange.factor_append,FreeMonoid.ofList_append,hc,hd]

theorem realizes_copies (pre post : List A) (a : PosWord A) {R : ℕ}
    (hWord : p.yield=pre++powerWord a.val.toList R++post) {i k : ℕ} (h : i+k≤R) :
    Realizes p pre.length a.val.length i (i+k) (a.val^k) := by
  have hh := unchanged_aligned_power p pre a.val.toList post R i k hWord h
  refine ⟨ParseChange.unchanged p _ _,?_⟩
  have he : (ParseChange.unchanged p (pre.length+i*a.val.length)
      (pre.length+(i+k)*a.val.length)).factor=powerWord a.val.toList k := hh
  rw [he,powerWord_ofList,FreeMonoid.ofList_toList]

/-- The number of blocks and the number of copies in the printed lemma. -/
def shortBlocks (S : Type*) [Fintype S] (b : ℕ) := Fintype.card S*b+1
def shortCopies (S : Type*) [Fintype S] (b H : ℕ) := shortBlocks S b*(H/b+3)

set_option maxHeartbeats 1000000 in
/-- Every aligned interval of B copies in w^R contains a nonempty
aligned interval with a change of length at most q(H+2|w|) and type
in the minimal ideal. Here H=(2h+1)T, q=|M||w|+1, B=q(⌊H/|w|⌋+3). -/
theorem short_change_into_minimal_ideal [Fintype S] (I : MinimalIdeal S)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (s : PosWord A →ₙ* S) (hF : FibreCondition I s) (hSub : SubOne G.lang s)
    (a : PosWord A) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) :
    let b := a.val.length
    let H := (2*p.height+1)*T
    ∀ K, K+shortCopies S b H≤R →
      ∃ w : CopyChange p pre.length b K (shortCopies S b H) (shortBlocks S b*(H+2*b)),
        s w.val.word∈I.carrier := by
  classical
  intro b H K hK
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let q := shortBlocks S b
  obtain ⟨g,hg⟩ : ∃ g, g=H/b+1 := ⟨_,rfl⟩
  have hB : shortCopies S b H=q*(g+2) := by rw [hg]; rfl
  have hHg : H<g*b := by
    have h1 := Nat.mod_add_div H b
    have h2 := Nat.mod_lt H hb
    rw [hg,Nat.add_mul,Nat.one_mul,Nat.mul_comm (H/b) b]
    omega
  let c (i : ℕ) := K+i*(g+2)
  have hcs (i : ℕ) : c (i+1)=c i+(g+2) := by
    change K+(i+1)*(g+2)=K+i*(g+2)+(g+2)
    rw [Nat.succ_mul,Nat.add_assoc]
  have hcm : Monotone c := fun i j h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) K
  have hcq : c q≤R := by rw [hB] at hK; exact hK
  have hYield : p.yield.length=pre.length+R*b+post.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    rfl
  have pos_le {j : ℕ} (h : j≤R) : pre.length+j*b≤p.yield.length := by
    rw [hYield]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b h) _).trans (Nat.le_add_right _ _)
  -- The shortened middle of each block.
  have middle (i : ℕ) : ∃ u : Word A, u.length≤H ∧
      (i<q → Realizes p pre.length b (c i+1) (c i+1+g) u) := by
    by_cases hi : i<q
    · have hc : c i+1+g≤R := by
        have h1 := hcs i
        have h2 := hcm (show i+1≤q from hi)
        omega
      obtain ⟨d,hd⟩ := ParseChange.factor_short p short
        (Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_add_right (c i+1) g)) pre.length) (pos_le hc)
      exact ⟨FreeMonoid.ofList d.factor,hd,fun _ => ⟨d,rfl⟩⟩
    · exact ⟨1,by rw [FreeMonoid.length_one]; exact Nat.zero_le _,fun h => (hi h).elim⟩
  choose u hu hreal using middle
  let z (i : ℕ) : PosWord A := ⟨a.val*u i*a.val,by
    intro h
    have hl := congrArg FreeMonoid.length h
    rw [FreeMonoid.length_mul,FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    change b+(u i).length+b=0 at hl
    omega⟩
  have hzlen (i : ℕ) : (z i).val.length≤H+2*b := by
    change (a.val*u i*a.val).length≤_
    rw [FreeMonoid.length_mul,FreeMonoid.length_mul]
    have := hu i
    change b+(u i).length+b≤_
    omega
  have hztype (i : ℕ) : s a*s (z i)=s (z i) := by
    apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,←extendTyping_pos s (z i)]
    change (s a : WithOne S)*extendTyping s (a.val*u i*a.val)=extendTyping s (a.val*u i*a.val)
    rw [map_mul,map_mul,extendTyping_pos,←mul_assoc,←mul_assoc,←WithOne.coe_mul,idem]
  have hblock (i : ℕ) (hi : i<q) : Realizes p pre.length b (c i) (c (i+1)) (z i).val := by
    have hc : c (i+1)≤R := (hcm hi).trans hcq
    have hs := hcs i
    have h1 := realizes_copies (p:=p) pre post a hWord (i:=c i) (k:=1) (by omega)
    have h2 := realizes_copies (p:=p) pre post a hWord (i:=c i+1+g) (k:=1) (by omega)
    rw [pow_one] at h1 h2
    have h := (h1.append (hreal i hi) (by omega) (by omega)).append h2 (by omega) (by omega)
    rw [hs,show c i+(g+2)=c i+1+g+1 by omega]
    exact h
  have hrun (i n : ℕ) (hn : i+n<q) :
      Realizes p pre.length b (c i) (c (i+n+1)) (segment z i n).val := by
    induction n with
    | zero => exact hblock i hn
    | succ n ih =>
      rw [segment,PosWord.val_mul]
      exact (ih (by omega)).append (hblock (i+n+1) (by omega)) (hcm (by omega)) (hcm (by omega))
  -- One pigeonhole on prefix types and lengths modulo |w|.
  let f (i : Fin q) : S×Fin b :=
    (s (segment z 0 i.val),⟨(segment z 0 i.val).val.length%b,Nat.mod_lt _ hb⟩)
  have hcard : Fintype.card (S×Fin b)<Fintype.card (Fin q) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i.val<j.val generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h => hne (Fin.ext h.symm)))
  have hType : s (segment z 0 i.val)=s (segment z 0 j.val) := congrArg Prod.fst he
  have hMod : (segment z 0 i.val).val.length%b=(segment z 0 j.val).val.length%b :=
    congrArg (fun y : S×Fin b => y.2.val) he
  let n := j.val-i.val-1
  let v := segment z (i.val+1) n
  have hj : j.val=i.val+1+n := by dsimp only [n]; omega
  have hSplit : segment z 0 j.val=segment z 0 i.val*v := by
    have h := segment_split z 0 i.val n
    rw [Nat.zero_add] at h
    rw [hj]
    exact h
  have hReturn : s (segment z 0 i.val)*s v=s (segment z 0 i.val) := by
    rw [←map_mul,←hSplit,hType]
  have hDvd : b∣v.val.length := by
    rw [hSplit,PosWord.val_mul,FreeMonoid.length_mul] at hMod
    have h := (Nat.modEq_iff_dvd' (Nat.le_add_right (segment z 0 i.val).val.length v.val.length)).mp hMod
    rwa [Nat.add_sub_cancel_left] at h
  obtain ⟨m,hm⟩ := exists_idempotent_powSucc s v
  let vv := PosWord.powSucc v m
  have hpf : s (segment z 0 i.val)*s vv=s (segment z 0 i.val) := powSucc_return s hReturn m
  by_cases hmin : s vv∈I.carrier
  · have hin : s (segment z 0 i.val)∈I.carrier := by
      rw [←hpf]
      exact I.mul_mem_left hmin
    have hi := i.isLt
    have hfirst := hrun 0 i.val (by omega)
    rw [Nat.zero_add] at hfirst
    obtain ⟨d,hd⟩ := hfirst
    have hlow : c 0=K := by dsimp only [c]; rw [Nat.zero_mul,Nat.add_zero]
    have hupper : c (i.val+1)≤K+shortCopies S b H := by rw [hB]; exact hcm hi
    have hltc : c 0<c (i.val+1) := by
      have h1 := hcs i.val
      have h2 := hcm (Nat.zero_le i.val)
      omega
    have hlen : d.factor.length≤q*(H+2*b) := by
      have h1 := congrArg FreeMonoid.length hd
      change d.factor.length=_ at h1
      rw [h1]
      exact (segment_length_le hzlen 0 i.val).trans (Nat.mul_le_mul_right _ hi)
    let w : WindowChange p (pre.length+K*b) (pre.length+(K+shortCopies S b H)*b) (q*(H+2*b)) :=
      ⟨pre.length+c 0*b,pre.length+c (i.val+1)*b,by rw [hlow],
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hltc hb) _,
        Nat.add_le_add_left (Nat.mul_le_mul_right b hupper) _,
        pos_le (hupper.trans hK),d,hlen⟩
    refine ⟨⟨w,?_,?_⟩,?_⟩
    · change (pre.length+c 0*b-pre.length)%b=0
      rw [Nat.add_sub_cancel_left,Nat.mul_mod_left]
    · change (pre.length+c (i.val+1)*b-pre.length)%b=0
      rw [Nat.add_sub_cancel_left,Nat.mul_mod_left]
    · have hw : w.word=segment z 0 i.val := Subtype.ext hd
      change s w.word∈I.carrier
      rw [hw]
      exact hin
  · exfalso
    have hComm := hF (s vv) hm hmin
    have hav : s a*s vv=s vv := powSucc_absorb s (segment_absorb s hztype _ _) m
    have h1 := hComm (a*vv) vv (by rw [map_mul,hav]) rfl
    rw [PosWord.val_mul,←mul_assoc] at h1
    have h2 : a.val*vv.val=vv.val*a.val := mul_right_cancel h1
    rw [PosWord.val_powSucc] at h2
    obtain ⟨k,hk⟩ := hDvd
    have hpow : v.val=a.val^k :=
      eq_pow_of_commuting_power a.property (by rw [hk,Nat.mul_comm]) h2.symm
    have hkpos : 0<k := by
      apply Nat.pos_of_ne_zero
      intro h
      apply v.property
      rw [hpow,h,pow_zero]
    have hvlen : v.val.length≤(n+1)*(H+2*b) := segment_length_le hzlen _ _
    have hklt : k<(n+1)*(g+2) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b)
      rw [←hk]
      refine hvlen.trans_lt ?_
      have h3 : H+2*b<(g+2)*b := by rw [Nat.add_mul]; omega
      calc
        _ < (n+1)*((g+2)*b) := Nat.mul_lt_mul_of_pos_left h3 (Nat.succ_pos n)
        _ = b*((n+1)*(g+2)) := by ac_rfl
    have hjq := j.isLt
    have hd := hrun (i.val+1) n (by omega)
    change Realizes p pre.length b _ _ v.val at hd
    rw [hpow] at hd
    let lo := c (i.val+1)
    let hi := c (i.val+1+n+1)
    have hhi : hi=lo+(n+1)*(g+2) := by
      dsimp only [hi,lo,c]
      rw [show i.val+1+n+1=(i.val+1)+(n+1) by omega,Nat.add_mul (i.val+1) (n+1),Nat.add_assoc]
    have hhiR : hi≤R := (hcm (show i.val+1+n+1≤q by omega)).trans hcq
    have hleft := realizes_copies (p:=p) pre post a hWord (i:=0) (k:=lo) (by omega)
    have hright := realizes_copies (p:=p) pre post a hWord (i:=hi) (k:=R-hi) (by omega)
    rw [Nat.zero_add] at hleft
    rw [Nat.add_sub_of_le hhiR] at hright
    have hnew := (hleft.append hd (Nat.zero_le _) (by omega)).append hright (by omega) hhiR
    rw [←pow_add,←pow_add] at hnew
    have hold := realizes_copies (p:=p) pre post a hWord (i:=0) (k:=R) (by omega)
    rw [Nat.zero_add] at hold
    obtain ⟨x,hx⟩ := hnew
    obtain ⟨y,hy⟩ := hold
    have hr0 := Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.zero_le R)) pre.length
    have hx' := x.factor_mem_in_context C hZ short hr0
    have hy' := y.factor_mem_in_context C hZ short hr0
    rw [hx] at hx'
    rw [hy] at hy'
    exact distinct_powers_of_le_period s a hSub idem hR (by omega) (by omega) le_rfl _ _ ⟨hx',hy'⟩

end P13.OneHole
