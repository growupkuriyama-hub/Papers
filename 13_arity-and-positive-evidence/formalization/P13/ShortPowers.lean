import P13.FewPlaces
import P13.GreedyCutSpelling
import P13.AlignedSiteChange
import Mathlib.Tactic.Ring

/-! Section 6.4 of the edition of 25 December 2026, second part:
"A short change into the minimal ideal" and "Short powers", by the
printed construction. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Transient

variable {A N S : Type*} [Semigroup S]
variable {G : BinaryCFG N A}

/-- The number of blocks and of copies in the printed lemma. -/
def idealBlocks (S : Type*) [Fintype S] := Fintype.card S*((Fintype.card S).factorial-1)+1
def idealCopies (S : Type*) [Fintype S] (b H : ℕ) := idealBlocks S*(H/b+3)

section Descent
variable [Fintype S] {X Z : N} {p : Parse G X}

set_option maxHeartbeats 1000000 in
/-- Lemma "A short change into the minimal ideal". The parse p may be a
subtree; C is its context in a successful tree. -/
theorem short_change_minimal (I : MinimalIdeal S) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (s : PosWord A →ₙ* S) (hF : FibreCondition I s) (a : PosWord A) (idem : s a*s a=s a)
    {ν R T H : ℕ} (hT : Tight G.lang s a ν) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (hR : R≤ν)
    (short : ShortChoice G T) (hH : (2*p.height+1)*T≤H) {K : ℕ}
    (hK : K+idealCopies S a.val.length H≤R) :
    ∃ y : PosWord A, Realizes p pre.length a.val.length K (K+idealCopies S a.val.length H) y.val ∧
      y.val.length< idealCopies S a.val.length H*a.val.length ∧ s y∈I.carrier := by
  classical
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let d := (Fintype.card S).factorial
  have hd : 0<d := Nat.factorial_pos _
  let q := idealBlocks S
  obtain ⟨g,hg⟩ : ∃ g, g=H/b+1 := ⟨_,rfl⟩
  have hB : idealCopies S b H=q*(g+2) := by rw [hg]; rfl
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
  have pos_le {j : ℕ} (h : j≤R) : pre.length+j*b≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b h) _).trans (Nat.le_add_right _ _)
  have middle (i : ℕ) : ∃ u : Word A, u.length≤H ∧
      (i<q → Realizes p pre.length b (c i+1) (c i+1+g) u) := by
    by_cases hi : i<q
    · have hc : c i+1+g≤R := by
        have h1 := hcs i
        have h2 := hcm (show i+1≤q from hi)
        omega
      obtain ⟨e,he⟩ := ParseChange.factor_short p short
        (Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_add_right (c i+1) g)) pre.length) (pos_le hc)
      exact ⟨FreeMonoid.ofList e.factor,he.trans hH,fun _ => ⟨e,rfl⟩⟩
    · exact ⟨1,by rw [FreeMonoid.length_one]; exact Nat.zero_le _,fun h => (hi h).elim⟩
  choose u hu hreal using middle
  let z (i : ℕ) : PosWord A := ⟨a.val*u i*a.val,by
    intro h
    have hl := congrArg FreeMonoid.length h
    rw [FreeMonoid.length_mul,FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    change b+(u i).length+b=0 at hl
    omega⟩
  have hzlen (i : ℕ) : (z i).val.length+1≤(g+2)*b := by
    change (a.val*u i*a.val).length+1≤_
    rw [FreeMonoid.length_mul,FreeMonoid.length_mul,Nat.add_mul]
    have := hu i
    change b+(u i).length+b+1≤_
    omega
  have hzl (i : ℕ) : s a*s (z i)=s (z i) := by
    apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,←extendTyping_pos s (z i)]
    change (s a : WithOne S)*extendTyping s (a.val*u i*a.val)=extendTyping s (a.val*u i*a.val)
    rw [map_mul,map_mul,extendTyping_pos,←mul_assoc,←mul_assoc,←WithOne.coe_mul,idem]
  have hzr (i : ℕ) : s (z i)*s a=s (z i) := by
    apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,←extendTyping_pos s (z i)]
    change extendTyping s (a.val*u i*a.val)*(s a : WithOne S)=extendTyping s (a.val*u i*a.val)
    rw [map_mul,map_mul,extendTyping_pos,mul_assoc,←WithOne.coe_mul,idem]
  -- The same type occurs for |S|! blocks.
  obtain ⟨x,hx⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun i : Fin q => s (z i.val))
    (n:=d-1) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨E,hE,hEc⟩ := Finset.exists_subset_card_eq (show d≤_ by exact (by omega : d≤d-1+1).trans hx)
  let D : Finset ℕ := E.map Fin.valEmbedding
  have hDc : D.card=d := (Finset.card_map _).trans hEc
  have hDq : D⊆Finset.range q := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_range.mpr j.isLt
  have hDx (i : ℕ) (hi : i∈D) : s (z i)=x := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp (hE hj)).2
  have hDne : D.Nonempty := Finset.card_pos.mp (hDc ▸ hd)
  obtain ⟨i₀,hi₀⟩ := hDne
  have hex : (s a : WithOne S)*x=x := by rw [←WithOne.coe_mul,←hDx i₀ hi₀,hzl]
  have hxe : (x : WithOne S)*s a=x := by rw [←WithOne.coe_mul,←hDx i₀ hi₀,hzr]
  let old : PosWord A := ⟨a.val^(g+2),pow_ne_one a (by omega)⟩
  have holdT : s old=s a := type_posPow s idem (by omega)
  let ζ (i : ℕ) : PosWord A := if i∈D then z i else old
  let cnt (n : ℕ) := ∑ i∈Finset.range n,if i∈D then 1 else 0
  have hcntq : cnt q=d := by
    change (∑ i∈Finset.range q,if i∈D then 1 else 0)=d
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hDq,Finset.sum_const,hDc]
    exact Nat.mul_one d
  have hblock (i : ℕ) (hi : i<q) : Realizes p pre.length b (c i) (c (i+1)) (ζ i).val := by
    have hc : c (i+1)≤R := (hcm hi).trans hcq
    have hs := hcs i
    by_cases h : i∈D
    · have h1 := realizes_copies (p:=p) pre post a hWord (i:=c i) (k:=1) (by omega)
      have h2 := realizes_copies (p:=p) pre post a hWord (i:=c i+1+g) (k:=1) (by omega)
      rw [pow_one] at h1 h2
      have h3 := (h1.append (hreal i hi) (by omega) (by omega)).append h2 (by omega) (by omega)
      rw [hs,show c i+(g+2)=c i+1+g+1 by omega]
      simp only [ζ,if_pos h]
      exact h3
    · rw [hs]
      simp only [ζ,if_neg h]
      exact realizes_copies (p:=p) pre post a hWord (by omega)
  have hrun (n : ℕ) (hn : n<q) : Realizes p pre.length b (c 0) (c (n+1)) (segment ζ 0 n).val := by
    induction n with
    | zero => exact hblock 0 hn
    | succ n ih =>
      rw [segment,PosWord.val_mul,Nat.zero_add]
      exact (ih (by omega)).append (hblock (n+1) hn) (hcm (Nat.zero_le _)) (hcm (Nat.le_succ _))
  have hlen (n : ℕ) : (segment ζ 0 n).val.length+cnt (n+1)≤(n+1)*((g+2)*b) := by
    have one (i : ℕ) : (ζ i).val.length+(if i∈D then 1 else 0)≤(g+2)*b := by
      by_cases h : i∈D
      · simp only [ζ,if_pos h]
        exact hzlen i
      · simp only [ζ,if_neg h,Nat.add_zero]
        exact (length_word_pow a.val (g+2)).le
    induction n with
    | zero =>
      have h := one 0
      simpa only [segment,cnt,Nat.zero_add,Finset.sum_range_one,Nat.one_mul] using h
    | succ n ih =>
      have h := one (n+1)
      have hc : cnt (n+1+1)=cnt (n+1)+(if n+1∈D then 1 else 0) := Finset.sum_range_succ _ _
      rw [segment,PosWord.val_mul,FreeMonoid.length_mul,Nat.zero_add,hc,Nat.succ_mul (n+1)]
      omega
  have eat (n : ℕ) : (s a : WithOne S)*x^n*s a=s a*x^n := by
    cases n with
    | zero => rw [pow_zero,mul_one,←WithOne.coe_mul,idem]
    | succ n => rw [mul_assoc,pow_succ,mul_assoc,hxe]
  have htype (n : ℕ) : (s (segment ζ 0 n) : WithOne S)=s a*x^(cnt (n+1)) := by
    have one (i : ℕ) (e : WithOne S) (he : e*s a=e) :
        e*(s (ζ i) : WithOne S)=e*x^(if i∈D then 1 else 0) := by
      by_cases h : i∈D
      · simp only [ζ,if_pos h,pow_one,hDx i h]
      · simp only [ζ,if_neg h,pow_zero,mul_one,holdT,he]
    induction n with
    | zero =>
      have h := one 0 (s a) (by rw [←WithOne.coe_mul,idem])
      have h0 : (s a : WithOne S)*s (ζ 0)=s (ζ 0) := by
        rw [←WithOne.coe_mul]
        congr 1
        by_cases h : 0∈D
        · simp only [ζ,if_pos h]
          exact hzl 0
        · simp only [ζ,if_neg h,holdT,idem]
      rw [h0] at h
      simpa only [segment,cnt,Nat.zero_add,Finset.sum_range_one] using h
    | succ n ih =>
      have hc : cnt (n+1+1)=cnt (n+1)+(if n+1∈D then 1 else 0) := Finset.sum_range_succ _ _
      rw [segment,map_mul,WithOne.coe_mul,ih,Nat.zero_add,one (n+1) _ (eat _),hc,pow_add,mul_assoc]
  have hq1 : q-1+1=q := Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le _))
  let y := segment ζ 0 (q-1)
  have hreal' : Realizes p pre.length b K (K+idealCopies S b H) y.val := by
    have h := hrun (q-1) (by omega)
    rw [hq1] at h
    have h0 : c 0=K := by dsimp only [c]; rw [Nat.zero_mul,Nat.add_zero]
    rw [h0] at h
    rw [hB]
    exact h
  have hylen : y.val.length< idealCopies S b H*b := by
    have h := hlen (q-1)
    rw [hq1,hcntq] at h
    rw [hB,Nat.mul_assoc]
    change y.val.length+d≤_ at h
    omega
  have hytype : (s y : WithOne S)=(x : WithOne S)^d := by
    have h := htype (q-1)
    rw [hq1,hcntq] at h
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have h1 : (s a : WithOne S)*x^d=x^d := by rw [hm,pow_succ',←mul_assoc,hex]
    exact h.trans h1
  refine ⟨y,hreal',hylen,?_⟩
  by_contra hmin
  have hyid : s y*s y=s y := by
    apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,hytype]
    exact Observation.factorial_idempotent x
  have hay : s a*s y=s y := by
    apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,hytype]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hm,pow_succ',←mul_assoc,hex]
  have h1 := hF (s y) hyid hmin (a*y) y (by rw [map_mul,hay]) rfl
  rw [PosWord.val_mul,←mul_assoc] at h1
  have h2 : a.val*y.val=y.val*a.val := mul_right_cancel h1
  obtain ⟨r,i,j,hi,hj⟩ := commute_common_power _ _ h2
  have hipos : 0< i := Nat.pos_of_ne_zero fun h => a.property (by rw [hi,h,pow_zero])
  have hjpos : 0<j := Nat.pos_of_ne_zero fun h => y.property (by rw [hj,h,pow_zero])
  have hsame : s y=s a := by
    apply WithOne.coe_inj.mp
    calc
      (s y : WithOne S)=extendTyping s (y.val^i) := (type_pow s hyid hipos).symm
      _ = extendTyping s (a.val^j) := by rw [hj,hi,←pow_mul,←pow_mul,Nat.mul_comm]
      _ = s a := type_pow s idem hjpos
  have hBpos : 0< idealCopies S b H := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨e,he⟩ := hreal'
  obtain ⟨o,ho⟩ := realizes_copies (p:=p) pre post a hWord hK
  have hle : pre.length+K*b≤pre.length+(K+idealCopies S b H)*b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_add_right _ _)) _
  have m1 := e.factor_mem_in_context C hZ short hle
  have m2 := o.factor_mem_in_context C hZ short hle
  rw [he] at m1
  rw [ho] at m2
  have h3 := hT y (idealCopies S b H) hBpos ((Nat.le_add_left _ _).trans (hK.trans hR)) hsame ⟨_,_,m1,m2⟩
  exact (Nat.not_lt_of_ge h3) hylen
end Descent

section Subtrees
variable {X : N}

/-- One of the whole subtrees that cover a suffix is long. -/
theorem suffix_subtree (p : Parse G X) (K l : ℕ) (hl : l≤p.yield.length)
    (h : p.height*K<p.yield.length-l) :
    ∃ (Y : N) (c : ParseContext G Y X) (q : Parse G Y), c.plug q=p ∧ l≤c.prefixWord.length ∧
      K<q.yield.length := by
  induction p generalizing l with
  | @leaf X a hr =>
    simp only [Parse.height,Parse.yield,List.length_singleton,Nat.one_mul] at h hl
    exact ⟨X,.hole,.leaf hr,rfl,by change l≤0; omega,by change K<1; omega⟩
  | @unit X Y hr p ih =>
    obtain ⟨V,c,q,h1,h2,h3⟩ := ih l hl (by
      simp only [Parse.height,Parse.yield,Nat.succ_mul] at h
      omega)
    exact ⟨V,.unit hr c,q,congrArg (Parse.unit hr) h1,h2,h3⟩
  | @fork X Y Z hr p q ihp ihq =>
    simp only [Parse.height,Parse.yield,List.length_append,Nat.succ_mul] at h hl
    have hp := Nat.mul_le_mul_right K (le_max_left p.height q.height)
    have hq := Nat.mul_le_mul_right K (le_max_right p.height q.height)
    by_cases hlp : l≤p.yield.length
    · by_cases hK : K<q.yield.length
      · exact ⟨Z,.right hr p .hole,q,rfl,by
          change l≤(p.yield++[]).length
          rwa [List.append_nil],hK⟩
      · obtain ⟨V,c,t,h1,h2,h3⟩ := ihp l hlp (by omega)
        exact ⟨V,.left hr c q,t,congrArg (fun p => Parse.fork hr p q) h1,h2,h3⟩
    · obtain ⟨V,c,t,h1,h2,h3⟩ := ihq (l-p.yield.length) (by omega) (by omega)
      refine ⟨V,.right hr p c,t,congrArg (fun q => Parse.fork hr p q) h1,?_,h3⟩
      change l≤(p.yield++c.prefixWord).length
      rw [List.length_append]
      omega

theorem prefix_subtree (p : Parse G X) (K r : ℕ) (hr : r≤p.yield.length) (h : p.height*K<r) :
    ∃ (Y : N) (c : ParseContext G Y X) (q : Parse G Y), c.plug q=p ∧
      c.prefixWord.length+q.yield.length≤r ∧ K<q.yield.length := by
  induction p generalizing r with
  | @leaf X a hR =>
    simp only [Parse.height,Parse.yield,List.length_singleton,Nat.one_mul] at h hr
    exact ⟨X,.hole,.leaf hR,rfl,by change 0+1≤r; omega,by change K<1; omega⟩
  | @unit X Y hR p ih =>
    obtain ⟨V,c,q,h1,h2,h3⟩ := ih r hr (by
      simp only [Parse.height,Nat.succ_mul] at h
      omega)
    exact ⟨V,.unit hR c,q,congrArg (Parse.unit hR) h1,h2,h3⟩
  | @fork X Y Z hR p q ihp ihq =>
    simp only [Parse.height,Parse.yield,List.length_append,Nat.succ_mul] at h hr
    have hp := Nat.mul_le_mul_right K (le_max_left p.height q.height)
    have hq := Nat.mul_le_mul_right K (le_max_right p.height q.height)
    by_cases hrp : p.yield.length≤r
    · by_cases hK : K<p.yield.length
      · exact ⟨Y,.left hR .hole q,p,rfl,by change 0+p.yield.length≤r; omega,hK⟩
      · obtain ⟨V,c,t,h1,h2,h3⟩ := ihq (r-p.yield.length) (by omega) (by omega)
        refine ⟨V,.right hR p c,t,congrArg (fun q => Parse.fork hR p q) h1,?_,h3⟩
        change (p.yield++c.prefixWord).length+t.yield.length≤r
        rw [List.length_append]
        omega
    · obtain ⟨V,c,t,h1,h2,h3⟩ := ihp r (by omega) (by omega)
      exact ⟨V,.left hR c q,t,congrArg (fun p => Parse.fork hR p q) h1,h2,h3⟩

/-- An interval longer than (2h+1)K contains a whole subtree with a
yield longer than K. -/
theorem interval_subtree (p : Parse G X) (K l r : ℕ) (hr : r≤p.yield.length)
    (h : (2*p.height+1)*K<r-l) :
    ∃ (Y : N) (c : ParseContext G Y X) (q : Parse G Y), c.plug q=p ∧ l≤c.prefixWord.length ∧
      c.prefixWord.length+q.yield.length≤r ∧ K<q.yield.length := by
  induction p generalizing l r with
  | @leaf X a hR =>
    simp only [Parse.height,Parse.yield,List.length_singleton] at h hr
    exact ⟨X,.hole,.leaf hR,rfl,by change l≤0; omega,by change 0+1≤r; omega,by change K<1; omega⟩
  | @unit X Y hR p ih =>
    obtain ⟨V,c,q,h1,h2,h3,h4⟩ := ih l r hr (by
      refine (Nat.mul_le_mul_right K ?_).trans_lt h
      simp only [Parse.height]
      omega)
    exact ⟨V,.unit hR c,q,congrArg (Parse.unit hR) h1,h2,h3,h4⟩
  | @fork X Y Z hR p q ihp ihq =>
    simp only [Parse.height,Parse.yield,List.length_append] at h hr
    let M := max p.height q.height
    have hp : p.height≤M := le_max_left _ _
    have hq : q.height≤M := le_max_right _ _
    have hpK := Nat.mul_le_mul_right K hp
    have hqK := Nat.mul_le_mul_right K hq
    have he : (2*(M+1)+1)*K=M*K+M*K+3*K := by ring
    change (2*(M+1)+1)*K<r-l at h
    by_cases h1 : r≤p.yield.length
    · obtain ⟨V,c,t,a1,a2,a3,a4⟩ := ihp l r h1
        ((Nat.mul_le_mul_right K (by omega)).trans_lt h)
      exact ⟨V,.left hR c q,t,congrArg (fun p => Parse.fork hR p q) a1,a2,a3,a4⟩
    by_cases h2 : p.yield.length≤l
    · obtain ⟨V,c,t,a1,a2,a3,a4⟩ := ihq (l-p.yield.length) (r-p.yield.length) (by omega)
        ((Nat.mul_le_mul_right K (show 2*q.height+1≤2*(M+1)+1 by omega)).trans_lt (by omega))
      refine ⟨V,.right hR p c,t,congrArg (fun q => Parse.fork hR p q) a1,?_,?_,a4⟩
      · change l≤(p.yield++c.prefixWord).length
        rw [List.length_append]
        omega
      · change (p.yield++c.prefixWord).length+t.yield.length≤r
        rw [List.length_append]
        omega
    rw [he] at h
    by_cases h3 : p.height*K<p.yield.length-l
    · obtain ⟨V,c,t,a1,a2,a3⟩ := suffix_subtree p K l (by omega) h3
      have hy := congrArg (fun p => p.yield.length) a1
      change (c.plug t).yield.length=p.yield.length at hy
      rw [c.plug_yield,List.length_append,List.length_append] at hy
      exact ⟨V,.left hR c q,t,congrArg (fun p => Parse.fork hR p q) a1,a2,by
        change c.prefixWord.length+_≤r
        omega,a3⟩
    · obtain ⟨V,c,t,a1,a2,a3⟩ := prefix_subtree q K (r-p.yield.length) (by omega) (by omega)
      refine ⟨V,.right hR p c,t,congrArg (fun q => Parse.fork hR p q) a1,?_,?_,a3⟩
      · change l≤(p.yield++c.prefixWord).length
        rw [List.length_append]
        omega
      · change (p.yield++c.prefixWord).length+t.yield.length≤r
        rw [List.length_append]
        omega

theorem plug_height {Y : N} (c : ParseContext G Y X) (q : Parse G Y) : q.height≤(c.plug q).height := by
  induction c with
  | hole => exact le_rfl
  | unit h c ih => exact ih.trans (Nat.le_succ _)
  | left h c t ih => exact (ih.trans (le_max_left _ _)).trans (Nat.le_succ _)
  | right h t c ih => exact (ih.trans (le_max_right _ _)).trans (Nat.le_succ _)

/-- Replacing one whole subtree is a change on its yield. -/
theorem graft {Y : N} {p : Parse G X} (c : ParseContext G Y X) (q alt : Parse G Y) (h : c.plug q=p) :
    ∃ d : ParseChange p c.prefixWord.length (c.prefixWord.length+q.yield.length),
      d.factor=alt.yield := by
  let x : Located G := ⟨c.prefixWord.length,⟨Y,⟨q,alt⟩⟩⟩
  let d : ParseChange p c.prefixWord.length (c.prefixWord.length+q.yield.length) :=
    { edits := [x]
      sorted := List.pairwise_singleton _ _
      inside := by
        intro v hv
        have he := List.mem_singleton.mp hv
        subst v
        exact ⟨le_rfl,le_rfl⟩
      actual := by
        intro v hv
        have he := List.mem_singleton.mp hv
        subst v
        exact ⟨c,h,rfl⟩ }
  refine ⟨d,?_⟩
  have hd : d.factor=slice (p.yield.take (c.prefixWord.length+q.yield.length)) c.prefixWord.length
      (c.prefixWord.length-c.prefixWord.length)++alt.yield++
        (p.yield.take (c.prefixWord.length+q.yield.length)).drop (c.prefixWord.length+q.yield.length) := rfl
  rw [hd,Nat.sub_self,List.drop_take_self,List.append_nil]
  simp only [slice,List.take_zero,List.nil_append]

end Subtrees
end P13.OneHole
