import P11.LocalPeriodSitePositions
import P11.CFGAcceptingEnvelope

/-! One actual template and two shortened exteriors give a common
accepting context for every permutation of the constructed codes. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG BinaryCFG.CutFrontier FreeMonoid

private theorem commute_pow_sum {W : Type*} [Monoid W] {L : Set W} {z a : W}
    (l : List ℕ) (h : ∀ x∈l, WordDist L (z*a^x) (a^x*z)) :
    WordDist L (z*a^l.sum) (a^l.sum*z) := by
  induction l with
  | nil => simp only [List.sum_nil,pow_zero,mul_one,one_mul]; exact WordDist.refl _
  | cons x xs ih =>
    simp only [List.sum_cons,pow_add]
    have h₁ := (h x List.mem_cons_self).append_right (a^xs.sum)
    have h₂ := (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))).append_left (a^x)
    simpa only [mul_assoc] using h₁.trans (by simpa only [←mul_assoc] using h₂)

private theorem value_sum {C : Type*} (D : ℕ) (cs : List (ℕ×C)) :
    (cs.map (fun c => c.1+D)).sum=(cs.map Prod.fst).sum+cs.length*D := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,ih]
    omega

private theorem commute_total {W : Type*} [Monoid W] {L : Set W} {z a : W}
    {D : ℕ} {C : Type*} (cs : List (ℕ×C)) (hD : WordDist L (z*a^D) (a^D*z))
    (hcs : ∀ c∈cs, WordDist L (z*a^c.1) (a^c.1*z)) :
    WordDist L (z*a^((cs.map (fun c => c.1+D)).sum-D))
      (a^((cs.map (fun c => c.1+D)).sum-D)*z) := by
  cases cs with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.zero_sub,pow_zero,mul_one,one_mul];
           exact WordDist.refl _
  | cons c cs =>
    let ds := (c::cs).map Prod.fst ++ List.replicate cs.length D
    have hd : ds.sum=((c::cs).map (fun c => c.1+D)).sum-D := by
      simp only [ds,List.sum_append,List.sum_replicate,nsmul_eq_mul, value_sum,
        List.length_cons,Nat.add_mul,Nat.one_mul]
      change (List.map Prod.fst (c::cs)).sum+cs.length*D=
        (List.map Prod.fst (c::cs)).sum+(cs.length*D+D)-D
      omega
    rw [←hd]
    apply commute_pow_sum
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact hcs u hu
    · rw [List.eq_of_mem_replicate hx]
      exact hD

private theorem product_ofList {A : Type*} (v : List (ℕ×List A)) :
    (v.map (fun c => ofList c.2)).prod=ofList (v.map Prod.snd).flatten := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.prod_cons,ih,List.flatten_cons,ofList_append]

/-- The accepted exterior is independent of the code order and
has a bound on its total literal length. It is prepared in the
original parse, not in a parse whose height may have increased
during site replacement. -/
theorem permutations_have_short_exterior
    {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
    (env : AcceptingEnvelope G X) {a : List A} {copies base T D g : ℕ}
    (short : ShortChoice G T) (v : FramedSite p Y a copies base) (alt : Parse G Y)
    {pre post psi : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (ha : 0<a.length) (hpsi : v.replacement alt=psi)
    (hPad : (v.endCopy-v.startCopy)+g=D)
    (cs : List (ℕ×List A)) (hne : cs≠[])
    (hFit : v.startCopy+(cs.map (fun c => c.1+D)).sum≤copies)
    (hℓ : v.endCopy-v.startCopy≤(cs.map (fun c => c.1+D)).sum)
    (hDC : D≤(cs.map (fun c => c.1+D)).sum)
    (hbase : WordDist G.lang ((ofList psi*(ofList a)^g)*(ofList a)^D)
      ((ofList a)^D*(ofList psi*(ofList a)^g)))
    (hcollapse : WordDist G.lang ((ofList psi*(ofList a)^g)*(ofList psi*(ofList a)^g))
      ((ofList a)^D*(ofList psi*(ofList a)^g)))
    (hcs : ∀ c∈cs,
      WordDist G.lang (ofList c.2) ((ofList a)^c.1*(ofList psi*(ofList a)^g)) ∧
      WordDist G.lang ((ofList psi*(ofList a)^g)*(ofList a)^c.1)
        ((ofList a)^c.1*(ofList psi*(ofList a)^g))) :
    ∃ l r : List A, l.length+r.length≤env.width+2*((2*p.height+1)*T) ∧
      ∀ ds : List (ℕ×List A), ds.Perm cs → ofList (l++(ds.map Prod.snd).flatten++r)∈G.lang := by
  let V := (cs.map (fun c => c.1+D)).sum
  let n := V-D
  let j := (v.startCopy+V)*a.length
  let i := v.endCopy*a.length
  let rcut := base+j
  let z := ofList psi*(ofList a)^g
  have hbeg := v.lo_eq_mul ha
  have hend := v.hi_eq_mul ha
  have hle := (v.start_lt_end ha).le
  have he₀ : v.endCopy≤v.startCopy+V := by dsimp only [V] at *; omega
  have hij : i≤j := Nat.mul_le_mul_right _ he₀
  have h₁ : v.hi≤rcut := by rw [hend]; exact Nat.add_le_add_left hij _
  have hj : j≤(powerWord a copies).length := by
    rw [powerWord_length]; exact Nat.mul_le_mul_right _ hFit
  have h₂ : rcut≤p.yield.length := by
    rw [hp,List.length_append,List.length_append,hb]; dsimp only [rcut]; omega
  obtain ⟨l,_,hl⟩ := Region.exists_short short p (Nat.zero_le v.lo)
    (v.aligned_le.trans (h₁.trans h₂))
  obtain ⟨r,_,hr⟩ := Region.exists_short short p h₂ le_rfl
  obtain ⟨mid,hm,_⟩ := Region.exists_short short p h₁ h₂
  obtain ⟨site,hsite⟩ := v.replacement_recipe short alt hb hp
  have hwidth : rcut-v.hi=j-i := by rw [hend]; exact Nat.add_sub_add_left _ _ _
  have hquot : (j-i)/a.length=(v.startCopy+V)-v.endCopy := by
    dsimp only [j,i]
    rw [←Nat.sub_mul,Nat.mul_div_cancel _ ha]
  have hexp : v.startCopy+V-v.endCopy=g+n := by dsimp only [n,V] at *; omega
  have hOld : mid.word false=powerWord a (g+n) := by
    rw [hm,hwidth,show v.hi=pre.length+i by rw [hb]; exact hend,hp,slice_middle _ _ _ (by omega)]
    have hDivI : a.length∣i := dvd_mul_left _ _
    have hDivJ : a.length∣j := dvd_mul_left _ _
    rw [aligned_slice a ha hDivI (Nat.dvd_sub hDivJ hDivI) (by omega),hquot,hexp]
  let left := env.left++l.word true
  let right := r.word true++env.right
  let whole : Recipe p 0 p.yield.length :=
    .add l true (site.run (.add mid false (.add r true (.empty _))))
  have hword := env.accepting_recipe whole
  have hLit : ofList left*(z*(ofList a)^n)*ofList right ∈ G.lang := by
    simpa only [whole, left,right, z,Recipe.word,Recipe.word_run,hsite,hpsi,hOld,List.append_nil,
      ofList_append,powerWord_ofList,pow_add,mul_assoc] using hword
  have hn := commute_total cs hbase (fun c hc => (hcs c hc).2)
  have hAcc : ofList left*((ofList a)^n*z)*ofList right∈G.lang := (hn _ _).mp hLit
  refine ⟨left,right,?_,?_⟩
  · simp only [left,right,List.length_append,AcceptingEnvelope.width]
    omega
  · intro ds hperm
    have hd : ds≠[] := fun h => hne (List.Perm.nil_eq (h ▸ hperm)).symm
    let pairs := ds.map (fun c => (c.1,ofList c.2))
    have hh : ∀ x∈pairs, WordDist G.lang x.2 ((ofList a)^x.1*z) ∧
        WordDist G.lang (z*(ofList a)^x.1) ((ofList a)^x.1*z) := by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      exact hcs c (hperm.mem_iff.mp hc)
    have hnp : pairs≠[] := fun h => hd (List.map_eq_nil_iff.mp h)
    obtain ⟨k,hk,hw⟩ := codes_have_total D hcollapse pairs hnp hh
    have hkv : k+D=V := by
      simp only [pairs,List.map_map,Function.comp_def] at hk
      exact hk.trans ((hperm.map (fun x => x.1+D)).sum_eq)
    have hkn : k=n := by unfold n; omega
    have hprod : (pairs.map Prod.snd).prod=ofList (ds.map Prod.snd).flatten := by
      simpa only [pairs,List.map_map,Function.comp_def] using product_ofList ds
    rw [hkn,hprod] at hw
    simpa only [ofList_append] using (hw _ _).mpr hAcc

end P11.FixedTyping.LocalPeriod
