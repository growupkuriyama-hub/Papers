import P11.LocalPeriodSitePositions

/-! A least-distance pair supplies the collapse parameter. The
integer greedy argument can then call the actual grammar oracle on
each newly selected finite list of positions. -/

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG FreeMonoid

variable {N A S : Type*} [Semigroup S] [Finite S] {G : BinaryCFG N A} {X Y : N}
variable {p : Parse G X} {a : List A} {copies base : ℕ} {psi : List A}

private theorem pair_of_distinct_mem {B : Type*} {x y : B} {xs : List B}
    (hx : x∈xs) (hy : y∈xs) (hne : x≠y) : (x,y)∈orderedPairs xs ∨ (y,x)∈orderedPairs xs := by
  induction xs with
  | nil => exact (List.not_mem_nil hx).elim
  | cons b bs ih =>
    rcases List.mem_cons.mp hx with rfl | hxTail
    · rcases List.mem_cons.mp hy with he | hy
      · exact (hne he.symm).elim
      · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,rfl⟩))
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨x,hxTail,rfl⟩))
      · exact (ih hxTail hy).imp (List.mem_append_right _) (List.mem_append_right _)

private theorem pair_members {B : Type*} {x y : B} {xs : List B}
    (h : (x,y)∈orderedPairs xs) : x∈xs ∧ y∈xs := by
  obtain ⟨u,v,w,rfl⟩ := mem_orderedPairs.mp h
  exact ⟨by simp,by simp⟩

/-- Use the certified distance-code oracle in the signed-sum selection.
The conditions on the number of starts are explicit. The resulting
codes act in the actual context distribution of the grammar. -/
theorem choose_native_codes (K : MinimalIdeal S) (k : S) (hkK : k∈K.carrier)
    (s : FreeMonoid A →* WithOne S) (hL : WordSubst G.lang s)
    (hk : s (ofList psi)=(k : WithOne S))
    (hLtype : s (ofList a)*s (ofList psi)=s (ofList psi))
    (hRtype : s (ofList psi)*s (ofList a)=s (ofList psi))
    (hId : s (ofList psi)*s (ofList psi)=s (ofList psi))
    {T H m U : ℕ} (short : ShortChoice G T) (alt : Parse G Y)
    {pre post : List A} (hb : pre.length=base)
    (hp : p.yield=pre++powerWord a copies++post) (ha : 0<a.length) (env : AcceptingEnvelope G X)
    (xs : List (FramedSite p Y a copies base)) (hpair : xs.Pairwise (fun v w => v.hi≤w.lo))
    (hψ : ∀ u∈xs, u.replacement alt=psi)
    (hWidth : ∀ u∈xs, ∀ t∈xs, u.hi-u.lo=t.hi-t.lo)
    (hSize : 2≤xs.length) (hU : ∀ v∈xs, v.endCopy≤U) (hH : (2*p.height+1)*T≤H)
    (mass : ∀ j<m, (Nat.card K.carrier)^2*(1+2*3^j)<xs.length) :
    ∃ (v w : FramedSite p Y a copies base) (D g : ℕ) (codes : List (ℕ×List A)),
      (v,w)∈orderedPairs xs ∧ D=w.startCopy-v.startCopy ∧ g=(w.lo-v.hi)/a.length ∧ 0<D ∧ g≤D ∧
      (xs.length-1)*D<U ∧
      let z := ofList psi*(ofList a)^g
      WordDist G.lang (z*z) ((ofList a)^D*z) ∧ codes.length=m ∧
      DistinctSums (codes.map (fun c => c.1+D)) ∧
      ∀ c∈codes, D≤c.1 ∧ c.1<U ∧ 0<c.2.length ∧
        c.2.length≤psi.length+(Nat.card K.carrier)^2*(H+psi.length)+g*a.length ∧
        WordDist G.lang (ofList c.2) ((ofList a)^c.1*z) ∧
        WordDist G.lang (z*(ofList a)^c.1) ((ofList a)^c.1*z) := by
  obtain ⟨v,w,D,hvw,hd,hD,hDpos,hSpan,hLeast⟩ := least_sites xs ha hpair hSize hU
  have hvwMem := pair_members hvw
  let g := (w.lo-v.hi)/a.length
  let z := ofList psi*(ofList a)^g
  let M := (Nat.card K.carrier)^2
  have gD : g≤D := by
    dsimp only [g]
    rw [gap_copies_eq _ _ ha,hD]
    have hs := v.start_lt_end ha
    omega
  have hc := padded_collapse_at_sites s hL short v w alt hb hp env ha hd
    (hWidth v hvwMem.1 w hvwMem.2) (hψ v hvwMem.1) (hψ w hvwMem.2) hLtype hRtype hId
  have hCollapse : WordDist G.lang (z*z) ((ofList a)^D*z) := by
    dsimp only at hc
    rw [distance_eq _ _ ha,←hD] at hc
    exact hc
  let valid (c : ℕ×List A) : Prop :=
    D≤c.1 ∧ c.1<U ∧ 0<c.2.length ∧ c.2.length≤psi.length+M*(H+psi.length)+g*a.length ∧
      WordDist G.lang (ofList c.2) ((ofList a)^c.1*z) ∧
      WordDist G.lang (z*(ofList a)^c.1) ((ofList a)^c.1*z)
  have hOracle (chosen : List ℤ) (hLen : chosen.length=M+1)
      (hIn : ∀ c∈chosen, c∈points xs) (hNodup : chosen.Nodup) :
      ∃ c : ℕ×List A, valid c ∧ ∃ i j, (i,j)∈orderedPairs chosen ∧
          ((c.1+D : ℕ) : ℤ)=(max i j-min i j)+(D : ℤ) := by
    obtain ⟨ys,hy,hDis,hSub⟩ := selected_sites xs ha hpair chosen hNodup hIn
    have hn : ys≠[] := by rintro rfl; simp [hLen] at hy
    rcases ys with _ | ⟨y,ys⟩
    · exact (hn rfl).elim
    obtain ⟨last,q,hVert,hQLen⟩ := SitePath.exists_from_list short alt hb hp y ys hDis
      (fun u hu => hψ u (hSub u hu).1) hH
    have hQLen' : q.len=M := by rw [hQLen]; simp only [List.length_cons,hLen] at hy; omega
    obtain ⟨u,hu,t,ht,hut,c,hcPos,hcLen,hcomm⟩ :=
      q.exists_short_code K k hkK s hL hk hLtype hRtype short alt hb hp ha env
        (by rw [hQLen']) (fun u hu => hψ u (hSub u (hVert ▸ hu)).1)
        (fun u hu t ht => hWidth u (hSub u (hVert ▸ hu)).1 t (hSub t (hVert ▸ ht)).1) g
    obtain ⟨hu₁,hu₂⟩ := hSub u (hVert ▸ hu)
    obtain ⟨ht₁,ht₂⟩ := hSub t (hVert ▸ ht)
    have hs := u.start_lt_of_disjoint t ha hut
    have hInt : (u.startCopy : ℤ)<(t.startCopy : ℤ) := by exact_mod_cast hs
    have hp₂ : (u,t)∈orderedPairs xs := by
      rcases pair_of_distinct_mem hu₁ ht₁ (by intro he; simp [he] at hs) with h | h
      · exact h
      · have hlt := t.start_lt_of_disjoint u ha (orderedPairs_rel hpair h)
        omega
    have h1 := hLeast _ _ hp₂
    have h2 := (t.start_lt_end ha).trans_le (hU t ht₁)
    have hComm := single_installations_share_context u t alt hb hp env ha hut
      (hWidth u hu₁ t ht₁) (hψ u hu₁) (hψ t ht₁)
    simp only [powerWord_ofList,distance_eq _ _ ha] at hComm hcomm
    refine ⟨(t.startCopy-u.startCopy,c),⟨h1,by omega,hcPos,by simpa only [hQLen'] using hcLen,
      hcomm,padded_commutation hL hLtype hRtype hComm g⟩,?_⟩
    rcases pair_of_distinct_mem hu₂ ht₂ hInt.ne with h | h
    · refine ⟨_,_,h,?_⟩
      rw [max_eq_right hInt.le,min_eq_left hInt.le]
      dsimp only
      omega
    · refine ⟨_,_,h,?_⟩
      rw [max_eq_left hInt.le,min_eq_right hInt.le]
      dsimp only
      omega
  obtain ⟨codes,hcLen,hvalid,hDistinct⟩ := choose_distance_codes valid (fun c => c.1+D)
    (points xs) (D : ℤ) M m (by simpa only [points_card xs ha hpair,M] using mass) hOracle
  exact ⟨v,w,D,g,codes,hvw,hD,rfl,hDpos,gD,hSpan,hCollapse,hcLen,hDistinct,hvalid⟩

end P11.FixedTyping.LocalPeriod.FramedSite
