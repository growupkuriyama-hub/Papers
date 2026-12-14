import KuriyamaMathlib.Families.WeakFCPPositiveS23

/-! Soundness of S2 and S3. Prefixing a balanced block does not
change the first-block inequality. Prefixing F makes its balanced
block the new first block and moves the old prefix into HashTail. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem hash_cons_mem (v : Word Letter) (hv : v∈V) : hash::v∈HashTail := by
  obtain ⟨w,hw,y,hy,he⟩ := V_decompose v hv
  obtain ⟨blocks,hblocks,hy⟩ := hy
  refine ⟨w::blocks,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hw
    · exact hblocks x hx
  · rw [he,hy]
    rfl

theorem V0_singleton_ab (s : Letter) (hs : s=a ∨ s=b) : [s]∈V0 := by
  intro t ht
  have he : t=s := by simpa using ht
  rwa [he]


theorem s2_balanced_prepend {p x : Word Letter}
    (hp : p∈Balanced) (hx : x∈L2) : p++x∈L2 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  refine ⟨p++w,V0_append _ _ hp.1 hw,y,hy,z,hz,i,j,?_,?_⟩
  · simp only [List.count_append]
    have hb := hp.2
    omega
  · simp only [List.append_assoc]

theorem s2_favored_prepend {x : Word Letter} (hx : x∈L2) :
    [a]++x∈L2 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  refine ⟨[a]++w,V0_append _ _ (by simp [V0]) hw,y,hy,z,hz,i,j,?_,?_⟩
  · simp [List.count_append]
    omega
  · simp only [List.append_assoc]

theorem s2_hash_prepend {p x : Word Letter}
    (hp : p∈positiveYield F) (hx : x∈L2) : p++x∈L2 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hp
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  have hv' : v++w++y∈V :=
    V_append _ _ (V_append _ _ hv (V0_subset_V hw)) (hashTail_subset_V hy)
  refine ⟨u,hu.1,hash::(v++w++y),hash_cons_mem _ hv',z,hz,i,j,?_,?_⟩
  · have hb := hu.2
    omega
  · simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem s2_binary_append (s : Letter) (hs : s=a ∨ s=b)
    {x : Word Letter} (hx : x∈L2) : x++[s]∈L2 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  exact ⟨w,hw,y,hy,z++[s],V0_append _ _ hz (V0_singleton_ab s hs),i,j,hc,
    by simp only [List.append_assoc]⟩

def s2Family (A : PositiveNT) : Set (Word Letter) :=
  if A=S2 then positiveYield S2 else LeastClosedLanguage positiveRules A

theorem s2Family_subset (A : PositiveNT) :
    s2Family A ⊆ LeastClosedLanguage positiveRules A := by
  by_cases h : A=S2
  · subst A
    simpa [s2Family] using positive_S2_complete
  · simp [s2Family,h]

theorem s2Family_closed : GrammarClosed positiveRules s2Family := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=S2
  · subst A
    change rhs∈positiveRhs S2 at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    change w∈L2
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨q,t,rfl,hq,ht⟩ := hy
      have ht' : t=[] := ht
      subst t
      have hp' := s2Family_subset H hp
      have hq' := s2Family_subset E hq
      rw [positive_H_yield] at hp'
      rw [positive_E_yield] at hq'
      obtain ⟨i,rfl⟩ := hp'
      obtain ⟨j,rfl⟩ := hq'
      exact ⟨[],by simp [V0],[],⟨[],by simp,rfl⟩,[],by simp [V0],i,j,by simp,
        by simp [List.append_assoc]⟩
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨x,t,rfl,hx,ht⟩ := hy
      have ht' : t=[] := ht
      subst t
      have hp' := s2Family_subset F hp
      rw [positive_F_yield] at hp'
      have hx' : x∈L2 := by simpa [s2Family,positiveYield] using hx
      simpa only [List.append_nil] using s2_hash_prepend hp' hx'
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨x,t,rfl,hx,ht⟩ := hy
      have ht' : t=[] := ht
      subst t
      have hp' := s2Family_subset Q hp
      rw [positive_Q_yield] at hp'
      have hx' : x∈L2 := by simpa [s2Family,positiveYield] using hx
      simpa only [List.append_nil] using s2_balanced_prepend hp' hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes s2Family S2 [a] [] w).mp hw
      have hx' : x∈L2 := by simpa [s2Family,positiveYield] using hx
      simpa using s2_favored_prepend hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes s2Family S2 [] [a] w).mp hw
      have hx' : x∈L2 := by simpa [s2Family,positiveYield] using hx
      simpa using s2_binary_append a (Or.inl rfl) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes s2Family S2 [] [b] w).mp hw
      have hx' : x∈L2 := by simpa [s2Family,positiveYield] using hx
      simpa using s2_binary_append b (Or.inr rfl) hx'
  · have h := leastClosed_closed positiveRules A
      ⟨rhs,hr,rhsRealizes_mono s2Family_subset hw⟩
    simpa [s2Family,hA] using h

theorem positive_S2_yield : LeastClosedLanguage positiveRules S2=positiveYield S2 := by
  apply Set.Subset.antisymm _ positive_S2_complete
  intro w hw
  have h := leastClosed_subset positiveRules s2Family_closed S2 hw
  simpa [s2Family] using h

theorem s3_balanced_prepend {p x : Word Letter}
    (hp : p∈Balanced) (hx : x∈L3) : p++x∈L3 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  refine ⟨p++w,V0_append _ _ hp.1 hw,y,hy,z,hz,i,j,?_,?_⟩
  · simp only [List.count_append]
    have hb := hp.2
    omega
  · simp only [List.append_assoc]

theorem s3_favored_prepend {x : Word Letter} (hx : x∈L3) :
    [b]++x∈L3 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  refine ⟨[b]++w,V0_append _ _ (by simp [V0]) hw,y,hy,z,hz,i,j,?_,?_⟩
  · simp [List.count_append]
    omega
  · simp only [List.append_assoc]

theorem s3_hash_prepend {p x : Word Letter}
    (hp : p∈positiveYield F) (hx : x∈L3) : p++x∈L3 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hp
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  have hv' : v++w++y∈V :=
    V_append _ _ (V_append _ _ hv (V0_subset_V hw)) (hashTail_subset_V hy)
  refine ⟨u,hu.1,hash::(v++w++y),hash_cons_mem _ hv',z,hz,i,j,?_,?_⟩
  · have hb := hu.2
    omega
  · simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem s3_binary_append (s : Letter) (hs : s=a ∨ s=b)
    {x : Word Letter} (hx : x∈L3) : x++[s]∈L3 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩ := hx
  exact ⟨w,hw,y,hy,z++[s],V0_append _ _ hz (V0_singleton_ab s hs),i,j,hc,
    by simp only [List.append_assoc]⟩

def s3Family (A : PositiveNT) : Set (Word Letter) :=
  if A=S3 then positiveYield S3 else LeastClosedLanguage positiveRules A

theorem s3Family_subset (A : PositiveNT) :
    s3Family A ⊆ LeastClosedLanguage positiveRules A := by
  by_cases h : A=S3
  · subst A
    simpa [s3Family] using positive_S3_complete
  · simp [s3Family,h]

theorem s3Family_closed : GrammarClosed positiveRules s3Family := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=S3
  · subst A
    change rhs∈positiveRhs S3 at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    change w∈L3
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨q,t,rfl,hq,ht⟩ := hy
      have ht' : t=[] := ht
      subst t
      have hp' := s3Family_subset C hp
      have hq' := s3Family_subset J hq
      rw [positive_C_yield] at hp'
      rw [positive_J_yield] at hq'
      obtain ⟨i,rfl⟩ := hp'
      obtain ⟨j,rfl⟩ := hq'
      exact ⟨[],by simp [V0],[],⟨[],by simp,rfl⟩,[],by simp [V0],i,j,by simp,
        by simp [List.append_assoc]⟩
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨x,t,rfl,hx,ht⟩ := hy
      have ht' : t=[] := ht
      subst t
      have hp' := s3Family_subset F hp
      rw [positive_F_yield] at hp'
      have hx' : x∈L3 := by simpa [s3Family,positiveYield] using hx
      simpa only [List.append_nil] using s3_hash_prepend hp' hx'
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨x,t,rfl,hx,ht⟩ := hy
      have ht' : t=[] := ht
      subst t
      have hp' := s3Family_subset Q hp
      rw [positive_Q_yield] at hp'
      have hx' : x∈L3 := by simpa [s3Family,positiveYield] using hx
      simpa only [List.append_nil] using s3_balanced_prepend hp' hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes s3Family S3 [b] [] w).mp hw
      have hx' : x∈L3 := by simpa [s3Family,positiveYield] using hx
      simpa using s3_favored_prepend hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes s3Family S3 [] [a] w).mp hw
      have hx' : x∈L3 := by simpa [s3Family,positiveYield] using hx
      simpa using s3_binary_append a (Or.inl rfl) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes s3Family S3 [] [b] w).mp hw
      have hx' : x∈L3 := by simpa [s3Family,positiveYield] using hx
      simpa using s3_binary_append b (Or.inr rfl) hx'
  · have h := leastClosed_closed positiveRules A
      ⟨rhs,hr,rhsRealizes_mono s3Family_subset hw⟩
    simpa [s3Family,hA] using h

theorem positive_S3_yield : LeastClosedLanguage positiveRules S3=positiveYield S3 := by
  apply Set.Subset.antisymm _ positive_S3_complete
  intro w hw
  have h := leastClosed_subset positiveRules s3Family_closed S3 hw
  simpa [s3Family] using h

end KuriyamaMathlib.WeakFCPWitness
