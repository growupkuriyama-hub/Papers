import KuriyamaMathlib.Families.WeakFCPPositiveSurplus
import KuriyamaMathlib.Families.WeakFCPPositiveT

/-! Completeness for S2 and S3, using the shared surplus and
hash-prefix constructions and the verified elementary blocks. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem positive_append_binary (A : PositiveNT)
    (hra : positiveRules A (wrapRhs A [] [a]))
    (hrb : positiveRules A (wrapRhs A [] [b]))
    (x z : Word Letter) (hx : x∈LeastClosedLanguage positiveRules A)
    (hz : z∈V0) : x++z.reverse∈LeastClosedLanguage positiveRules A := by
  induction z with
  | nil => simpa using hx
  | cons s z ih =>
    have hs := hz s (by simp)
    have hz' : z∈V0 := fun t ht => hz t (List.mem_cons_of_mem _ ht)
    have hr : positiveRules A (wrapRhs A [] [s]) := by
      rcases hs with rfl | rfl
      · exact hra
      · exact hrb
    have h := derive_wrap positiveRules A A [] [s] _ hr (ih hz')
    simpa only [List.nil_append,List.reverse_cons,List.append_assoc] using h

theorem positive_append_V0 (A : PositiveNT)
    (hra : positiveRules A (wrapRhs A [] [a]))
    (hrb : positiveRules A (wrapRhs A [] [b]))
    (x z : Word Letter) (hx : x∈LeastClosedLanguage positiveRules A)
    (hz : z∈V0) : x++z∈LeastClosedLanguage positiveRules A := by
  have hz' : z.reverse∈V0 := fun t ht => hz t (List.mem_reverse.mp ht)
  simpa only [List.reverse_reverse] using positive_append_binary A hra hrb x z.reverse hx hz'

theorem positive_S2_complete : positiveYield S2 ⊆ LeastClosedLanguage positiveRules S2 := by
  rintro v ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩
  have hH : powWord c i++powWord d i∈LeastClosedLanguage positiveRules H := by
    rw [positive_H_yield]
    exact ⟨i,rfl⟩
  have hE : powWord e j∈LeastClosedLanguage positiveRules E := by
    rw [positive_E_yield]
    exact ⟨j,rfl⟩
  have hR : RhsRealizes (LeastClosedLanguage positiveRules)
      [Sum.inl H,Sum.inl E] ((powWord c i++powWord d i)++powWord e j) :=
    ⟨_,_,rfl,hH,⟨_,[],by simp,hE,rfl⟩⟩
  have hbase := leastClosed_closed positiveRules S2
    ⟨_,by simp [positiveRules,positiveRhs],hR⟩
  have ht := positive_append_V0 S2 (by simp [positiveRules,positiveRhs])
    (by simp [positiveRules,positiveRhs]) _ z hbase hz
  have hh := positive_hash_prefix S2 (by simp [positiveRules,positiveRhs]) y _ hy ht
  have h := positive_S2_prefix w _ hw hc hh
  simpa only [List.append_assoc] using h

theorem positive_S3_complete : positiveYield S3 ⊆ LeastClosedLanguage positiveRules S3 := by
  rintro v ⟨w,hw,y,hy,z,hz,i,j,hc,rfl⟩
  have hC : powWord c i∈LeastClosedLanguage positiveRules C := by
    rw [positive_C_yield]
    exact ⟨i,rfl⟩
  have hJ : powWord d j++powWord e j∈LeastClosedLanguage positiveRules J := by
    rw [positive_J_yield]
    exact ⟨j,rfl⟩
  have hR : RhsRealizes (LeastClosedLanguage positiveRules)
      [Sum.inl C,Sum.inl J] (powWord c i++(powWord d j++powWord e j)) :=
    ⟨_,_,rfl,hC,⟨_,[],by simp,hJ,rfl⟩⟩
  have hbase := leastClosed_closed positiveRules S3
    ⟨_,by simp [positiveRules,positiveRhs],hR⟩
  have ht := positive_append_V0 S3 (by simp [positiveRules,positiveRhs])
    (by simp [positiveRules,positiveRhs]) _ z hbase hz
  have hh := positive_hash_prefix S3 (by simp [positiveRules,positiveRhs]) y _ hy ht
  have h := positive_S3_prefix w _ hw hc hh
  simpa only [List.append_assoc] using h

end KuriyamaMathlib.WeakFCPWitness
