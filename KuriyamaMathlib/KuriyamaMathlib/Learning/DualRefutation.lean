import KuriyamaMathlib.Families.TreeSlots
import KuriyamaMathlib.Learning.StableSoundness
import KuriyamaMathlib.Families.MarkObservation
import KuriyamaMathlib.Learning.SampleFactors

/-! Local refutation argument of prop:dual-refutation. The precise
candidate availability at the last reset is a separate obligation.
These lemmas identify the necessary observed word from a rejected test. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def binaryWord (x y : Word Letter) : Word Letter :=
  [binaryOpen]++x++y++[binaryClose]

theorem binaryWord_full {n : Nat} {x y : Word Letter}
    (hx : x ∈ fullLanguage n) (hy : y ∈ fullLanguage n) :
    binaryWord x y ∈ fullLanguage (n+1) := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨s,hs⟩ := hy
  exact ⟨Tree.binary t s,by simp only [Tree.serialize,binaryWord,ht,hs]⟩

theorem binaryWord_deleted_iff {n : Nat} {x y : Word Letter}
    (hx : x ∈ fullLanguage n) (hy : y ∈ fullLanguage n) :
    binaryWord x y ∈ deletedLanguage (n+1) ↔
      x ≠ cleanWord n ∨ y ≠ cleanWord n := by
  have hfull := binaryWord_full hx hy
  rw [deleted_iff_marked hfull]
  have h1 := deleted_iff_marked hx
  have h2 := deleted_iff_marked hy
  have hx' : unaryOpen ∈ x ↔ x ≠ cleanWord n :=
    h1.symm.trans ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
  have hy' : unaryOpen ∈ y ↔ y ≠ cleanWord n :=
    h2.symm.trans ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩
  simp [binaryWord,List.mem_append,hx',hy']

theorem untyped_dual_rejection (E : Set (Word Letter)) (n : Nat)
    (h : ∃ x ∈ E ∩ fullLanguage n, ∃ y ∈ E ∩ fullLanguage n,
      binaryWord x y ∉ deletedLanguage (n+1)) :
    cleanWord n ∈ E := by
  obtain ⟨x,hx,y,hy,hbad⟩ := h
  have hh := (binaryWord_deleted_iff hx.2 hy.2).not.mp hbad
  have he : x=cleanWord n := by
    by_contra hn
    exact hh (Or.inl hn)
  rw [← he]
  exact hx.1

theorem untyped_dual_candidate_invalid (n : Nat) :
    ∃ x ∈ fullLanguage n, ∃ y ∈ fullLanguage n,
      binaryWord x y ∉ deletedLanguage (n+1) := by
  refine ⟨cleanWord n,cleanWord_mem n,cleanWord n,cleanWord_mem n,?_⟩
  rw [binaryWord_deleted_iff (cleanWord_mem n) (cleanWord_mem n)]
  simp

theorem typed_dual_rejection (E : Set (Word Letter)) (n : Nat)
    (h : ∃ x ∈ E ∩ (fullLanguage n ∩ fiber markObs (some false)),
      ∃ y ∈ E ∩ (fullLanguage n ∩ fiber markObs (some true)),
        binaryWord x y ∉ fullLanguage n ∩ fiber markObs (some true)) :
    cleanWord n ∈ E := by
  obtain ⟨x,hx,y,hy,hbad⟩ := h
  have hh := hx.2
  rw [unmarked_fiber] at hh
  have he : x=cleanWord n := hh
  rw [← he]
  exact hx.1

theorem fullLanguage_height_unique {m n : Nat} {w : Word Letter}
    (hm : w ∈ fullLanguage m) (hn : w ∈ fullLanguage n) : m=n := by
  obtain ⟨t,ht⟩ := hm
  obtain ⟨s,hs⟩ := hn
  exact (t.prefix_rigid s [] [] (by simpa using ht.trans hs.symm)).1

theorem typed_dual_candidate_invalid (n : Nat) (hn : 0 < n) :
    ∃ x ∈ fullLanguage n ∩ fiber markObs (some false),
      ∃ y ∈ fullLanguage n ∩ fiber markObs (some true),
        binaryWord x y ∉ fullLanguage n ∩ fiber markObs (some true) := by
  have hu : unaryWord n ∈ fullLanguage n ∩ fiber markObs (some true) := by
    rw [marked_fiber]
    apply (deleted_iff_marked (unaryWord_mem n)).mpr
    cases n with
    | zero => omega
    | succ n => simp [unaryWord_succ]
  have hc : cleanWord n ∈ fullLanguage n ∩ fiber markObs (some false) := by
    rw [unmarked_fiber]
    rfl
  refine ⟨cleanWord n,hc,unaryWord n,hu,?_⟩
  intro h
  have he := fullLanguage_height_unique (binaryWord_full hc.1 hu.1) h.1
  omega

theorem dual_refutation_sample_length (D : Finset (Word Letter)) (n : Nat)
    (h : cleanWord n ∈ allSampleFactors D) :
    ∃ w ∈ D, (cleanWord n).length ≤ w.length ∧
      ∃ p q, w=p++cleanWord n++q := by
  rcases Finset.mem_insert.mp h with hnil | hf
  · have h := cleanWord_length_add_two n
    rw [hnil] at h
    simp at h
    have hp : 0 < (2:Nat)^n := pow_pos (by decide) _
    omega
  · obtain ⟨_,w,hw,p,q,he⟩ := (sampleFactors_spec D (cleanWord n)).mp hf
    refine ⟨w,hw,?_,p,q,he⟩
    rw [he]
    simp only [List.length_append]
    omega

theorem dual_untyped_data_of_rejection (D : Finset (Word Letter)) (n : Nat)
    (h : ∃ x ∈ (↑(allSampleFactors D) : Set (Word Letter)) ∩ fullLanguage n,
      ∃ y ∈ (↑(allSampleFactors D) : Set (Word Letter)) ∩ fullLanguage n,
        binaryWord x y ∉ deletedLanguage (n+1)) :
    ∃ w ∈ D, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  obtain ⟨w,hw,hl,he⟩ := dual_refutation_sample_length D n (untyped_dual_rejection _ n h)
  rw [cleanWord_length] at hl
  exact ⟨w,hw,hl,he⟩

theorem dual_typed_data_of_rejection (D : Finset (Word Letter)) (n : Nat)
    (h : ∃ x ∈ (↑(allSampleFactors D) : Set (Word Letter)) ∩
        (fullLanguage n ∩ fiber markObs (some false)),
      ∃ y ∈ (↑(allSampleFactors D) : Set (Word Letter)) ∩
        (fullLanguage n ∩ fiber markObs (some true)),
        binaryWord x y ∉ fullLanguage n ∩ fiber markObs (some true)) :
    ∃ w ∈ D, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  obtain ⟨w,hw,hl,he⟩ := dual_refutation_sample_length D n (typed_dual_rejection _ n h)
  rw [cleanWord_length] at hl
  exact ⟨w,hw,hl,he⟩

end KuriyamaMathlib.BracketedDoubling
