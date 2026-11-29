import KuriyamaMathlib.Families.WeakFCPDiagonal
import KuriyamaMathlib.CFG.WeightedOgden

/-! Bounded diagonal index for a context-free category satisfying
the shape from KY2017 Lemma 13. We use a letter-weighted pump, so
the proof does not depend on the stronger position-marking API. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

def middleRank : Letter → Nat
  | c => 1
  | d => 2
  | e => 3
  | _ => 0

def middleProjection (w : Word Letter) : List Nat :=
  (w.map middleRank).filter (· != 0)

theorem middleProjection_append (x y : Word Letter) :
    middleProjection (x++y)=middleProjection x++middleProjection y := by
  simp [middleProjection,List.map_append,List.filter_append]

theorem middleProjection_V (w : Word Letter) (hw : w∈V) :
    middleProjection w=[] := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    have ht := hw t (by simp)
    have hs := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    rcases ht with rfl | rfl | rfl <;> simpa [middleProjection,middleRank] using hs

theorem middleProjection_pow_c (n : Nat) :
    middleProjection (powWord c n)=List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change middleProjection (List.replicate (n+1) c)=List.replicate (n+1) 1
    rw [List.replicate_succ,List.replicate_succ]
    change 1 :: middleProjection (powWord c n) = 1 :: List.replicate n 1
    rw [ih]

theorem middleProjection_pow_d (n : Nat) :
    middleProjection (powWord d n)=List.replicate n 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change middleProjection (List.replicate (n+1) d)=List.replicate (n+1) 2
    rw [List.replicate_succ,List.replicate_succ]
    change 2 :: middleProjection (powWord d n) = 2 :: List.replicate n 2
    rw [ih]

theorem middleProjection_pow_e (n : Nat) :
    middleProjection (powWord e n)=List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change middleProjection (List.replicate (n+1) e)=List.replicate (n+1) 3
    rw [List.replicate_succ,List.replicate_succ]
    change 3 :: middleProjection (powWord e n) = 3 :: List.replicate n 3
    rw [ih]

theorem middleProjection_diag (u z : Word Letter) (hu : u∈V) (hz : z∈V0) (n : Nat) :
    middleProjection (u++diagWord n++z)=
      List.replicate n 1++List.replicate n 2++List.replicate n 3 := by
  simp [diagWord,middleProjection_append,middleProjection_V u hu,
    middleProjection_V z (V0_subset_V hz),middleProjection_pow_c,
    middleProjection_pow_d,middleProjection_pow_e]

theorem ordered_replicate (i n : Nat) :
    (List.replicate n i).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.pairwise_cons]
    exact ⟨fun j hj => by rw [List.eq_of_mem_replicate hj],ih⟩

theorem ordered_diagonal (n : Nat) :
    (List.replicate n 1++List.replicate n 2++List.replicate n 3).Pairwise (· ≤ ·) := by
  simp only [List.pairwise_append]
  refine ⟨⟨ordered_replicate 1 n,ordered_replicate 2 n,?_⟩,ordered_replicate 3 n,?_⟩
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hx,List.eq_of_mem_replicate hy]
    decide
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hy]
    rcases List.mem_append.mp hx with hx | hx <;>
      rw [List.eq_of_mem_replicate hx] <;> decide

theorem category_middle_ordered (K : Set (Word Letter)) (hK : CategoryShape K)
    (w : Word Letter) (hw : w∈K) :
    (middleProjection w).Pairwise (· ≤ ·) := by
  rcases hK w hw with ⟨u,hu,z,hz,rfl⟩ | ⟨u,hu,z,hz,n,rfl⟩
  · have hd : middleProjection [dollar]=[] := rfl
    rw [middleProjection_append,middleProjection_append,middleProjection_V u hu,
      middleProjection_V z (V0_subset_V hz),hd]
    simp
  · rw [middleProjection_diag u z hu hz n]
    exact ordered_diagonal n

theorem doubled_ordered_constant (s : List Nat)
    (h : (s++s).Pairwise (· ≤ ·)) :
    ∀ i∈s, ∀ j∈s, i=j := by
  intro i hi j hj
  have hcross := (List.pairwise_append.mp h).2.2
  exact Nat.le_antisymm (hcross i hi j hj) (hcross j hj i hi)

theorem middle_mem_of_letter (w : Word Letter) (x : Letter) (hx : x∈w)
    (h : middleRank x≠0) : middleRank x∈middleProjection w := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,by simpa using h⟩

theorem pump_piece_single_middle (p s t : Word Letter)
    (h : (middleProjection (p++s++s++t)).Pairwise (· ≤ ·)) :
    ∀ x∈s, ∀ y∈s, middleRank x≠0 → middleRank y≠0 → middleRank x=middleRank y := by
  simp only [middleProjection_append] at h
  have h' : (middleProjection s++middleProjection s).Pairwise (· ≤ ·) := by
    have h'' : (middleProjection p++(middleProjection s++middleProjection s)++
        middleProjection t).Pairwise (· ≤ ·) := by
      simpa only [List.append_assoc] using h
    exact (List.pairwise_append.mp (List.pairwise_append.mp h'').1).2.1
  intro x hx y hy hx' hy'
  exact doubled_ordered_constant _ h' _ (middle_mem_of_letter s x hx hx')
    _ (middle_mem_of_letter s y hy hy')

theorem category_counts (K : Set (Word Letter)) (hK : CategoryShape K)
    (w : Word Letter) (hw : w∈K) :
    w.count c=w.count d ∧ w.count d=w.count e := by
  rcases hK w hw with ⟨u,hu,z,hz,rfl⟩ | ⟨u,hu,z,hz,n,rfl⟩
  · simp [List.count_append,
      V_count_zero hu c (by decide) (by decide) (by decide),
      V_count_zero hu d (by decide) (by decide) (by decide),
      V_count_zero hu e (by decide) (by decide) (by decide),
      V0_count_zero hz c (by decide) (by decide),
      V0_count_zero hz d (by decide) (by decide),
      V0_count_zero hz e (by decide) (by decide)]
  · simp [diagWord,powWord,List.count_append,List.count_replicate,
      V_count_zero hu c (by decide) (by decide) (by decide),
      V_count_zero hu d (by decide) (by decide) (by decide),
      V_count_zero hu e (by decide) (by decide) (by decide),
      V0_count_zero hz c (by decide) (by decide),
      V0_count_zero hz d (by decide) (by decide),
      V0_count_zero hz e (by decide) (by decide)]

/-- Two repeated pieces cannot jointly add positive equal counts of
three ordered letters. The word order constraint is taken from the
pumped word itself, not assumed for its derivation tree. -/
theorem no_middle_pump (K : Set (Word Letter)) (hK : CategoryShape K)
    (p q l r y : Word Letter)
    (h1 : p++(l++y++r)++q∈K)
    (h2 : p++(l++(l++y++r)++r)++q∈K) :
    l.count d+r.count d=0 := by
  have hc1 := category_counts K hK _ h1
  have hc2 := category_counts K hK _ h2
  simp only [List.count_append] at hc1 hc2
  have he1 : l.count c+r.count c=l.count d+r.count d := by omega
  have he2 : l.count e+r.count e=l.count d+r.count d := by omega
  by_contra hn
  have horder := category_middle_ordered K hK _ h2
  have hl := pump_piece_single_middle p l (y++r++r++q)
    (by simpa only [List.append_assoc] using horder)
  have hr := pump_piece_single_middle (p++l++l++y) r q
    (by simpa only [List.append_assoc] using horder)
  have hc : c∈l ∨ c∈r := by
    by_contra hh
    push_neg at hh
    have hcl := List.count_eq_zero.mpr hh.1
    have hcr := List.count_eq_zero.mpr hh.2
    omega
  have hd : d∈l ∨ d∈r := by
    by_contra hh
    push_neg at hh
    have hdl := List.count_eq_zero.mpr hh.1
    have hdr := List.count_eq_zero.mpr hh.2
    omega
  have he : e∈l ∨ e∈r := by
    by_contra hh
    push_neg at hh
    have hel := List.count_eq_zero.mpr hh.1
    have her := List.count_eq_zero.mpr hh.2
    omega
  rcases hc with hc | hc <;> rcases hd with hd | hd <;> rcases he with he | he
  all_goals first
    | have h := hl c hc d hd (by decide) (by decide); contradiction
    | have h := hl c hc e he (by decide) (by decide); contradiction
    | have h := hl d hd e he (by decide) (by decide); contradiction
    | have h := hr c hc d hd (by decide) (by decide); contradiction
    | have h := hr c hc e he (by decide) (by decide); contradiction
    | have h := hr d hd e he (by decide) (by decide); contradiction

def dWeight (x : Letter) : Nat := if x=d then 1 else 0

theorem dWeight_count (w : Word Letter) : wordWeight dWeight w=w.count d := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x=d
    · subst x
      simp [dWeight,ih,Nat.add_comm]
    · simp [dWeight,ih,h]

theorem category_diagonal_bound {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (A : N) (ρ : Nat)
    (hρ : ∀ B rhs, R B rhs → rhs.length≤ρ)
    (hshape : CategoryShape (LeastClosedLanguage R A)) :
    ∀ u∈V, ∀ z∈V0, ∀ n,
      u++diagWord n++z∈LeastClosedLanguage R A →
      n≤(max ρ 1)^(Fintype.card N) := by
  intro u hu z hz n hw
  by_contra hn
  have hcount : (u++diagWord n++z).count d=n := by
    simp [diagWord,powWord,List.count_append,List.count_replicate,
      V_count_zero hu d (by decide) (by decide) (by decide),
      V0_count_zero hz d (by decide) (by decide)]
  have hmem : u++diagWord n++z∈grammarLanguage R {A} := ⟨A,by simp,hw⟩
  have hweight : (max ρ 1)^(Fintype.card N)<wordWeight dWeight (u++diagWord n++z) := by
    rw [dWeight_count,hcount]
    omega
  obtain ⟨B,p,q,l,r,y,he,hpos,_,_,_,_,hp⟩ :=
    (weighted_ogden R {A} dWeight (fun x => by by_cases h : x=d <;> simp [dWeight,h])
      ρ hρ _ hmem hweight).pumped
  have hp1 := hp 1
  have hp2 := hp 2
  have hlang : grammarLanguage R {A}=LeastClosedLanguage R A := by
    ext w
    constructor
    · rintro ⟨B,hB,hw⟩
      have he : B=A := Set.mem_singleton_iff.mp hB
      subst B
      exact hw
    · exact fun hw => ⟨A,by simp,hw⟩
  rw [hlang] at hp1 hp2
  have hzero := no_middle_pump (LeastClosedLanguage R A) hshape p q l r y
    (by simpa [pumpWord] using hp1) (by simpa [pumpWord] using hp2)
  rw [dWeight_count,dWeight_count] at hpos
  omega

end KuriyamaMathlib.WeakFCPWitness
