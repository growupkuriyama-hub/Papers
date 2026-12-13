import P11.SentinelGrid
import P11.SentinelGreedyFiller

/-! Use all good scales, in descending order, as denominations.
Runs of missing scales bound the top quotient, the ratio of
neighboring denominations and the last pure remainder. -/

namespace P11.FixedTyping.Grid

def goodIndices (B h : ℕ) (starts : Finset ℕ) (J : ℕ) : List ℕ :=
  ((Finset.range J).filter (Good B h starts)).sort (· ≥ ·)

theorem mem_goodIndices {B h : ℕ} {starts : Finset ℕ} {J i : ℕ} :
    i ∈ goodIndices B h starts J ↔ i<J ∧ Good B h starts i := by
  simp [goodIndices]

theorem goodIndices_desc (B h : ℕ) (starts : Finset ℕ) (J : ℕ) :
    (goodIndices B h starts J).Pairwise (· > ·) := Finset.sort_sorted_gt _

theorem goodIndices_length (B h : ℕ) (starts : Finset ℕ) (J : ℕ) :
    (goodIndices B h starts J).length ≤ J := by
  simpa only [goodIndices,Finset.length_sort,Finset.card_range] using
    Finset.card_filter_le (Finset.range J) (Good B h starts)

theorem bad_interval_le (B h : ℕ) (s : Finset ℕ) {l u J : ℕ} (hu : u≤J)
    (hbad : ∀ i, l ≤ i → i < u → ¬Good B h s i) :
    u-l≤badCount B h s J := by
  have ht : Finset.Ico l u ⊆ (Finset.range J).filter (fun i => ¬Good B h s i) := by
    intro i hi
    obtain ⟨hl,hl'⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hl'.trans_le hu),hbad i hl hl'⟩
  simpa only [Nat.card_Ico,badCount] using Finset.card_le_card ht

theorem top_gap {B h : ℕ} {s : Finset ℕ} {J i : ℕ} {tail : List ℕ}
    (hs : goodIndices B h s J = i::tail) :
    J ≤ i+badCount B h s J+1 := by
  have h := bad_interval_le B h s (le_refl J) (l:=i+1) (fun k hlo hhi hk => by
    have hm := (mem_goodIndices (B:=B) (h:=h) (starts:=s)).mpr ⟨hhi,hk⟩
    rw [hs] at hm
    have hd := goodIndices_desc B h s J
    rw [hs] at hd
    rcases List.mem_cons.mp hm with rfl | hx
    · omega
    · have hh := (List.pairwise_cons.mp hd).1 _ hx
      omega)
  omega

theorem consecutive_gap {B h : ℕ} {s : Finset ℕ} {J i j : ℕ} {pre tail : List ℕ}
    (hs : goodIndices B h s J = pre++i::j::tail) :
    i ≤ j+badCount B h s J+1 := by
  have hi : i<J := (mem_goodIndices.mp (by rw [hs]; simp)).1
  have hd := goodIndices_desc B h s J
  rw [hs] at hd
  obtain ⟨_,hrest,hcross⟩ := List.pairwise_append.mp hd
  have hl : i-(j+1)≤badCount B h s J := by
    apply bad_interval_le B h s hi.le
    intro k hk hki hgood
    have hm := (mem_goodIndices (B:=B) (h:=h) (starts:=s)).mpr ⟨hki.trans hi,hgood⟩
    rw [hs] at hm
    rcases List.mem_append.mp hm with hp | hp
    · have ht := hcross k hp i (by simp)
      omega
    · rcases List.mem_cons.mp hp with he | hp
      · omega
      · rcases List.mem_cons.mp hp with he | hp
        · omega
        · have ht := (List.pairwise_cons.mp (List.pairwise_cons.mp hrest).2).1 k hp
          omega
  omega

theorem bottom_gap {B h : ℕ} {s : Finset ℕ} {J j : ℕ} {pre : List ℕ}
    (hs : goodIndices B h s J = pre++[j]) :
    j ≤ badCount B h s J := by
  have hj : j<J := (mem_goodIndices.mp (by rw [hs]; simp)).1
  have hd := goodIndices_desc B h s J
  rw [hs] at hd
  have h := bad_interval_le B h s hj.le (l:=0) (fun k _ hkj hgood => by
    have hm := (mem_goodIndices (B:=B) (h:=h) (starts:=s)).mpr ⟨hkj.trans hj,hgood⟩
    rw [hs] at hm
    rcases List.mem_append.mp hm with hp | hp
    · have hu := (List.pairwise_append.mp hd).2.2 k hp j (by simp)
      omega
    · have he := List.mem_singleton.mp hp
      omega)
  simpa using h

private theorem top_value_bound {B δ b i J v : ℕ} (hB : 0<B) (h : J ≤ i+b+1)
    (hv : B^i≤v) : B^J≤(B^(b+2)+δ)*v := by
  have hpow := Nat.pow_le_pow_right hB h
  rw [show i+b+1=i+(b+1) by omega,pow_add B i (b+1)] at hpow
  have hbig : B^(b+1)≤B^(b+2)+δ :=
    (Nat.pow_le_pow_right hB (by omega)).trans (Nat.le_add_right ..)
  exact hpow.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul hbig hv)

private theorem next_value_bound {B δ b i j u v : ℕ} (hB : 0<B) (h : i ≤ j+b+1)
    (hu : u < B^(i+1)+δ) (hv : B^j≤v) :
    u≤(B^(b+2)+δ)*v := by
  have he : i+1≤j+(b+2) := by omega
  have hpow := Nat.pow_le_pow_right hB he
  rw [pow_add B j (b+2)] at hpow
  have hpos : 1≤v := (Nat.pow_pos hB).trans_le hv
  calc
    u ≤ B^(i+1)+δ := hu.le
    _ ≤ B^j*B^(b+2)+δ := Nat.add_le_add_right hpow _
    _ ≤ (B^(b+2)+δ)*v := by
      rw [Nat.add_mul,Nat.mul_comm (B^j)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hv)
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left δ hpos)

open FreeMonoid

/-- Supply the main manuscript's stated greedy filler length bound
from the finite grid schedule and a choice of code on every good
level. The final small pure block is counted with its literal length. -/
theorem exists_grid_filler {A : Type*} {L : Set (FreeMonoid A)} {a z : FreeMonoid A}
    {B h J R d d₀ L₀ : ℕ} (s : Finset ℕ) (hB : 0<B)
    (hgood : ∃ i, i<J ∧ Good B h s i) (hR : R≤B^J) (hd : d ∣ R)
    (hcodes : ∀ i, i<J → Good B h s i → ∃ v : CodePiece (FreeMonoid A),
        v.Valid L a z d d₀ ∧ B^i+d₀≤v.value ∧ v.value<B^(i+1)+d₀ ∧ v.word.length≤L₀) :
    let bad := badCount B h s J
    ∃ filler : List (CodePiece (FreeMonoid A)), CodePiece.total filler=R ∧
      (∀ p ∈ filler, p.Valid L a z d d₀) ∧
      (CodePiece.product filler).length≤
        J*(B^(bad+2)+d₀)*L₀+a.length*(B^(bad+1)+d₀) := by
  classical
  let bad := badCount B h s J
  let Q := B^(bad+2)+d₀
  let schedule := goodIndices B h s J
  have hne : schedule ≠ [] := by
    obtain ⟨i,hi,hg⟩ := hgood
    intro h
    have hm : i ∈ schedule := mem_goodIndices.mpr ⟨hi,hg⟩
    rw [h] at hm
    simp at hm
  let pick (i : ℕ) : CodePiece (FreeMonoid A) :=
    if hi : i ∈ schedule then Classical.choose (hcodes i (mem_goodIndices.mp hi).1 (mem_goodIndices.mp hi).2)
    else ⟨1,0,false⟩
  have cert (i : ℕ) (hi : i ∈ schedule) :
      (pick i).Valid L a z d d₀ ∧ B^i+d₀≤(pick i).value ∧
        (pick i).value<B^(i+1)+d₀ ∧ (pick i).word.length≤L₀ := by
    simpa only [pick,dif_pos hi] using
      Classical.choose_spec (hcodes i (mem_goodIndices.mp hi).1 (mem_goodIndices.mp hi).2)
  let coins := schedule.map pick
  have hrat' (ls pre : List ℕ) (he : goodIndices B h s J=pre++ls) :
      CodePiece.Ratios Q (ls.map pick) := by
    induction ls generalizing pre with
    | nil => trivial
    | cons i tail ih =>
      cases tail with
      | nil => trivial
      | cons j tail =>
        have hi : i ∈ schedule := by change i ∈ goodIndices B h s J; rw [he]; simp
        have hj : j ∈ schedule := by change j ∈ goodIndices B h s J; rw [he]; simp
        have hu := (cert i hi).2.2.1
        have hv : B^j≤(pick j).value := (Nat.le_add_right ..).trans (cert j hj).2.1
        have hg := consecutive_gap he
        refine ⟨next_value_bound (δ:=d₀) hB hg hu hv,?_⟩
        apply ih (pre++[i])
        simpa only [List.append_assoc,List.singleton_append] using he
  have htop : CodePiece.TopBound Q R coins := by
    cases hs : schedule with
    | nil => exact (hne hs).elim
    | cons i tail =>
      have hg := top_gap (B:=B) (h:=h) (s:=s) (show goodIndices B h s J=i::tail from hs)
      have hi : i ∈ schedule := by rw [hs]; simp
      change CodePiece.TopBound Q R (schedule.map pick)
      rw [hs]
      exact hR.trans (top_value_bound (δ:=d₀) hB hg ((Nat.le_add_right ..).trans (cert i hi).2.1))
  let j := schedule.getLast hne
  have hj : j ∈ schedule := List.getLast_mem hne
  have hend : goodIndices B h s J = schedule.dropLast++[j] :=
    (List.dropLast_concat_getLast hne).symm
  have hjb := bottom_gap hend
  have hsmall : (pick j).value≤B^(bad+1)+d₀ := by
    exact (cert j hj).2.2.1.le.trans (Nat.add_le_add_right (Nat.pow_le_pow_right hB (by omega)) _)
  have hl : coins.getLast?.map CodePiece.value=some (pick j).value := by
    change ((goodIndices B h s J).map pick).getLast?.map CodePiece.value = _
    simp only [hend,List.map_append,List.map_cons,List.map_nil,List.getLast?_append,
      List.getLast?_singleton,Option.some_or,Option.map_some]
    rfl
  have hmem {v : CodePiece (FreeMonoid A)} (hv : v ∈ coins) :
      ∃ i ∈ schedule, pick i=v := List.mem_map.mp hv
  have hlength : coins.length≤J := by simpa only [coins,List.length_map] using goodIndices_length B h s J
  obtain ⟨f,hf,hvalid,hlen⟩ := CodePiece.exists_greedy_filler coins
    (hrat' schedule [] (by simp [schedule])) htop hd
    (fun p hp => by
      obtain ⟨i,hi,rfl⟩ := hmem hp
      exact (Nat.pow_pos hB).trans_le ((Nat.le_add_right ..).trans (cert i hi).2.1))
    (fun p hp => by obtain ⟨i,hi,rfl⟩ := hmem hp; exact (cert i hi).1)
    (fun p hp => by obtain ⟨i,hi,rfl⟩ := hmem hp; exact (cert i hi).2.2.2) hl
  exact ⟨f,hf,hvalid,hlen.trans (Nat.add_le_add
    (Nat.mul_le_mul_right L₀ (Nat.mul_le_mul_right Q hlength))
    (Nat.mul_le_mul_left a.length hsmall))⟩

end P11.FixedTyping.Grid
