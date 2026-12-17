import P11.SentinelCodeWeights
import P11.SentinelSpacing
import Mathlib.Data.Finset.Card

/-! The signed-sum exclusion and greedy selection used in the
3t-distance proof. Unlike superincreasing weights, it does not
constrain the order or the size ratio of successive codes. -/

namespace P11.FixedTyping.LocalPeriod

open CodeWeights

def signedSums : List ℕ → Finset ℤ
  | [] => {0}
  | x::xs =>
    let z := signedSums xs
    z ∪ z.image (fun v => v+(x : ℤ)) ∪ z.image (fun v => v-(x : ℤ))

theorem signedSums_card (xs : List ℕ) : (signedSums xs).card≤3^xs.length := by
  induction xs with
  | nil => simp [signedSums]
  | cons x xs ih =>
    let z := signedSums xs
    change (_ : Finset ℤ).card≤3^(xs.length+1)
    change (z ∪ z.image (fun v => v+(x : ℤ)) ∪ z.image (fun v => v-(x : ℤ))).card ≤ _
    have h₁ := Finset.card_union_le z (z.image (fun v => v+(x : ℤ)))
    have h₂ := Finset.card_union_le (z ∪ z.image (fun v => v+(x : ℤ))) (z.image (fun v => v-(x : ℤ)))
    have h₃ := Finset.card_image_le (s:=z) (f:=fun v => v+(x : ℤ))
    have h₄ := Finset.card_image_le (s:=z) (f:=fun v => v-(x : ℤ))
    rw [pow_succ]
    change z.card≤3^xs.length at ih
    omega

theorem selected_difference_mem (xs : List ℕ) {bs cs : List Bool}
    (hb : bs.length=xs.length) (hc : cs.length=xs.length) :
    ((selectedSum xs bs : ℕ) : ℤ)-(selectedSum xs cs : ℕ) ∈ signedSums xs := by
  induction xs generalizing bs cs with
  | nil => simp [selectedSum,signedSums]
  | cons x xs ih =>
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        have hd := ih (by simpa using hb) (by simpa using hc)
        let d : ℤ := (selectedSum xs bs : ℤ)-(selectedSum xs cs : ℤ)
        change d∈signedSums xs at hd
        simp only [signedSums,Finset.mem_union,selectedSum]
        cases b <;> cases c
        · apply Or.inl ∘ Or.inl
          simpa using hd
        · apply Or.inr
          refine Finset.mem_image.mpr ⟨d,hd,?_⟩
          simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_add,Int.natCast_add,d]
          omega
        · apply Or.inl ∘ Or.inr
          refine Finset.mem_image.mpr ⟨d,hd,?_⟩
          simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_add,Int.natCast_add,d]
          omega
        · apply Or.inl ∘ Or.inl
          convert hd using 1
          simp only [if_true,Int.natCast_add,d]
          omega

def DistinctSums (xs : List ℕ) : Prop :=
  ∀ (bs cs : List Bool), bs.length=xs.length → cs.length=xs.length →
    selectedSum xs bs=selectedSum xs cs → bs=cs

theorem distinct_empty : DistinctSums [] := by
  intro bs cs hb hc _
  simp_all

theorem distinct_cons {xs : List ℕ} (h : DistinctSums xs) {w : ℕ}
    (hw : (w : ℤ) ∉ signedSums xs) : DistinctSums (w::xs) := by
  intro bs cs hb hc he
  cases bs with
  | nil => simp at hb
  | cons b bs =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      have hb' : bs.length=xs.length := by simpa using hb
      have hc' : cs.length=xs.length := by simpa using hc
      cases b <;> cases c
      · simp only [selectedSum,Bool.false_eq_true,if_false,Nat.zero_add] at he
        rw [h bs cs hb' hc' he]
      · exfalso
        have hh := selected_difference_mem xs hb' hc'
        apply hw
        convert hh using 1
        simp only [selectedSum,Bool.false_eq_true,if_false,if_true,Nat.zero_add] at he
        omega
      · exfalso
        have hh := selected_difference_mem xs hc' hb'
        apply hw
        convert hh using 1
        simp only [selectedSum,Bool.false_eq_true,if_false,if_true,Nat.zero_add] at he
        omega
      · simp only [selectedSum,if_true,Nat.add_left_cancel_iff] at he
        rw [h bs cs hb' hc' he]

def conflicts (f : Finset ℤ) (D x : ℤ) : Finset ℤ :=
  insert x (f.image (fun v => x+(v-D)) ∪ f.image (fun v => x-(v-D)))

theorem conflicts_card (f : Finset ℤ) (D x : ℤ) :
    (conflicts f D x).card≤1+2*f.card := by
  have h₁ := Finset.card_insert_le x (f.image (fun v => x+(v-D)) ∪ f.image (fun v => x-(v-D)))
  have h₂ := Finset.card_union_le (f.image (fun v => x+(v-D))) (f.image (fun v => x-(v-D)))
  have h₃ := Finset.card_image_le (s:=f) (f:=fun v => x+(v-D))
  have h₄ := Finset.card_image_le (s:=f) (f:=fun v => x-(v-D))
  change (conflicts f D x).card ≤ _ at h₁
  omega

theorem forbidden_distance {f : Finset ℤ} {D x y : ℤ}
    (h : (max x y - min x y)+D ∈ f) : y∈conflicts f D x := by
  have ht : y∈f.image (fun v => x+(v-D)) ∨ y∈f.image (fun v => x-(v-D)) := by
    rcases le_total x y with hxy | hyx
    · refine Or.inl (Finset.mem_image.mpr ⟨(max x y - min x y)+D,h,?_⟩)
      rw [max_eq_right hxy,min_eq_left hxy]
      omega
    · refine Or.inr (Finset.mem_image.mpr ⟨(max x y - min x y)+D,h,?_⟩)
      rw [max_eq_left hyx,min_eq_right hyx]
      omega
  exact Finset.mem_insert_of_mem (Finset.mem_union.mpr ht)

/-- Pick M+1 distinct sites while avoiding all forbidden pair
values. Each previously chosen point removes at most 1+2|f| sites,
counting itself, irrespective of where the sites are placed. -/
theorem greedy_sites (f : Finset ℤ) (D : ℤ) (m : ℕ) (sites : Finset ℤ)
    (h : m*(1+2*f.card)<sites.card) :
    ∃ chosen : List ℤ, chosen.length=m+1 ∧
      (∀ x ∈ chosen, x∈sites) ∧
      chosen.Pairwise (fun x y => x≠y ∧ (max x y-min x y)+D∉f) := by
  induction m generalizing sites with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<sites.card)
    exact ⟨[x],rfl,by simp [hx],by simp⟩
  | succ m ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<sites.card)
    let left := SDiff.sdiff sites (conflicts f D x)
    have hc := conflicts_card f D x
    have hrem := Finset.card_sdiff_add_card sites (conflicts f D x)
    have h₁ : sites.card≤(sites ∪ conflicts f D x).card := Finset.card_le_card Finset.subset_union_left
    have hl : m*(1+2*f.card)<left.card := by
      rw [Nat.succ_mul] at h
      change left.card+(conflicts f D x).card=(sites ∪ conflicts f D x).card at hrem
      omega
    obtain ⟨ys,hy,hys,hyPair⟩ := ih left hl
    refine ⟨x::ys,by simp [hy,Nat.succ_eq_add_one],?_,?_⟩
    · intro y hy'
      rcases List.mem_cons.mp hy' with rfl | hmem
      · exact hx
      · exact (Finset.mem_sdiff.mp (hys y hmem)).1
    · refine List.pairwise_cons.mpr ⟨?_,hyPair⟩
      intro y hm
      have hf := (Finset.mem_sdiff.mp (hys y hm)).2
      exact ⟨fun hxy => hf (hxy ▸ Finset.mem_insert_self _ _),
        fun hbad => hf (forbidden_distance hbad)⟩


/-- Iterated signed-sum avoidance. The only grammar-specific premise
is the distance-code oracle on each fresh M+1-set of starts. The
selected codes need not be simultaneously realized in one parse. -/
theorem choose_distance_codes {Z : Type*} (valid : Z → Prop) (value : Z → ℕ)
    (sites : Finset ℤ) (D : ℤ) (M m : ℕ)
    (mass : ∀ j<m, M*(1+2*3^j)<sites.card)
    (oracle : ∀ chosen : List ℤ, chosen.length=M+1 →
      (∀ x∈chosen, x∈sites) → chosen.Nodup →
      ∃ code : Z, valid code ∧ ∃ x y, (x,y)∈BinaryCFG.orderedPairs chosen ∧
        (value code : ℤ)=(max x y-min x y)+D) :
    ∃ codes : List Z, codes.length=m ∧ (∀ z∈codes, valid z) ∧
      DistinctSums (codes.map value) := by
  induction m with
  | zero => exact ⟨[],rfl,by simp,distinct_empty⟩
  | succ m ih =>
    obtain ⟨old,hOld,hValid,hDistinct⟩ := ih (fun j hj => mass j (by omega))
    let F := signedSums (old.map value)
    have hF : F.card≤3^m := by
      have he := signedSums_card (old.map value)
      rwa [List.length_map,hOld] at he
    have hSmall := Nat.mul_le_mul_left M (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hF) 1)
    have hMass : M*(1+2*F.card)<sites.card := hSmall.trans_lt (mass m (by omega))
    obtain ⟨chosen,hChosen,hIn,hPair⟩ := greedy_sites F D M sites hMass
    have hN : chosen.Nodup := hPair.imp (fun h => h.1)
    obtain ⟨z,hz,x,y,hxy,he⟩ := oracle _ hChosen hIn hN
    have hSkip := (BinaryCFG.orderedPairs_rel hPair hxy).2
    rw [← he] at hSkip
    refine ⟨z::old,by simp [hOld],?_,distinct_cons hDistinct hSkip⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hz
    · exact hValid w hw

end P11.FixedTyping.LocalPeriod
