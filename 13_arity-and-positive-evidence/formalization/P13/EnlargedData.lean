import Lean

/-! The executable finite-set semantics of Stage 9's Enlarged data lemma.
No normal-form algebra laws are required. -/
namespace P13.EnlargedData

variable {A : Type}

def wordsAt (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (wordsAt alphabet n).map (a :: ·)

theorem mem_wordsAt (alphabet : List A) (complete : ∀ a, a ∈ alphabet) (w : List A) :
    w ∈ wordsAt alphabet w.length := by
  induction w with
  | nil => simp [wordsAt]
  | cons a w ih =>
    simp only [List.length_cons, wordsAt, List.mem_flatMap, List.mem_map]
    exact ⟨a, complete a, w, ih, rfl⟩

variable [DecidableEq A]

def image (psi : List A → List A) : List (List A) → List (List A)
  | [] => []
  | w :: ws =>
    let tail := image psi ws
    if psi w ∈ tail then tail else psi w :: tail

theorem mem_image (psi : List A → List A) (K : List (List A)) (w : List A) :
    w ∈ image psi K ↔ ∃ v, v ∈ K ∧ psi v = w := by
  induction K with
  | nil => simp [image]
  | cons v K ih =>
    by_cases h : psi v ∈ image psi K
    · rw [image, if_pos h]
      constructor
      · intro hw
        obtain ⟨u, hu, rfl⟩ := ih.mp hw
        exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h
        · exact ih.mpr ⟨u, hu, rfl⟩
    · rw [image, if_neg h]
      constructor
      · intro hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨v, List.mem_cons_self, rfl⟩
        · obtain ⟨u, hu, rfl⟩ := ih.mp hw
          exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.mpr ⟨u, hu, rfl⟩)

theorem nodup_image (psi : List A → List A) (K : List (List A)) : (image psi K).Nodup := by
  induction K with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
      by_cases h : psi w ∈ image psi ws
      · rwa [image, if_pos h]
      · rw [image, if_neg h]
        exact List.nodup_cons.mpr ⟨h, ih⟩

def cost : List (List A) → Nat
  | [] => 0
  | w :: ws => w.length + 1 + cost ws

theorem image_cost_le (psi : List A → List A) (hpsi : ∀ w, (psi w).length = w.length)
    (K : List (List A)) : cost (image psi K) ≤ cost K := by
  induction K with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    by_cases h : psi w ∈ image psi ws
    · rw [image, if_pos h, cost]
      omega
    · rw [image, if_neg h, cost, cost, hpsi]
      omega

def enlarge (alphabet : List A) (psi : List A → List A) (domain : List A → Bool)
    (K : List (List A)) : List (List A) :=
  image id (K ++ (K.flatMap fun w => wordsAt alphabet w.length).filter
    (fun v => domain v && decide (psi v ∈ K)))

theorem mem_enlarge (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (psi : List A → List A) (hpsi : ∀ w, (psi w).length = w.length)
    (domain : List A → Bool) (K : List (List A)) (w : List A) :
    w ∈ enlarge alphabet psi domain K ↔ w ∈ K ∨ (domain w = true ∧ psi w ∈ K) := by
  rw [enlarge, mem_image]
  simp only [id_eq, exists_eq_right, List.mem_append, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨_, hD, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hD, hm⟩
  · rintro (h | ⟨hD, hm⟩)
    · exact Or.inl h
    · refine Or.inr ⟨List.mem_flatMap.mpr ⟨psi w, hm, ?_⟩, hD, hm⟩
      rw [hpsi]
      exact mem_wordsAt alphabet complete w

theorem enlarge_nodup (alphabet : List A) (psi : List A → List A)
    (domain : List A → Bool) (K : List (List A)) :
    (enlarge alphabet psi domain K).Nodup := nodup_image _ _

/-- The list order is immaterial to the finite set represented by enlargement. -/
theorem enlarge_ext (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (psi : List A → List A) (hpsi : ∀ w, (psi w).length = w.length)
    (domain : List A → Bool) {K K' : List (List A)}
    (h : ∀ w, w ∈ K ↔ w ∈ K') (w : List A) :
    w ∈ enlarge alphabet psi domain K ↔ w ∈ enlarge alphabet psi domain K' := by
  rw [mem_enlarge alphabet complete psi hpsi, mem_enlarge alphabet complete psi hpsi,
    h w, h (psi w)]


def Included (K : List (List A)) (L : List A → Prop) : Prop :=
  ∀ w, w ∈ K → L w

def Contained (F K : List (List A)) : Prop :=
  ∀ w, w ∈ F → w ∈ K

def Sound {H : Type} (cls : (List A → Prop) → Prop) (lang : H → List A → Prop)
    (op : List (List A) → H) : Prop :=
  ∀ K L, cls L → Included K L → Included K (lang (op K)) ∧
    ∀ w, lang (op K) w → L w

def Characteristic {H : Type} (lang : H → List A → Prop) (op : List (List A) → H)
    (F : List (List A)) (L : List A → Prop) : Prop :=
  Included F L ∧ ∀ K, Contained F K → Included K L → ∀ w, lang (op K) w ↔ L w

theorem enlarged_data {H : Type} (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (psi : List A → List A) (hpsi : ∀ w, (psi w).length = w.length)
    (domain : List A → Bool) (cls : (List A → Prop) → Prop)
    (invariant : ∀ L, cls L → ∀ w, L w ↔ L (psi w))
    (lang : H → List A → Prop) (op : List (List A) → H) (hs : Sound cls lang op) :
    Sound cls lang (fun K => op (enlarge alphabet psi domain K)) ∧
      ∀ F L, cls L → (∀ w, w ∈ F → domain w = true) → Characteristic lang op F L →
        Characteristic lang (fun K => op (enlarge alphabet psi domain K)) (image psi F) L ∧
          cost (image psi F) ≤ cost F := by
  have included (K : List (List A)) (L : List A → Prop) (hL : cls L)
      (hk : Included K L) : Included (enlarge alphabet psi domain K) L := by
    intro w hw
    rcases (mem_enlarge alphabet complete psi hpsi domain K w).mp hw with h | ⟨_, h⟩
    · exact hk w h
    · exact (invariant L hL w).mpr (hk _ h)
  constructor
  · intro K L hL hk
    obtain ⟨a, b⟩ := hs _ _ hL (included K L hL hk)
    exact ⟨fun w hw => a w ((mem_enlarge alphabet complete psi hpsi domain K w).mpr
      (Or.inl hw)), b⟩
  · intro F L hL hD hc
    refine ⟨⟨?_, ?_⟩, image_cost_le psi hpsi F⟩
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := (mem_image psi F w).mp hw
      exact (invariant L hL v).mp (hc.1 v hv)
    · intro K hFK hKL
      apply hc.2 _ _ (included K L hL hKL)
      intro w hw
      exact (mem_enlarge alphabet complete psi hpsi domain K w).mpr (Or.inr
        ⟨hD w hw, hFK _ ((mem_image psi F _).mpr ⟨w, hw, rfl⟩)⟩)

end P13.EnlargedData
