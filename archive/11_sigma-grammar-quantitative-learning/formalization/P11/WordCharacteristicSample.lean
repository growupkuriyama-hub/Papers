import P11.WordDependencyForest
import P11.DirectWordReconstruction

/-! Theorem 3.3 for the current direct word operator. The sample counts
initial representatives and filled productions, not a separate
reference sentence for every nonterminal. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid DirectWordRec

variable {N A M : Type*} [Monoid M] {G : NullableBinaryCFG N A}
  {s : FreeMonoid A →* M}

def Characteristic (s : FreeMonoid A →* M) (L : Set (FreeMonoid A))
    (sample : Finset (FreeMonoid A)) : Prop :=
  (sample : Set (FreeMonoid A)) ⊆ L ∧
  ∀ D : Finset (FreeMonoid A), sample ⊆ D → (D : Set (FreeMonoid A)) ⊆ L →
    (grammar s (D : Set (FreeMonoid A))).lang = L

def datumCost (w : FreeMonoid A) : ℕ := max 1 w.length

structure Representatives (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M)
    (T : ℕ) where
  word : N → FreeMonoid A
  bounded : ∀ X, (word X).length ≤ T
  type : ∀ {X} (p : G.Parse X), s (ofList p.yield) = s (word X)
  dist : ∀ {X} (p : G.Parse X), WordDist G.lang (ofList p.yield) (word X)

namespace Production

theorem fill_agrees {T : ℕ} (ρ : Representatives G s T)
    (hP : ∀ X, Nonempty (G.Parse X)) (r : G.Production) :
    ∃ p : G.Parse r.head, s (ofList p.yield) = s (r.fill ρ.word) ∧
      WordDist G.lang (ofList p.yield) (r.fill ρ.word) := by
  obtain ⟨r, hr⟩ := r
  rcases r with X | ⟨X,a⟩ | ⟨X,Y⟩ | ⟨X,Y,Z⟩
  · exact ⟨.empty hr, rfl, WordDist.refl _⟩
  · exact ⟨.leaf hr, rfl, WordDist.refl _⟩
  · obtain ⟨p⟩ := hP Y
    exact ⟨.unit hr p, ρ.type p, ρ.dist p⟩
  · obtain ⟨p⟩ := hP Y
    obtain ⟨q⟩ := hP Z
    refine ⟨.fork hr p q, ?_, ?_⟩
    · simp [Parse.yield, fill, ρ.type p, ρ.type q]
    · simpa [Parse.yield, fill] using wordDist_mul (ρ.dist p) (ρ.dist q)

end Production

namespace Forest

variable (F : Forest G) (ρ : N → FreeMonoid A)

noncomputable def ruleDatum (r : G.Production) : FreeMonoid A :=
  plugWord (F.exterior ρ r.head) (r.fill ρ)

noncomputable def reference (X : N) : FreeMonoid A := plugWord (F.exterior ρ X) (ρ X)

theorem reference_reuses (X : N) :
    (X ∈ G.initial ∧ F.reference ρ X = ρ X) ∨
      ∃ r, F.reference ρ X = F.ruleDatum ρ r := by
  unfold reference
  rw [exterior]
  split
  · exact .inl ⟨by assumption, by simp [plugWord]⟩
  · rename_i Y e _ _
    exact .inr ⟨e.production, by
      simpa [ruleDatum] using (e.plug_extend ρ (F.exterior ρ Y))⟩

end Forest

section Sample

variable [Fintype N] [Fintype A]
variable (F : Forest G) (ρ : N → FreeMonoid A)

noncomputable def initialSet (G : NullableBinaryCFG N A) : Finset N := by
  classical
  exact Finset.univ.filter (· ∈ G.initial)

omit [Fintype A] in
@[simp] theorem mem_initialSet (X : N) : X ∈ initialSet G ↔ X ∈ G.initial := by
  classical
  simp [initialSet]

noncomputable instance productionFintype : Fintype G.Production := Fintype.ofFinite _

noncomputable def evidence : Finset (FreeMonoid A) := by
  classical
  exact ((initialSet G).image ρ) ∪ Finset.univ.image (F.ruleDatum ρ)

theorem initial_mem {X : N} (hx : X ∈ G.initial) : ρ X ∈ evidence F ρ := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨X, (mem_initialSet X).mpr hx, rfl⟩)

theorem rule_mem (r : G.Production) : F.ruleDatum ρ r ∈ evidence F ρ := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)

theorem reference_mem (X : N) : F.reference ρ X ∈ evidence F ρ := by
  rcases F.reference_reuses ρ X with ⟨hx, he⟩ | ⟨r, he⟩
  · rw [he]
    exact initial_mem F ρ hx
  · rw [he]
    exact rule_mem F ρ r

theorem evidence_card :
    (evidence F ρ).card ≤ (initialSet G).card + Fintype.card G.Production := by
  classical
  unfold evidence
  exact Finset.card_union_le .. |>.trans <|
    Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans_eq Finset.card_univ)

omit [Fintype A] in
theorem rule_cost {T : ℕ} (hT : 1 ≤ T) (hρ : ∀ X, (ρ X).length ≤ T)
    (r : G.Production) :
    datumCost (F.ruleDatum ρ r) ≤ (Fintype.card N + 1)*T := by
  have hctx := F.exterior_size ρ hρ r.head
  have hsize := r.fill_length ρ hT hρ
  have hd := Nat.mul_le_mul_right T (Nat.add_le_add_right (F.depth_bound r.head) 1)
  unfold datumCost
  apply max_le
  · exact hT.trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_left _ _)
  · simp only [Forest.ruleDatum, plugWord, length_mul, exteriorSize] at *
    simp only [Nat.add_mul, Nat.one_mul, Nat.reduceAdd] at hd
    rw [Nat.succ_mul 1, Nat.one_mul] at hsize
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem evidence_cost {T : ℕ} (hT : 1 ≤ T) (hρ : ∀ X, (ρ X).length ≤ T)
    {w : FreeMonoid A} (hw : w ∈ evidence F ρ) :
    datumCost w ≤ (Fintype.card N + 1)*T := by
  classical
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hw
    apply max_le (hT.trans _) ((hρ X).trans _)
    all_goals rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left _ _
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
    exact rule_cost F ρ hT hρ r

variable {F ρ}

theorem evidence_subset {T : ℕ} (R : Representatives G s T)
    (hP : ∀ X, Nonempty (G.Parse X)) :
    (evidence F R.word : Set (FreeMonoid A)) ⊆ G.lang := by
  classical
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨X, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p⟩ := hP X
    have hp : ofList p.yield ∈ G.lang := ⟨X, (mem_initialSet X).mp hx, p, rfl⟩
    simpa using (R.dist p 1 1).mp (by simpa using hp)
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p, _, hd⟩ := r.fill_agrees R hP
    exact (hd (F.exterior R.word r.head).1 (F.exterior R.word r.head).2).mp
      (F.exterior_accepts R.word hP R.dist p)

variable (F ρ) {D : Set (FreeMonoid A)}
variable (hD : (evidence F ρ : Set (FreeMonoid A)) ⊆ D)

def repFactor (X : N) : Observed D :=
  ⟨ρ X, ⟨(F.exterior ρ X).1, (F.exterior ρ X).2, hD (reference_mem F ρ X)⟩⟩

def ruleFactor (r : G.Production) : Observed D :=
  ⟨r.fill ρ, ⟨(F.exterior ρ r.head).1, (F.exterior ρ r.head).2, hD (rule_mem F ρ r)⟩⟩

theorem merge_of_rule (r : G.Production) (ht : s (r.fill ρ) = s (ρ r.head)) :
    classOf s (ruleFactor F ρ hD r) = classOf s (repFactor F ρ hD r.head) := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _
    ⟨ht, (F.exterior ρ r.head).1, (F.exterior ρ r.head).2,
      hD (rule_mem F ρ r), hD (reference_mem F ρ r.head)⟩

variable {F ρ}

omit [Fintype A] in
private theorem cast_yield {Q : Type*} {H : NullableBinaryCFG Q A}
    {x y : Q} (h : x = y) (p : H.Parse x) : (h ▸ p : H.Parse y).yield = p.yield := by
  subst y
  rfl

theorem simulate (hMatch : ∀ r : G.Production, s (r.fill ρ) = s (ρ r.head))
    {X : N} (p : G.Parse X) :
    ∃ q : (grammar s D).Parse (classOf s (repFactor F ρ hD X)), q.yield = p.yield := by
  induction p with
  | @empty X h =>
    let r : G.Production := ⟨.inl X, h⟩
    exact ⟨.empty ⟨ruleFactor F ρ hD r, rfl, merge_of_rule F ρ hD r (hMatch r)⟩, rfl⟩
  | @leaf X a h =>
    let r : G.Production := ⟨.inr (.inl (X,a)), h⟩
    exact ⟨.leaf ⟨ruleFactor F ρ hD r, rfl, merge_of_rule F ρ hD r (hMatch r)⟩, rfl⟩
  | @unit X Y h p ih =>
    let r : G.Production := ⟨.inr (.inr (.inl (X,Y))), h⟩
    have he : ruleFactor F ρ hD r = repFactor F ρ hD Y := Subtype.ext rfl
    obtain ⟨q, hq⟩ := ih
    have hm := merge_of_rule (s := s) F ρ hD r (hMatch r)
    rw [he] at hm
    change classOf s (repFactor F ρ hD Y) = classOf s (repFactor F ρ hD X) at hm
    exact ⟨hm ▸ q, (cast_yield hm q).trans hq⟩
  | @fork X Y Z h p q ihp ihq =>
    let r : G.Production := ⟨.inr (.inr (.inr (X,Y,Z))), h⟩
    obtain ⟨p', hp⟩ := ihp
    obtain ⟨q', hq⟩ := ihq
    have hr : (grammar s D).pair (classOf s (repFactor F ρ hD X))
        (classOf s (repFactor F ρ hD Y)) (classOf s (repFactor F ρ hD Z)) :=
      ⟨ruleFactor F ρ hD r, repFactor F ρ hD Y, repFactor F ρ hD Z, rfl,
        merge_of_rule F ρ hD r (hMatch r), rfl, rfl⟩
    exact ⟨.fork hr p' q', by simp [Parse.yield, hp, hq]⟩

end Sample

/-- Exact per-datum and cardinality bounds, on a retained grammar.
The type-specific representative length is the only length input. -/
theorem characteristic_of_representatives [Fintype N] [Fintype A] {T : ℕ}
    (hP : ∀ X, Nonempty (G.Parse X)) (hR : ∀ X, Nonempty (G.Trail X))
    (hs : WordSubst G.lang s) (R : Representatives G s T) :
    ∃ sample, Characteristic s G.lang sample ∧
      sample.card ≤ (initialSet G).card + Fintype.card G.Production ∧
      ∀ w ∈ sample, datumCost w ≤ (Fintype.card N + 1)*max 1 T := by
  classical
  let F := shortestForest hR
  let C := evidence F R.word
  refine ⟨C, ⟨evidence_subset R hP, ?_⟩, evidence_card F R.word, ?_⟩
  · intro D hc hd
    have hD : (evidence F R.word : Set (FreeMonoid A)) ⊆ (D : Set (FreeMonoid A)) := hc
    apply Set.Subset.antisymm (soundness hd hs)
    rintro _ ⟨X, hX, p, rfl⟩
    obtain ⟨q, hq⟩ := simulate (s := s) hD (fun r => by
      obtain ⟨p, ht, _⟩ := r.fill_agrees R hP
      exact ht.symm.trans (R.type p)) p
    exact ⟨classOf s (repFactor F R.word hD X),
      ⟨repFactor F R.word hD X, hc (initial_mem F R.word hX), rfl⟩, q, by rw [hq]⟩
  · intro w hw
    exact evidence_cost F R.word (le_max_left _ _)
      (fun X => (R.bounded X).trans (le_max_right _ _)) hw

end P11.FixedTyping.NullableBinaryCFG
