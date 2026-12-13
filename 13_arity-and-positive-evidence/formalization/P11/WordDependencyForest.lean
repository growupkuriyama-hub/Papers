import P11.TypedNullableCFG
import P11.SentinelCodeProduct

/-! Shortest paths from the whole initial set give a dependency
forest. The chosen incoming rule and child slot are kept, so the
reference observation of a child is literally a parent-rule datum. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid

variable {N A : Type*} {G : NullableBinaryCFG N A}

namespace Trail

def length : {X : N} → G.Trail X → ℕ
  | _, .root _ => 0
  | _, .snoc p _ => p.length + 1

def labels : {X : N} → G.Trail X → List N
  | X, .root _ => [X]
  | X, .snoc p _ => X :: p.labels

theorem labels_length {X : N} (p : G.Trail X) : p.labels.length = p.length + 1 := by
  induction p <;> simp [labels, length, *]

theorem initialSegment {X Y : N} (p : G.Trail X) (hy : Y ∈ p.labels) :
    ∃ q : G.Trail Y, q.length ≤ p.length := by
  induction p with
  | @root Z h =>
    have he : Y = Z := by simpa [labels] using hy
    subst Y
    exact ⟨.root h, le_rfl⟩
  | snoc p e ih =>
    rcases List.mem_cons.mp hy with he | hm
    · subst Y
      exact ⟨.snoc p e, le_rfl⟩
    · obtain ⟨q, hq⟩ := ih hm
      exact ⟨q, hq.trans (Nat.le_succ _)⟩

theorem nodup_of_minimal {X : N} (p : G.Trail X)
    (hm : ∀ q : G.Trail X, p.length ≤ q.length) : p.labels.Nodup := by
  induction p with
  | root => simp [labels]
  | snoc p e ih =>
    rw [labels, List.nodup_cons]
    refine ⟨?_, ih (fun q => Nat.le_of_succ_le_succ (hm (.snoc q e)))⟩
    intro h
    obtain ⟨q, hq⟩ := p.initialSegment h
    exact (Nat.not_succ_le_self _) ((hm q).trans hq)

end Trail

structure Forest (G : NullableBinaryCFG N A) where
  dist : N → ℕ
  path : ∀ X, G.Trail X
  path_len : ∀ X, (path X).length = dist X
  min : ∀ X (p : G.Trail X), dist X ≤ p.length

noncomputable def shortestForest (h : ∀ X, Nonempty (G.Trail X)) : Forest G := by
  classical
  have H (X : N) : ∃ n, ∃ p : G.Trail X, p.length = n := by
    obtain ⟨p⟩ := h X
    exact ⟨_, p, rfl⟩
  exact ⟨fun X => Nat.find (H X),
    fun X => (Nat.find_spec (H X)).choose,
    fun X => (Nat.find_spec (H X)).choose_spec,
    fun X p => Nat.find_min' (H X) ⟨p, rfl⟩⟩

namespace Forest

variable (F : Forest G)

theorem depth_bound [Fintype N] (X : N) : F.dist X + 1 ≤ Fintype.card N := by
  classical
  let p := F.path X
  have hnd := p.nodup_of_minimal (fun q => (F.path_len X).trans_le (F.min X q))
  have hcard := Finset.card_le_univ p.labels.toFinset
  rwa [List.toFinset_card_of_nodup hnd, p.labels_length, F.path_len X] at hcard

inductive Entry (F : Forest G) (X : N) : Type _ where
  | root : X ∈ G.initial → Entry F X
  | child (Y : N) : G.Child Y X → F.dist X = F.dist Y + 1 → Entry F X

noncomputable def entry (X : N) : Entry F X := by
  classical
  by_cases hX : X ∈ G.initial
  · exact .root hX
  · have hp := F.path_len X
    cases he : F.path X with
    | root h => exact (hX h).elim
    | @snoc Y _ t e =>
      refine .child Y e ?_
      have hlo := F.min Y t
      have hhi := F.min X (.snoc (F.path Y) e)
      rw [Trail.length, F.path_len Y] at hhi
      rw [he] at hp
      simp only [Trail.length] at hp
      omega

end Forest

abbrev Exteriors (A : Type*) := FreeMonoid A × FreeMonoid A

def plugWord (c : Exteriors A) (w : FreeMonoid A) : FreeMonoid A := c.1*w*c.2

def exteriorSize (c : Exteriors A) : ℕ := c.1.length + c.2.length

/-- Four disjoint finite rule shapes; there is no choice of a parse
inside a rule identifier. With finite labels and letters the
subtype therefore counts each retained rule once. -/
abbrev RuleIndex (N A : Type*) := N ⊕ ((N × A) ⊕ ((N × N) ⊕ (N × N × N)))

def RuleIndex.valid (G : NullableBinaryCFG N A) : RuleIndex N A → Prop
  | .inl X => G.empty X
  | .inr (.inl (X, a)) => G.terminal X a
  | .inr (.inr (.inl (X, Y))) => G.single X Y
  | .inr (.inr (.inr (X, Y, Z))) => G.pair X Y Z

abbrev Production (G : NullableBinaryCFG N A) := {r : RuleIndex N A // r.valid G}

namespace Production

def head (r : G.Production) : N :=
  match r.val with
  | .inl X => X
  | .inr (.inl (X, _)) | .inr (.inr (.inl (X, _))) |
    .inr (.inr (.inr (X, _, _))) => X

def fill (ρ : N → FreeMonoid A) (r : G.Production) : FreeMonoid A :=
  match r.val with
  | .inl _ => 1
  | .inr (.inl (_, a)) => of a
  | .inr (.inr (.inl (_, Y))) => ρ Y
  | .inr (.inr (.inr (_, Y, Z))) => ρ Y * ρ Z

theorem fill_length (ρ : N → FreeMonoid A) {T : ℕ} (hT : 1 ≤ T)
    (hρ : ∀ X, (ρ X).length ≤ T) (r : G.Production) :
    (r.fill ρ).length ≤ 2*T := by
  obtain ⟨r, _⟩ := r
  rcases r with X | ⟨X,a⟩ | ⟨X,Y⟩ | ⟨X,Y,Z⟩
  · simp [fill]
  · simp [fill, FreeMonoid.length]; omega
  · have := hρ Y
    simp only [fill]; omega
  · have := hρ Y
    have := hρ Z
    simp only [fill, length_mul]; omega

end Production

namespace Child

def production {X Y : N} (e : G.Child X Y) : G.Production :=
  match e with
  | .unit h => ⟨.inr (.inr (.inl (X, Y))), h⟩
  | .left (Z := Z) h => ⟨.inr (.inr (.inr (X, Y, Z))), h⟩
  | .right (Y := Z) h => ⟨.inr (.inr (.inr (X, Z, Y))), h⟩

@[simp] theorem production_head {X Y : N} (e : G.Child X Y) :
    e.production.head = X := by cases e <;> rfl

def extend (ρ : N → FreeMonoid A) {X Y : N} (e : G.Child X Y)
    (c : Exteriors A) : Exteriors A :=
  match e with
  | .unit _ => c
  | .left (Z := Z) _ => (c.1, ρ Z*c.2)
  | .right (Y := Z) _ => (c.1*ρ Z, c.2)

theorem plug_extend {X Y : N} (e : G.Child X Y)
    (ρ : N → FreeMonoid A) (c : Exteriors A) :
    plugWord (e.extend ρ c) (ρ Y) = plugWord c (e.production.fill ρ) := by
  cases e <;> simp [extend, plugWord, production, Production.fill, mul_assoc]

theorem extend_size {X Y : N} (e : G.Child X Y)
    (ρ : N → FreeMonoid A) (c : Exteriors A) {T : ℕ} (hρ : ∀ Z, (ρ Z).length ≤ T) :
    exteriorSize (e.extend ρ c) ≤ exteriorSize c + T := by
  cases e with
  | unit _ => exact Nat.le_add_right _ _
  | left h =>
    rename_i Z
    have := hρ Z
    simp only [extend, exteriorSize, length_mul]; omega
  | right h =>
    rename_i Z
    have := hρ Z
    simp only [extend, exteriorSize, length_mul]; omega

end Child

namespace Forest

noncomputable def exterior (F : Forest G) (ρ : N → FreeMonoid A) (X : N) : Exteriors A :=
  match F.entry X with
  | .root _ => (1, 1)
  | .child Y e _hd => e.extend ρ (exterior F ρ Y)
termination_by F.dist X
decreasing_by omega

variable (F : Forest G) (ρ : N → FreeMonoid A)

theorem exterior_size {T : ℕ} (hρ : ∀ X, (ρ X).length ≤ T) (X : N) :
    exteriorSize (F.exterior ρ X) ≤ F.dist X * T := by
  rw [exterior]
  split
  · simp [exteriorSize]
  · rename_i Y e hd he
    have h := exterior_size hρ Y
    have hb := e.extend_size ρ (F.exterior ρ Y) hρ
    rw [hd, Nat.add_mul, Nat.one_mul]
    omega
termination_by F.dist X
decreasing_by omega

theorem exterior_initial {X : N} (hi : X ∈ G.initial) :
    F.exterior ρ X = (1, 1) := by
  rw [exterior]
  split
  · rfl
  · rename_i Y _ hd he
    have hl := F.min X (.root hi)
    simp only [Trail.length] at hl
    omega

/-- Even when the sibling representative has no derivation, its
full distribution makes insertion into a reaching context sound. -/
theorem exterior_accepts (hP : ∀ X, Nonempty (G.Parse X))
    (hρ : ∀ {X} (p : G.Parse X), WordDist G.lang (ofList p.yield) (ρ X))
    {X : N} (p : G.Parse X) : plugWord (F.exterior ρ X) (ofList p.yield) ∈ G.lang := by
  rw [exterior]
  split
  · rename_i hx he
    simpa [plugWord] using (show ofList p.yield ∈ G.lang from ⟨X, hx, p, rfl⟩)
  · rename_i Y e hd he
    cases e with
    | unit h =>
      exact exterior_accepts hP hρ (.unit h p)
    | left h =>
      rename_i Z
      obtain ⟨q⟩ := hP Z
      have hq := exterior_accepts hP hρ (.fork h p q)
      have hq' := (hρ q).append_left (ofList p.yield)
      exact (by
        simpa [Child.extend, plugWord, mul_assoc, ← ofList_append] using
          (hq' (F.exterior ρ Y).1 (F.exterior ρ Y).2).mp hq)
    | right h =>
      rename_i Z
      obtain ⟨q⟩ := hP Z
      have hq := exterior_accepts hP hρ (.fork h q p)
      have hq' := (hρ q).append_right (ofList p.yield)
      exact (by
        simpa [Child.extend, plugWord, mul_assoc, ← ofList_append] using
          (hq' (F.exterior ρ Y).1 (F.exterior ρ Y).2).mp hq)
termination_by F.dist X
decreasing_by all_goals omega

end Forest
end P11.FixedTyping.NullableBinaryCFG
