import P13.DiagnosticSupport.TransitionCountingKernel
import P13.DiagnosticSupport.TransitionReverseReach
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring

/-! Layer totals via inductive counting. Vertex sets appear only in
the invariants, whereas the computation recalculates membership flags
by rerunning a bounded survey, using counters and one flag. -/
namespace P11.FixedTyping.LabelledGraph.Stream

variable {Q A : Type*} [DecidableEq Q] [Fintype Q]

omit [Fintype Q] [DecidableEq Q] in
theorem walk_next (d : Q → A → Q) (s z : Q) (k : ℕ) :
    Walk d z (k+1) s ↔ s=z ∨ ∃ u, Walk d u k s ∧ HasArc d u z := by
  constructor
  · intro h
    obtain ⟨w,hw,hl⟩ := (walk_spec _ _ _ _).mp h
    cases w using List.reverseRecOn with
    | nil => exact Or.inl hw
    | append_singleton w a =>
      rw [read_append] at hw
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      exact Or.inr ⟨read d s w,(walk_spec _ _ _ _).mpr ⟨w,rfl,by omega⟩,a,hw⟩
  · rintro (rfl | ⟨u,hu,a,ha⟩)
    · exact .stop _
    · obtain ⟨w,hw,hl⟩ := (walk_spec _ _ _ _).mp hu
      refine (walk_spec _ _ _ _).mpr ⟨w++[a],?_,?_⟩
      · rw [read_append,hw]; exact ha
      · simpa only [List.length_append,List.length_cons,List.length_nil] using Nat.succ_le_succ hl

inductive NextCount (d : Q → A → Q) (s : Q) (edge : Q → Q → Bool)
    (depth old : ℕ) : List Q → List Q → ℕ → Prop
  | done (states) : NextCount d s edge depth old states [] 0
  | vertex {states todo z b k} :
      Survey d s depth (fun x => edge x z) states old b →
      NextCount d s edge depth old states todo k →
      NextCount d s edge depth old states (z::todo) (k+(if s=z ∨ b=true then 1 else 0))

omit [DecidableEq Q] in
noncomputable def reached (d : Q → A → Q) (s : Q) (depth : ℕ) (z : Q) : Bool := by
  classical
  exact decide (Walk d z depth s)

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem reached_true (d : Q → A → Q) (s : Q) (depth : ℕ) (z : Q) :
    reached d s depth z = true ↔ Walk d z depth s := by classical simp [reached]

private theorem flag_next (d : Q → A → Q) (s z : Q) (depth : ℕ)
    (edge : Q → Q → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    {states : List Q} (hn : states.Nodup) {b : Bool}
    (h : Survey d s depth (fun x => edge x z) states (layer d s depth).card b) :
    (s=z ∨ b=true) ↔ reached d s (depth+1) z = true := by
  rw [reached_true,walk_next,h.flag_exact hn]
  simp only [he,mem_layer]

theorem NextCount.exact (d : Q → A → Q) (s : Q) (edge : Q → Q → Bool)
    (he : ∀ x y, edge x y=true ↔ HasArc d x y) (depth : ℕ)
    {states todo : List Q} (hn : states.Nodup) {k : ℕ}
    (h : NextCount d s edge depth (layer d s depth).card states todo k) :
    k = (todo.filter (reached d s (depth+1))).length := by
  induction h with
  | done => rfl
  | @vertex todo z b k hv ht ih =>
    have heq := flag_next d s z depth edge he hn hv
    rw [ih,List.filter_cons]
    by_cases hb : reached d s (depth+1) z = true
    · simp only [hb,if_true,if_pos (heq.mpr hb),List.length_cons]
    · simp only [hb,if_false,Bool.false_eq_true,if_neg (fun h => hb (heq.mp h)),Nat.add_zero]

theorem NextCount.exists_exact (d : Q → A → Q) (s : Q) (edge : Q → Q → Bool)
    (he : ∀ x y, edge x y=true ↔ HasArc d x y) (depth : ℕ)
    (states : List Q) (hn : states.Nodup) (hS : ∀ x, x ∈ states) (todo : List Q) :
    NextCount d s edge depth (layer d s depth).card states todo
      (todo.filter (reached d s (depth+1))).length := by
  induction todo with
  | nil => exact .done _
  | cons z todo ih =>
    obtain ⟨b,hb⟩ := Survey.at_exact_count d s depth (fun x => edge x z) states hn hS
    have hf := flag_next d s z depth edge he hn hb
    have heq : (todo.filter (reached d s (depth+1))).length + (if s=z ∨ b=true then 1 else 0) =
        ((z::todo).filter (reached d s (depth+1))).length := by
      rw [List.filter_cons]
      by_cases h : reached d s (depth+1) z = true
      · simp only [h,if_true,if_pos (hf.mpr h),List.length_cons]
      · simp only [h,if_false,Bool.false_eq_true,if_neg (fun h' => h (hf.mp h')),Nat.add_zero]
    exact heq ▸ NextCount.vertex hb ih

private theorem filter_card (d : Q → A → Q) (s : Q) (depth : ℕ) (L : List Q)
    (hN : L.Nodup) (hL : ∀ q, q ∈ L) :
    (L.filter (reached d s depth)).length = (layer d s depth).card := by
  rw [← List.toFinset_card_of_nodup (hN.filter _)]
  congr 1
  ext q
  simp [hL,mem_layer]

omit [DecidableEq Q] in
private theorem layer_zero (d : Q → A → Q) (s : Q) : (layer d s 0).card = 1 := by
  have he : layer d s 0 = {s} := by
    ext q
    rw [mem_layer,Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨w,he,hl⟩ := (walk_spec _ _ _ _).mp h
      have hw : w=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      subst w
      exact he.symm
    · rintro rfl
      exact .stop _
  rw [he,Finset.card_singleton]

/-- Each round only carries the previous total. It restarts its inner
survey for each potential vertex of the next layer. -/
inductive Counts (d : Q → A → Q) (s : Q) (edge : Q → Q → Bool)
    (states : List Q) : ℕ → ℕ → Prop
  | start : Counts d s edge states 0 1
  | step {k c next} : Counts d s edge states k c →
      NextCount d s edge k c states states next → Counts d s edge states (k+1) next

theorem Counts.exact (d : Q → A → Q) (s : Q) (edge : Q → Q → Bool)
    (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    (states : List Q) (hn : states.Nodup) (hS : ∀ x, x ∈ states) {k c : ℕ}
    (h : Counts d s edge states k c) : c = (layer d s k).card := by
  induction h with
  | start => exact (layer_zero d s).symm
  | step _ h ih =>
    rw [ih] at h
    exact (NextCount.exact d s edge he _ hn h).trans (filter_card d s _ states hn hS)

theorem Counts.complete (d : Q → A → Q) (s : Q) (edge : Q → Q → Bool)
    (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    (states : List Q) (hn : states.Nodup) (hS : ∀ x, x ∈ states) (k : ℕ) :
    Counts d s edge states k (layer d s k).card := by
  induction k with
  | zero => rw [layer_zero]; exact .start
  | succ k ih =>
    have h := NextCount.exists_exact d s edge he k states hn hS states
    rw [filter_card d s _ states hn hS] at h
    exact .step ih h

/-- Semantic verification of nonreachability by inductive counting,
up to the ordinary bound on shortest paths. -/
theorem nonreach_iff_counting (d : Q → A → Q) (s z : Q) (edge : Q → Q → Bool)
    (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    (states : List Q) (hn : states.Nodup) (hS : ∀ x, x ∈ states) :
    (¬ Reach d s z) ↔
      ∃ c, Counts d s edge states (Fintype.card Q-1) c ∧
        Survey d s (Fintype.card Q-1) (fun w => decide (w=z)) states c false := by
  let k := Fintype.card Q-1
  have hw : Reach d s z ↔ Walk d z k s := by
    rw [reach_iff_short,walk_spec]
    constructor
    · rintro ⟨w,hw,hl⟩
      exact ⟨w,hw,Nat.le_sub_one_of_lt hl⟩
    · rintro ⟨w,hw,hl⟩
      have hp := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨s⟩)
      exact ⟨w,hw,by dsimp only [k] at hl; omega⟩
  rw [hw]
  constructor
  · intro h
    exact ⟨(layer d s k).card,Counts.complete d s edge he states hn hS k,
      (survey_nonmember_iff d s z k states hn hS).mpr h⟩
  · rintro ⟨c,hc,hs⟩
    rw [Counts.exact d s edge he states hn hS hc] at hs
    exact (survey_nonmember_iff d s z k states hn hS).mp hs

omit [Fintype Q] [DecidableEq Q] in
theorem Survey.counter_le {d : Q → A → Q} {s : Q} {depth : ℕ} {test : Q → Bool}
    {L : List Q} {c : ℕ} {b : Bool} (h : Survey d s depth test L c b) : c ≤ L.length := by
  induction h with
  | done => rfl
  | skip _ ih => exact ih.trans (Nat.le_succ _)
  | count _ _ ih => exact Nat.succ_le_succ ih

omit [Fintype Q] in
theorem NextCount.counter_le {d : Q → A → Q} {s : Q} {depth old : ℕ} {edge : Q → Q → Bool}
    {S L : List Q} {c : ℕ} (h : NextCount d s edge depth old S L c) : c ≤ L.length := by
  induction h with
  | done => rfl
  | vertex _ _ ih => split <;> simp only [List.length_cons] <;> omega

theorem Counts.counter_le (d : Q → A → Q) (s : Q) (edge : Q → Q → Bool)
    (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    (S : List Q) (hn : S.Nodup) (hS : ∀ x, x ∈ S) {k c : ℕ}
    (h : Counts d s edge S k c) : c ≤ Fintype.card Q :=
  (Counts.exact d s edge he S hn hS h).trans_le (Finset.card_le_univ _)

/-- Finite scratch layout for the local scans: one phase, a Boolean
flag, state/counter slots for the outer depth, census totals, two
scans and the bounded walk, plus one label slot. The read-only input
address can be handled by the bounded index calculation in the
streamed-witness checkpoint. -/
abbrev CountingRegisters (n a : ℕ) := Fin 8 × Bool × (Fin 8 → Fin (n+1)) × Fin (a+1)

theorem countingRegisters_card (n a : ℕ) :
    Fintype.card (CountingRegisters n a) = 16*(n+1)^8*(a+1) := by
  simp only [CountingRegisters,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool]
  ring

end P11.FixedTyping.LabelledGraph.Stream
