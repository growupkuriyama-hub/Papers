import KuriyamaMathlib.Paper09.DualityClasses
import KuriyamaMathlib.Distribution.Calculus

/-! The finite-frame obstruction used by KY2017 Lemma 13 and
Paper 09's weak-FCP counterexample. Individual contexts accept
the tail of a sequence, while its full closure excludes the tail.
This lemma is independent of the particular language and grammar. -/
namespace KuriyamaMathlib
universe u v
variable {α : Type u} {M : Type v}

theorem finite_frames_eventually (L K : Set (Word α)) (z : Nat → Word α)
    (h : ∀ c ∈ frames L K, ∃ b : Nat, ∀ n ≥ b,
      c.1++z n++c.2 ∈ L)
    (C : Finset (Context α)) (hC : (↑C : Set (Context α)) ⊆ frames L K) :
    ∃ b : Nat, ∀ n ≥ b, z n ∈ exemplars L (↑C : Set (Context α)) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    exact ⟨0,fun n hn c hc => by simp at hc⟩
  | @insert c C hc ih =>
    have hc' : c ∈ frames L K := hC (Finset.mem_insert_self c C)
    have hC' : (↑C : Set (Context α)) ⊆ frames L K := by
      intro f hf
      exact hC (Finset.mem_insert_of_mem hf)
    obtain ⟨a,ha⟩ := h c hc'
    obtain ⟨b,hb⟩ := ih hC'
    refine ⟨max a b,?_⟩
    intro n hn f hf
    rcases Finset.mem_insert.mp hf with he | he
    · subst f
      exact ha n ((Nat.le_max_left a b).trans hn)
    · exact hb n ((Nat.le_max_right a b).trans hn) f he

theorem typed_closure_no_finite_frames (L K : Set (Word α))
    (obs : Word α → M) (m : M) (hK : K ⊆ fiber obs m)
    (z : Nat → Word α)
    (haccept : ∀ c ∈ frames L K, ∃ b : Nat, ∀ n ≥ b,
      c.1++z n++c.2 ∈ L)
    (hreject : ∃ b : Nat, ∀ n ≥ b, z n ∉ closure L K)
    (htype : ∃ b : Nat, ∀ n ≥ b, z n ∈ fiber obs m) (k : Nat) :
    ¬ TypedFrameGenerated L (typedClosure L K obs m) obs m k := by
  rintro ⟨C,_,he⟩
  have hC : (↑C : Set (Context α)) ⊆ frames L K := by
    intro c hc w hw
    have hx := typedClosure_extensive L K obs m hK hw
    rw [he] at hx
    exact hx.1 c hc
  obtain ⟨a,ha⟩ := finite_frames_eventually L K z haccept C hC
  obtain ⟨b,hb⟩ := hreject
  obtain ⟨d,hd⟩ := htype
  let n := max a (max b d)
  have hna : a ≤ n := Nat.le_max_left _ _
  have hnb : b ≤ n := (Nat.le_max_left b d).trans (Nat.le_max_right _ _)
  have hnd : d ≤ n := (Nat.le_max_right b d).trans (Nat.le_max_right _ _)
  have hz : z n ∈ typedClosure L K obs m := by
    rw [he]
    exact ⟨ha n hna,hd n hnd⟩
  exact hb n hnb hz.1

/-- Transfer a finite-frame obstruction to an extension of the
target language. The hypotheses separate the agreement on the
old words from the fact that contexts of K cannot use new letters. -/
theorem closure_extension_agreement (L L' K : Set (Word α))
    (plain : Word α → Prop) (plainC : Context α → Prop)
    (hK : ∀ w ∈ K, plain w)
    (hL : ∀ w, plain w → (w ∈ L ↔ w ∈ L'))
    (hcat : ∀ c, plainC c → ∀ w, plain w → plain (c.1++w++c.2))
    (hframes : ∀ c ∈ frames L K, plainC c)
    (hframes' : ∀ c ∈ frames L' K, plainC c) :
    frames L K = frames L' K ∧
      ∀ w, plain w → (w ∈ closure L K ↔ w ∈ closure L' K) := by
  have he : frames L K = frames L' K := by
    ext c
    constructor
    · intro hc w hw
      exact (hL _ (hcat c (hframes c hc) w (hK w hw))).mp (hc w hw)
    · intro hc w hw
      exact (hL _ (hcat c (hframes' c hc) w (hK w hw))).mpr (hc w hw)
  refine ⟨he,?_⟩
  intro w hw
  constructor
  · intro hx c hc
    have hc' : c ∈ frames L K := he.symm ▸ hc
    exact (hL _ (hcat c (hframes c hc') w hw)).mp (hx c hc')
  · intro hx c hc
    have hc' : c ∈ frames L' K := he ▸ hc
    exact (hL _ (hcat c (hframes' c hc') w hw)).mpr (hx c hc')

end KuriyamaMathlib
