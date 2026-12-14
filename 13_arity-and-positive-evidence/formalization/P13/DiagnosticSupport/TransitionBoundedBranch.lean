import P13.DiagnosticSupport.CayleyShortPaths
import P13.DiagnosticSupport.PairReturnCollision

/-! State-list input has a canonical generated semigroup. The graph
certificates used by the space argument have bounded paths, without
ever constructing that semigroup at runtime. -/
namespace P11.FixedTyping.LabelledGraph

variable {Q A : Type*}

theorem run_eq_read (d : Q → A → Q) (p : Q) (w : List A) :
    Cayley.run d p w = read d p w := by
  induction w generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- A reachability witness needs at most the number of states minus one
edges, including for reflexive paths of length zero. -/
theorem reach_iff_short [Fintype Q] (d : Q → A → Q) (p q : Q) :
    Reach d p q ↔ ∃ w, read d p w = q ∧ w.length + 1 ≤ Fintype.card Q := by
  constructor
  · intro h
    have h' : ∃ w, Cayley.run d p w = q := by simpa only [run_eq_read] using h
    obtain ⟨w,hw,hn⟩ := Cayley.exists_simple d h'
    exact ⟨w,(run_eq_read d p w).symm.trans hw,Cayley.simple_length_le d p w hn⟩
  · rintro ⟨w,hw,_⟩
    exact ⟨w,hw⟩

def ShortBranch (d : Q → A → Q) (B : ℕ) : Prop :=
  ∃ p : Q × Q, p.1 ≠ p.2 ∧ ∃ z : Q, ∃ a b : A, a ≠ b ∧
    ∃ u v w : List A,
      read (pairStep d) (pairStep d p a) u = p ∧
      read (pairStep d) (pairStep d p b) v = p ∧
      read (pairStep d) p w = (z,z) ∧
      u.length+1 ≤ B ∧ v.length+1 ≤ B ∧ w.length+1 ≤ B

theorem branch_iff_short [Fintype Q] (d : Q → A → Q) :
    (∃ p, Mergeable d p ∧ InternalBranch (pairStep d) p) ↔
      ShortBranch d (Fintype.card Q ^ 2) := by
  simp only [pow_two, ← Fintype.card_prod Q Q]
  constructor
  · rintro ⟨p,⟨hp,z,hz⟩,⟨a,b,hab,ha,hb⟩⟩
    obtain ⟨u,hu,huL⟩ := (reach_iff_short _ _ _).mp ha
    obtain ⟨v,hv,hvL⟩ := (reach_iff_short _ _ _).mp hb
    obtain ⟨w,hw,hwL⟩ := (reach_iff_short _ _ _).mp hz
    exact ⟨p,hp,z,a,b,hab,u,v,w,hu,hv,hw,huL,hvL,hwL⟩
  · rintro ⟨p,hp,z,a,b,hab,u,v,w,hu,hv,hw,_,_,_⟩
    exact ⟨p,⟨hp,z,w,hw⟩,⟨a,b,hab,⟨u,hu⟩,⟨v,hv⟩⟩⟩

/-- Full actions of positive words, as opposed to equivalence only
at an initial state or up to accepting states. -/
def Generated (d : Q → A → Q) :=
    {f : Q → Q // ∃ w : PosWord A, f = fun p => read d p w.val.toList}

namespace Generated

variable (d : Q → A → Q)

instance : Semigroup (Generated d) where
  mul f g := ⟨fun q => g.val (f.val q), by
    obtain ⟨x,hx⟩ := f.property
    obtain ⟨y,hy⟩ := g.property
    exact ⟨x*y,by simp only [hx,hy,PosWord.val_mul,FreeMonoid.toList_mul,read_append]⟩⟩
  mul_assoc _ _ _ := Subtype.ext rfl

instance [Finite Q] : Finite (Generated d) :=
  Finite.of_injective (fun f : Generated d => f.val) Subtype.val_injective

def typing : PosWord A →ₙ* Generated d where
  toFun w := ⟨fun p => read d p w.val.toList,⟨w,rfl⟩⟩
  map_mul' _ _ := Subtype.ext (funext (fun _ => read_append _ _ _ _))

theorem onto : Function.Surjective (typing d) := by
  intro f
  obtain ⟨w,hw⟩ := f.property
  exact ⟨w,Subtype.ext hw.symm⟩

def faithfulAction : ReadingAction (Generated d) Q where
  act f := f.val
  act_mul _ _ _ := rfl
  faithful := Subtype.val_injective

@[simp] theorem canonical_step : (faithfulAction d).step (typing d) = d := rfl

/-- The bounded triple of paths for failure of the condition, expressed
directly for a table of letter transitions. -/
theorem failure_iff_short [Fintype Q] (K : MinimalIdeal (Generated d)) :
    (¬ FibreCondition K (typing d)) ↔ ShortBranch d (Fintype.card Q ^ 2) := by
  classical
  letI : Fintype (Generated d) := Fintype.ofFinite _
  rw [← branch_iff_short]
  simpa only [canonical_step] using
    (faithfulAction d).fibreCondition_failure_iff_pair_branch K (typing d) (onto d)

theorem failure_iff_branch [Finite Q] (K : MinimalIdeal (Generated d)) :
    (¬ FibreCondition K (typing d)) ↔
      (∃ p, Mergeable d p ∧ InternalBranch (pairStep d) p) := by
  classical
  letI : Fintype (Generated d) := Fintype.ofFinite _
  simpa only [canonical_step] using
    (faithfulAction d).fibreCondition_failure_iff_pair_branch K (typing d) (onto d)

end Generated
end P11.FixedTyping.LabelledGraph
