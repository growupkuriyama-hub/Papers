import P11.WordOutputFibre
import P13.Arity
import Mathlib.Computability.DFA

/-! Paper 13, Lemma 6.4. The characteristic-sample claim does not
require the remaining language to be nonempty. For semantic locking,
a text of the remaining language is needed; the paper's text model
only has texts for nonempty targets. -/
namespace P13.DeleteOutputType
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

variable {A M H S : Type*} [Monoid M]

def deleted (s : Word A →* M) (L : Set (Word A)) (m : M) : Set (Word A) :=
  L ∩ s ⁻¹' ({m} : Set M)ᶜ

theorem wordSubst (s : Word A →* M) (L : Set (Word A)) (m : M)
    (hS : WordSubst L s) : WordSubst (deleted s L m) s :=
  filter_wordSubst hS _

theorem positiveSubst [Semigroup S] (s : PosWord A →ₙ* S) (L : Set (Word A)) (m : S)
    (hS : SubOne L s) : SubOne (deleted (extendTyping s) L (m : WithOne S)) s := by
  intro x y h
  apply wordSubst _ _ _ (wordSubst_extendTyping hS)
  rw [extendTyping_pos,extendTyping_pos,h]

def rejectingDFA (s : Word A →* M) (m : M) : DFA A M where
  step p a := p*s (FreeMonoid.of a)
  start := 1
  accept := ({m} : Set M)ᶜ

theorem evalFrom_rejecting (s : Word A →* M) (m : M) (p : M) (xs : List A) :
    (rejectingDFA s m).evalFrom p xs=p*s (FreeMonoid.ofList xs) := by
  induction xs generalizing p with
  | nil => simp [DFA.evalFrom]
  | cons x xs ih =>
    change (rejectingDFA s m).evalFrom (p*s (FreeMonoid.of x)) xs=_
    rw [ih,show FreeMonoid.ofList (x::xs)=FreeMonoid.of x*FreeMonoid.ofList xs from rfl,map_mul,mul_assoc]

theorem accepts_rejecting (s : Word A →* M) (m : M) (w : Word A) :
    w.toList∈(rejectingDFA s m).accepts ↔ s w≠m := by
  change (rejectingDFA s m).evalFrom 1 w.toList∈({m} : Set M)ᶜ ↔ s w≠m
  rw [evalFrom_rejecting,one_mul,FreeMonoid.ofList_toList]
  rfl

theorem finite_state_intersection (s : Word A →* M) (m : M) (L : Set (Word A)) :
    deleted s L m=L∩FreeMonoid.toList ⁻¹' (rejectingDFA s m).accepts := by
  ext w
  exact and_congr Iff.rfl (accepts_rejecting s m w).symm

theorem characteristic_forced (s : Word A →* M) (m : M) (L : Set (Word A))
    (hm : ∃ w∈L,s w=m) {op : Set (Word A) → H} {lang : H → Set (Word A)} {C C' : Set (Word A)}
    (hC : CharSample op lang L C) (hC' : CharSample op lang (deleted s L m) C') :
    ∃ w∈C,s w=m := by
  obtain ⟨w,hw,ht⟩ := hm
  have hne : (L \ (deleted s L m)).Nonempty := ⟨w,hw,fun h => h.2 ht⟩
  obtain ⟨z,hCz,hLz,hn⟩ := characteristic_exclusion Set.inter_subset_left hne hC hC'
  exact ⟨z,hCz,by_contra fun h => hn ⟨hLz,h⟩⟩

theorem lock_forced [Encodable (Word A)] (s : Word A →* M) (m : M) (L : Set (Word A))
    (hm : ∃ w∈L,s w=m) (hPos : (deleted s L m).Nonempty)
    {hyp : List (Word A) → H} {lang : H → Set (Word A)} {σ : List (Word A)}
    (hσ : SemanticLock hyp lang L σ) (hex : TxtExOn hyp lang (deleted s L m)) :
    ∃ w∈σ,s w=m := by
  obtain ⟨w,hw,ht⟩ := hm
  have hne : (L \ (deleted s L m)).Nonempty := ⟨w,hw,fun h => h.2 ht⟩
  obtain ⟨z,hCz,hLz,hn⟩ := semantic_lock_exclusion Set.inter_subset_left hne hPos hσ hex
  exact ⟨z,hCz,by_contra fun h => hn ⟨hLz,h⟩⟩

theorem forcing_inclusion (s : Word A →* M) (m : M) (L : Set (Word A))
    (hm : ∃ w∈L,s w=m) {C : Set (Word A)} (hC : C⊆L)
    (h : C⊆deleted s L m → L⊆deleted s L m) :
    ∃ w∈C,s w=m := by
  classical
  by_contra! hn
  obtain ⟨w,hw,ht⟩ := hm
  exact (h (fun x hx => ⟨hC hx,hn x hx⟩) hw).2 ht

/-- Empty targets have no text in the paper's model. Even a learner
that identifies the singleton and vacuously identifies its deletion
can have the empty sequence as a semantic lock for the singleton. -/
theorem empty_deletion_needs_nonempty [Semigroup S] (s : PosWord A →ₙ* S) (w : PosWord A) :
    let L : Set (Word A) := {w.val}
    let m : WithOne S := (s w : WithOne S)
    let learner : List (Word A) → Set (Word A) := fun _ => L
    SubOne L s ∧ w.val∈L ∧ extendTyping s w.val=m ∧
      deleted (extendTyping s) L m=∅ ∧
      TxtExOn learner id L ∧ TxtExOn learner id (deleted (extendTyping s) L m) ∧
      SemanticLock learner id L [] ∧ ¬∃ x∈([] : List (Word A)), extendTyping s x=m := by
  dsimp only
  have he : deleted (extendTyping s) ({w.val} : Set (Word A)) (s w : WithOne S)=∅ := by
    ext x
    simp only [Set.mem_empty_iff_false,iff_false]
    intro hx
    have h := Set.mem_singleton_iff.mp hx.1
    exact hx.2 (h.symm ▸ extendTyping_pos s w)
  refine ⟨subOne_singleton s w.val,rfl,extendTyping_pos s w,he,?_,?_,?_,by simp⟩
  · intro _ _
    exact ⟨{w.val},rfl,0,fun _ _ => rfl⟩
  · rw [he]
    intro t ht
    exact ((ht (t 0)).mpr ⟨0,rfl⟩).elim
  · exact ⟨by simp,rfl,fun _ _ => rfl⟩

end P13.DeleteOutputType
