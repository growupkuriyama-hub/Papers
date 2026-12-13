import P13.Arity
import P11.ExecutableWordLearner

/-! The word case of the sorted witness construction, with a
separate bound for the exteriors. Unlike a forest of names, it
does not charge a representative once per level of a reaching
context. There is one reference per label and one datum per rule. -/
namespace P13.ShortExterior
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P11.FixedTyping.DirectWordRec FreeMonoid

variable {N A M : Type*} [Monoid M] {G : NullableBinaryCFG N A} {s : Word A →* M}

structure Exteriors (G : NullableBinaryCFG N A) (T : ℕ) where
  around : N → Word A × Word A
  cost : ∀ X, (around X).1.length+(around X).2.length≤T
  accepts : ∀ {X} (p : G.Parse X), plugWord (around X) (ofList p.yield) ∈ G.lang

variable {U T : ℕ} (R : Representatives G s U) (E : Exteriors G T)

def reference (X : N) : Word A := plugWord (E.around X) (R.word X)
def ruleDatum (r : G.Production) : Word A := plugWord (E.around r.head) (r.fill R.word)

section Finite
variable [Fintype N] [Fintype A]

noncomputable def evidence : Finset (Word A) := by
  classical
  exact ((initialSet G).image R.word ∪ Finset.univ.image (reference R E)) ∪
    Finset.univ.image (ruleDatum R E)

theorem initial_mem {X : N} (hx : X∈G.initial) : R.word X∈evidence R E := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨X,(mem_initialSet X).mpr hx,rfl⟩))

theorem reference_mem (X : N) : reference R E X∈evidence R E := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨X,Finset.mem_univ _,rfl⟩))

theorem rule_mem (r : G.Production) : ruleDatum R E r∈evidence R E := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)

theorem evidence_card :
    (evidence R E).card≤2*Fintype.card N+Fintype.card G.Production := by
  classical
  unfold evidence
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans_eq Finset.card_univ))
  refine (Finset.card_union_le _ _).trans ?_
  rw [Nat.two_mul]
  exact Nat.add_le_add (Finset.card_image_le.trans (Finset.card_le_univ _))
    (Finset.card_image_le.trans_eq Finset.card_univ)

theorem evidence_word_length (w : Word A) (hw : w∈evidence R E) :
    w.length+1≤T+2*max 1 U+1 := by
  classical
  rcases Finset.mem_union.mp hw with hh | hh
  · rcases Finset.mem_union.mp hh with hw | hw
    · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hw
      have := R.bounded X
      have := le_max_right 1 U
      omega
    · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hw
      have hC := E.cost X
      have hU := (R.bounded X).trans (le_max_right 1 U)
      simp only [reference,plugWord,FreeMonoid.length_mul]
      omega
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hh
    have hC := E.cost r.head
    have hU := r.fill_length R.word (le_max_left 1 U)
      (fun X => (R.bounded X).trans (le_max_right 1 U))
    simp only [ruleDatum,plugWord,FreeMonoid.length_mul]
    omega

theorem evidence_subset (hP : ∀ X, Nonempty (G.Parse X)) :
    (evidence R E : Set (Word A)) ⊆ G.lang := by
  classical
  intro w hw
  rcases Finset.mem_union.mp hw with hh | hh
  · rcases Finset.mem_union.mp hh with hw | hw
    · obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨p⟩ := hP X
      have hp : ofList p.yield∈G.lang := ⟨X,(mem_initialSet X).mp hX,p,rfl⟩
      simpa using (R.dist p 1 1).mp (by simpa using hp)
    · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨p⟩ := hP X
      exact (R.dist p _ _).mp (E.accepts p)
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨p,_,hd⟩ := r.fill_agrees R hP
    exact (hd _ _).mp (E.accepts p)

variable {D : Set (Word A)} (hD : (evidence R E : Set (Word A))⊆D)

def repFactor (X : N) : Observed D :=
  ⟨R.word X,⟨(E.around X).1,(E.around X).2,hD (reference_mem R E X)⟩⟩

def ruleFactor (r : G.Production) : Observed D :=
  ⟨r.fill R.word,⟨(E.around r.head).1,(E.around r.head).2,hD (rule_mem R E r)⟩⟩

theorem merge_of_rule (r : G.Production) (ht : s (r.fill R.word)=s (R.word r.head)) :
    classOf s (ruleFactor R E hD r)=classOf s (repFactor R E hD r.head) := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _
    ⟨ht,(E.around r.head).1,(E.around r.head).2,hD (rule_mem R E r),hD (reference_mem R E r.head)⟩

omit [Fintype N] [Fintype A] in
private theorem cast_yield {Q : Type*} {H : NullableBinaryCFG Q A}
    {x y : Q} (h : x=y) (p : H.Parse x) : (h ▸ p : H.Parse y).yield=p.yield := by
  cases h
  rfl

theorem simulate (hMatch : ∀ r : G.Production, s (r.fill R.word)=s (R.word r.head))
    {X : N} (p : G.Parse X) :
    ∃ q : (grammar s D).Parse (classOf s (repFactor R E hD X)), q.yield=p.yield := by
  induction p with
  | @empty X h =>
    let r : G.Production := ⟨.inl X,h⟩
    exact ⟨.empty ⟨ruleFactor R E hD r,rfl,merge_of_rule R E hD r (hMatch r)⟩,rfl⟩
  | @leaf X a h =>
    let r : G.Production := ⟨.inr (.inl (X,a)),h⟩
    exact ⟨.leaf ⟨ruleFactor R E hD r,rfl,merge_of_rule R E hD r (hMatch r)⟩,rfl⟩
  | @unit X Y h p ih =>
    let r : G.Production := ⟨.inr (.inr (.inl (X,Y))),h⟩
    have he : ruleFactor R E hD r=repFactor R E hD Y := Subtype.ext rfl
    obtain ⟨q,hq⟩ := ih
    have hm := merge_of_rule R E hD r (hMatch r)
    rw [he] at hm
    change classOf s (repFactor R E hD Y)=classOf s (repFactor R E hD X) at hm
    exact ⟨hm ▸ q,(cast_yield hm q).trans hq⟩
  | @fork X Y Z h p q ihp ihq =>
    let r : G.Production := ⟨.inr (.inr (.inr (X,Y,Z))),h⟩
    obtain ⟨p',hp⟩ := ihp
    obtain ⟨q',hq⟩ := ihq
    have hr : (grammar s D).pair (classOf s (repFactor R E hD X))
        (classOf s (repFactor R E hD Y)) (classOf s (repFactor R E hD Z)) :=
      ⟨ruleFactor R E hD r,repFactor R E hD Y,repFactor R E hD Z,rfl,
        merge_of_rule R E hD r (hMatch r),rfl,rfl⟩
    exact ⟨.fork hr p' q',by simp [Parse.yield,hp,hq]⟩

theorem characteristic (hP : ∀ X, Nonempty (G.Parse X)) (hs : WordSubst G.lang s) :
    Characteristic s G.lang (evidence R E) := by
  classical
  refine ⟨evidence_subset R E hP,?_⟩
  intro D hc hd
  have hD : (evidence R E : Set (Word A))⊆(D : Set (Word A)) := hc
  apply Set.Subset.antisymm (soundness hd hs)
  rintro _ ⟨X,hX,p,rfl⟩
  obtain ⟨q,hq⟩ := simulate R E hD (fun r => by
    obtain ⟨p,ht,_⟩ := r.fill_agrees R hP
    exact ht.symm.trans (R.type p)) p
  exact ⟨classOf s (repFactor R E hD X),⟨repFactor R E hD X,hc (initial_mem R E hX),rfl⟩,
    q,by rw [hq]⟩

end Finite
end P13.ShortExterior
