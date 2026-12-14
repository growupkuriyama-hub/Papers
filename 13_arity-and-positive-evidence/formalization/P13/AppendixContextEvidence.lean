import P11.WordCharacteristicSample
import P11.RetainedWordSize

/-! The A.5 witness set uses designated reaching contexts. Their
length need not be bounded by a typed derivation path, and the
canonical representatives are actual yields of the corresponding labels. -/
namespace P13.AppendixLG.ContextData
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG
open P11.FixedTyping.DirectWordRec FreeMonoid
open scoped BigOperators
variable {N A M : Type*} [Monoid M] {B : NullableBinaryCFG N A}

structure Data (B : NullableBinaryCFG N A) where
  p : ∀ X, B.Parse X
  root : N → N
  atStart : ∀ X, root X ∈ B.initial
  ctx : ∀ X, B.Context X (root X)

variable (P : Data B)

def chosen (X : N) : FreeMonoid A := ofList (P.p X).yield
def ctxPair (X : N) : FreeMonoid A × FreeMonoid A := (P.ctx X).exterior
noncomputable def reference (X : N) : FreeMonoid A := plugWord (ctxPair P X) (chosen P X)
noncomputable def ruleDatum (r : B.Production) : FreeMonoid A :=
  plugWord (ctxPair P r.head) (r.fill (chosen P))

theorem reference_live (X : N) : reference P X∈B.lang := by
  refine ⟨P.root X,P.atStart X,(P.ctx X).plug (P.p X),?_⟩
  exact Context.plug_yield ..

theorem fill_derives (r : B.Production) : ∃ p : B.Parse r.head,ofList p.yield=r.fill (chosen P) := by
  obtain ⟨r,hr⟩ := r
  rcases r with X|⟨X,a⟩|⟨X,Y⟩|⟨X,Y,Z⟩
  · exact ⟨.empty hr,rfl⟩
  · exact ⟨.leaf hr,rfl⟩
  · exact ⟨.unit hr (P.p Y),rfl⟩
  · exact ⟨.fork hr (P.p Y) (P.p Z),by simp [Parse.yield,Production.fill,chosen]⟩

theorem rule_live (r : B.Production) : ruleDatum P r∈B.lang := by
  obtain ⟨q,hQ⟩ := fill_derives P r
  refine ⟨_,P.atStart r.head,(P.ctx r.head).plug q,?_⟩
  rw [Context.plug_yield,hQ]
  rfl

variable [Fintype N] [Fintype A]

noncomputable def evidence : Finset (FreeMonoid A) := by
  classical
  exact Finset.univ.image (reference P) ∪ Finset.univ.image (ruleDatum P)

theorem evidence_ref (X : N) : reference P X∈evidence P := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem evidence_rule (r : B.Production) : ruleDatum P r∈evidence P := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem evidence_card : (evidence P).card≤Fintype.card N+Fintype.card B.Production := by
  classical
  unfold evidence
  exact (Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ) (Finset.card_image_le.trans_eq Finset.card_univ))

theorem evidence_live : (evidence P : Set (FreeMonoid A))⊆B.lang := by
  classical
  intro w hw
  rcases Finset.mem_union.mp hw with h|h
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp h
    exact reference_live P X
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact rule_live P r

variable {D : Set (FreeMonoid A)} (hD : (evidence P : Set (FreeMonoid A))⊆D)
variable (s : FreeMonoid A →* M)

def referenceFactor (X : N) : Observed D :=
  ⟨chosen P X,(ctxPair P X).1,(ctxPair P X).2,hD (evidence_ref P X)⟩

def filledFactor (r : B.Production) : Observed D :=
  ⟨r.fill (chosen P),(ctxPair P r.head).1,(ctxPair P r.head).2,hD (evidence_rule P r)⟩

theorem factors_merge (r : B.Production) (h : s (r.fill (chosen P))=s (chosen P r.head)) :
    classOf s (filledFactor P hD r)=classOf s (referenceFactor P hD r.head) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨h,_,_,hD (evidence_rule P r),hD (evidence_ref P r.head)⟩)

theorem simulate
    (hm : ∀ r : B.Production,s (r.fill (chosen P))=s (chosen P r.head))
    {X : N} (p : B.Parse X) :
    ∃ q : (grammar s D).Parse (classOf s (referenceFactor P hD X)),q.yield=p.yield := by
  induction p with
  | @empty X h =>
    let r : B.Production := ⟨.inl X,h⟩
    exact ⟨.empty ⟨filledFactor P hD r,rfl,factors_merge P hD s r (hm r)⟩,rfl⟩
  | @leaf X a h =>
    let r : B.Production := ⟨.inr (.inl (X,a)),h⟩
    exact ⟨.leaf ⟨filledFactor P hD r,rfl,factors_merge P hD s r (hm r)⟩,rfl⟩
  | @unit X Y h d ih =>
    let r : B.Production := ⟨.inr (.inr (.inl (X,Y))),h⟩
    have he : filledFactor P hD r=referenceFactor P hD Y := Subtype.ext rfl
    have hc := factors_merge P hD s r (hm r)
    rw [he] at hc
    obtain ⟨p,hP⟩ := ih
    have cast_yield {U V} (h : U=V) (p : (grammar s D).Parse U) :
        (h ▸ p : (grammar s D).Parse V).yield=p.yield := by subst V; rfl
    exact ⟨hc ▸ p,(cast_yield hc p).trans hP⟩
  | @fork X Y Z h p q ihP ihQ =>
    let r : B.Production := ⟨.inr (.inr (.inr (X,Y,Z))),h⟩
    obtain ⟨p',hp⟩ := ihP
    obtain ⟨q',hq⟩ := ihQ
    have rule : (grammar s D).pair (classOf s (referenceFactor P hD X))
        (classOf s (referenceFactor P hD Y)) (classOf s (referenceFactor P hD Z)) :=
      ⟨filledFactor P hD r,referenceFactor P hD Y,referenceFactor P hD Z,rfl,
        factors_merge P hD s r (hm r),rfl,rfl⟩
    exact ⟨.fork rule p' q',by simp [Parse.yield,hp,hq]⟩

theorem characteristic (hSub : WordSubst B.lang s)
    (hMono : ∀ {X} (p : B.Parse X),s (ofList p.yield)=s (chosen P X))
    (init : ∀ X, X∈B.initial → (ctxPair P X).1=1 ∧ (ctxPair P X).2=1) :
    Characteristic s B.lang (evidence P) := by
  refine ⟨evidence_live P,?_⟩
  intro E hSubE hSupE
  have hD : (evidence P : Set (FreeMonoid A))⊆(E : Set (FreeMonoid A)) := hSubE
  apply Set.Subset.antisymm (soundness hSupE hSub)
  intro w hw
  obtain ⟨X,hX,p,rfl⟩ := hw
  obtain ⟨q,hq⟩ := simulate P hD s (fun r => by
    obtain ⟨d,hd⟩ := fill_derives P r
    rw [←hd]
    exact hMono d) p
  have hW : chosen P X ∈ E := by
    have hRef : reference P X=chosen P X := by
      unfold reference plugWord
      rw [(init X hX).1,(init X hX).2,one_mul,mul_one]
    rw [←hRef]
    exact hD (evidence_ref P X)
  refine ⟨_,?_,q,by rw [hq]⟩
  exact ⟨referenceFactor P hD X,hW,rfl⟩

theorem evidence_lengths (T C : ℕ) (hT : 1≤T)
    (hP : ∀ X,(chosen P X).length≤T)
    (hC : ∀ X,(ctxPair P X).1.length+(ctxPair P X).2.length≤C)
    {w : FreeMonoid A} (hw : w∈evidence P) : w.length+1≤C+2*T+1 := by
  classical
  rcases Finset.mem_union.mp hw with h|h
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp h
    have hp := hP X
    have hc := hC X
    simp only [reference,plugWord,FreeMonoid.length_mul]
    omega
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    have hp := r.fill_length (chosen P) hT hP
    have hc := hC r.head
    simp only [ruleDatum,plugWord,FreeMonoid.length_mul]
    omega

theorem evidence_total (T C : ℕ) (hT : 1≤T)
    (hP : ∀ X,(chosen P X).length≤T)
    (hC : ∀ X,(ctxPair P X).1.length+(ctxPair P X).2.length≤C) :
    (∑ w∈evidence P,(w.length+1))≤(Fintype.card N+Fintype.card B.Production)*(C+2*T+1) := by
  calc
    _ ≤ ∑ w∈evidence P,(C+2*T+1) := Finset.sum_le_sum
      (fun _ hw => evidence_lengths P T C hT hP hC hw)
    _ = (evidence P).card*(C+2*T+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (evidence_card P)

end P13.AppendixLG.ContextData
