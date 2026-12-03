import KuriyamaMathlib.CFG.TypedRules
import KuriyamaMathlib.Learning.StableSoundness

/-! The relational candidate generator and exact finite-test rule
selection of the typed dual learner. No extra rule pruning is imposed.
The terminal blocks occur in order, with arbitrary intervening gaps. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def TupleOccurs : List (Word α) → Word α → Prop
  | [], _ => True
  | x::xs, w => ∃ p q, w=p++x++q ∧ TupleOccurs xs q

theorem tupleOccurs_letter {blocks : List (Word α)} {w : Word α}
    (h : TupleOccurs blocks w) (x : Word α) (hx : x ∈ blocks)
    (a : α) (ha : a ∈ x) : a ∈ w := by
  induction blocks generalizing w with
  | nil => simp at hx
  | cons b bs ih =>
    obtain ⟨p,q,he,ht⟩ := h
    rw [he]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [ha]
    · have hh := ih ht hx
      simp [hh]

def tupleRhs (parts : List (Word α × N)) (last : Word α) :
    List (MixedSymbol N α) :=
  match parts with
  | [] => last.map Sum.inr
  | (w,A)::rest => w.map Sum.inr ++ Sum.inl A :: tupleRhs rest last

def terminalBlocks (parts : List (Word α × N)) (last : Word α) :
    List (Word α) := parts.map Prod.fst ++ [last]

theorem tupleRhs_terminal (parts : List (Word α × N)) (last : Word α)
    (a : α) (ha : Sum.inr a ∈ tupleRhs parts last) :
    ∃ w ∈ terminalBlocks parts last, a ∈ w := by
  induction parts with
  | nil =>
    obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
    have h : b=a := Sum.inr.inj he
    subst b
    exact ⟨last,by simp [terminalBlocks],hb⟩
  | cons p ps ih =>
    rcases p with ⟨w,A⟩
    simp only [tupleRhs,List.mem_append,List.mem_cons] at ha
    rcases ha with ha | he | ha
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
      have h : b=a := Sum.inr.inj he
      subst b
      exact ⟨w,by simp [terminalBlocks],hb⟩
    · cases he
    · obtain ⟨v,hv,hav⟩ := ih ha
      exact ⟨v,by simpa [terminalBlocks] using Or.inr hv,hav⟩

theorem rhs_avoids_letter (X : N → Set (Word α)) (a : α)
    (hX : ∀ A w, w ∈ X A → a ∉ w) (rhs : List (MixedSymbol N α))
    (hR : Sum.inr a ∉ rhs) (w : Word α) (hw : RhsRealizes X rhs w) :
    a ∉ w := by
  induction rhs generalizing w with
  | nil =>
    have he : w=[] := hw
    simp [he]
  | cons s rhs ih =>
    have ht : Sum.inr a ∉ rhs := fun h => hR (List.mem_cons_of_mem _ h)
    cases s with
    | inl A =>
      obtain ⟨x,y,rfl,hx,hy⟩ := hw
      simp only [List.mem_append,not_or]
      exact ⟨hX A x hx,ih ht y hy⟩
    | inr b =>
      obtain ⟨y,rfl,hy⟩ := hw
      have hn : a ≠ b := fun he => hR (by simp [he])
      simp [hn,ih ht y hy]

theorem generated_terminal_seen (R : MixedRules N α) (I : Set N)
    (a : α) (w : Word α) (hw : w ∈ grammarLanguage R I) (ha : a ∈ w) :
    ∃ A rhs, R A rhs ∧ Sum.inr a ∈ rhs := by
  classical
  by_contra hn
  let X : N → Set (Word α) := fun _ => {w | a ∉ w}
  have hc : GrammarClosed R X := by
    apply (closed_iff_rules R X).mpr
    intro A rhs hr w hw
    exact rhs_avoids_letter X a (fun _ _ h => h) rhs
      (fun h => hn ⟨A,rhs,hr,h⟩) w hw
  obtain ⟨A,_,hw⟩ := hw
  exact leastClosed_subset R hc A hw ha

abbrev DualLabel (α : Type u) (M : Type z) := Finset (Context α) × M

def dualCategory (L : Set (Word α)) (obs : Word α → M) (A : DualLabel α M) :
    Set (Word α) := exemplars L (↑A.1) ∩ fiber obs A.2

def dualLabelAllowed (D : Set (Word α)) (k : Nat) (A : DualLabel α M) : Prop :=
  A.1.Nonempty ∧ A.1.card ≤ k ∧ (↑A.1 : Set (Context α)) ⊆ ContextsOf D

def DualCandidate (D : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (A : DualLabel α M) (rhs : List (MixedSymbol (DualLabel α M) α)) : Prop :=
  dualLabelAllowed D k A ∧
  (∀ B, Sum.inl B ∈ rhs → dualLabelAllowed D k B) ∧
  A.2 = rhsType obs Prod.snd e mul rhs ∧
  ∃ parts : List (Word α × DualLabel α M), ∃ last : Word α,
    parts.length ≤ r ∧ rhs=tupleRhs parts last ∧
    ∃ w ∈ D, TupleOccurs (terminalBlocks parts last) w

def DualStageRules (D E L : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M) :
    MixedRules (DualLabel α M) α :=
  fun A rhs => DualCandidate D r k obs e mul A rhs ∧
    rhsSet (fun B => E ∩ dualCategory L obs B) rhs ⊆ dualCategory L obs A

def dualStageInitial (D E L : Set (Word α)) (k : Nat) (obs : Word α → M) :
    Set (DualLabel α M) :=
  {A | dualLabelAllowed D k A ∧ E ∩ dualCategory L obs A ⊆ L}

theorem dualStage_terminal_observed (D E L : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M) (w : Word α)
    (hw : w ∈ grammarLanguage (DualStageRules D E L r k obs e mul)
      (dualStageInitial D E L k obs)) (a : α) (ha : a ∈ w) :
    ∃ v ∈ D, a ∈ v := by
  obtain ⟨A,rhs,hr,hm⟩ := generated_terminal_seen _ _ a w hw ha
  obtain ⟨parts,last,_,he,v,hv,hocc⟩ := hr.1.2.2.2
  rw [he] at hm
  obtain ⟨x,hx,hax⟩ := tupleRhs_terminal parts last a hm
  exact ⟨v,hv,tupleOccurs_letter hocc x hx a hax⟩

theorem dual_invalid_candidate_rejected (D E L : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hclosed : GrammarClosed (DualStageRules D E L r k obs e mul) (dualCategory L obs))
    (A : DualLabel α M) (rhs : List (MixedSymbol (DualLabel α M) α))
    (hc : DualCandidate D r k obs e mul A rhs)
    (hbad : ¬ (rhsSet (dualCategory L obs) rhs ⊆ dualCategory L obs A)) :
    ¬ (rhsSet (fun B => E ∩ dualCategory L obs B) rhs ⊆ dualCategory L obs A) := by
  intro h
  exact hbad ((closed_iff_rules _ _).mp hclosed A rhs ⟨hc,h⟩)

end KuriyamaMathlib
