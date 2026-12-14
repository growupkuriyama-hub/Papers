import P13.DiagnosticSupport.TransitionBoundedBranch
import Mathlib.Logic.Relation

/-! Semantic correctness of the reachability reduction in Proposition 6.3.
The space needed to generate the encoded tables is a separate claim. -/
namespace P11.FixedTyping.LabelledGraph.DagReduction

open Relation
variable {V : Type*} [DecidableEq V] {E : V → V → Prop}

inductive State (V : Type*) where
  | vertex (x : V)
  | trap
  | done

inductive Label (E : V → V → Prop) where
  | arc (e : {p : V × V // E p.1 p.2})
  | finish
  | reset (tag : Bool)

def stateEquiv : State V ≃ Option (Option V) where
  toFun
    | .vertex x => some (some x)
    | .trap => some none
    | .done => none
  invFun
    | some (some x) => .vertex x
    | some none => .trap
    | none => .done
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance [Fintype V] : Fintype (State V) := Fintype.ofEquiv _ stateEquiv.symm

omit [DecidableEq V] in
theorem card_state [Fintype V] : Fintype.card (State V) = Fintype.card V + 2 := by
  rw [Fintype.card_congr stateEquiv,Fintype.card_option,Fintype.card_option]

def labelEquiv : Label E ≃ ({p : V × V // E p.1 p.2} ⊕ Option Bool) where
  toFun
    | .arc e => .inl e
    | .finish => .inr none
    | .reset b => .inr (some b)
  invFun
    | .inl e => .arc e
    | .inr none => .finish
    | .inr (some b) => .reset b
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance [Fintype V] [DecidableRel E] : Fintype (Label E) :=
  Fintype.ofEquiv _ (labelEquiv (E:=E)).symm

omit [DecidableEq V] in
theorem card_label [Fintype V] [DecidableRel E] :
    Fintype.card (Label E) = Fintype.card {p : V × V // E p.1 p.2} + 3 := by
  rw [Fintype.card_congr (labelEquiv (E:=E)),Fintype.card_sum,Fintype.card_option]
  rfl

def delta (source target : V) : State V → Label E → State V
  | .done, _ => .done
  | _, .reset _ => .vertex source
  | .vertex x, .arc ⟨(a,b),_⟩ => if x=a then .vertex b else .trap
  | .vertex x, .finish => if x=target then .done else .trap
  | .trap, _ => .trap

variable (source target : V)

@[simp] theorem read_done (w : List (Label E)) :
    read ((delta (E:=E) source target)) State.done w = State.done := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih

/-- States that cannot reach done if the original source cannot reach
the target. Trap is not globally absorbing: resets take it to source. -/
def Safe (p : State V) : Prop :=
  match p with
  | .vertex x => ReflTransGen E source x
  | .trap => True
  | .done => False

private theorem safe_step (h : ¬ ReflTransGen E source target)
    (p : State V) (hp : Safe (E:=E) source p) (a : Label E) :
    Safe (E:=E) source ((delta (E:=E) source target) p a) := by
  cases p with
  | done => exact hp.elim
  | trap =>
    cases a with
    | reset => exact ReflTransGen.refl
    | arc | finish => trivial
  | vertex x =>
    cases a with
    | reset => exact ReflTransGen.refl
    | finish =>
      have hne : x ≠ target := fun he => h (he ▸ hp)
      simp [delta,hne,Safe]
    | arc arc =>
      obtain ⟨⟨u,v⟩,huv⟩ := arc
      by_cases he : x=u
      · subst x
        simpa [delta,Safe] using (ReflTransGen.tail (show ReflTransGen E source u from hp) huv)
      · simp [delta,he,Safe]

private theorem safe_read (h : ¬ ReflTransGen E source target)
    (p : State V) (hp : Safe (E:=E) source p) (w : List (Label E)) :
    Safe (E:=E) source (read ((delta (E:=E) source target)) p w) := by
  induction w generalizing p with
  | nil => exact hp
  | cons a w ih => exact ih _ (safe_step source target h p hp a)

private def Dead (p : State V × State V) : Prop :=
  p.1 = p.2 ∨ (Safe (E:=E) source p.1 ∧ p.2 = .done) ∨ (p.1 = .done ∧ Safe (E:=E) source p.2)

private theorem dead_read (h : ¬ ReflTransGen E source target) {p : State V × State V}
    (hp : Dead (E:=E) source p) (w : List (Label E)) :
    Dead (E:=E) source (read (pairStep ((delta (E:=E) source target))) p w) := by
  rw [read_pairStep]
  rcases hp with he | ⟨hs,hd⟩ | ⟨hd,hs⟩
  · exact Or.inl (congrArg (fun p' => read ((delta (E:=E) source target)) p' w) he)
  · exact Or.inr (Or.inl ⟨safe_read source target h _ hs w,by rw [hd,read_done]⟩)
  · exact Or.inr (Or.inr ⟨by rw [hd,read_done],safe_read source target h _ hs w⟩)

private theorem dead_not_mergeable (h : ¬ ReflTransGen E source target) {p : State V × State V}
    (hp : Dead (E:=E) source p) :
    ¬ Mergeable ((delta (E:=E) source target)) p := by
  rintro ⟨hne,z,w,hw⟩
  rw [read_pairStep] at hw
  rcases hp with he | ⟨hs,hd⟩ | ⟨hd,hs⟩
  · exact hne he
  · have he := congrArg Prod.snd hw
    change read ((delta (E:=E) source target)) p.2 w = z at he
    rw [hd,read_done] at he
    subst z
    have he := congrArg Prod.fst hw
    have hh := safe_read source target h p.1 hs w
    rw [show read ((delta (E:=E) source target)) p.1 w = State.done from he] at hh
    exact hh
  · have he := congrArg Prod.fst hw
    change read ((delta (E:=E) source target)) p.1 w = z at he
    rw [hd,read_done] at he
    subst z
    have he := congrArg Prod.snd hw
    have hh := safe_read source target h p.2 hs w
    rw [show read ((delta (E:=E) source target)) p.2 w = State.done from he] at hh
    exact hh

/-- With an unreachable target, a reset destroys all possibility of
ending at an off-diagonal mergeable pair: it either merges the pair
already, or separates done permanently from a safe state. -/
private theorem reset_dead (p : State V × State V) (b : Bool) :
    Dead (E:=E) source (pairStep ((delta (E:=E) source target)) p (.reset b)) := by
  obtain ⟨p,q⟩ := p
  cases p <;> cases q <;>
    simp [Dead,pairStep,delta,Safe,ReflTransGen.refl]

private theorem clean_of_merging_endpoint (h : ¬ ReflTransGen E source target)
    (p : State V × State V) (w : List (Label E))
    (hm : Mergeable ((delta (E:=E) source target)) (read (pairStep ((delta (E:=E) source target))) p w)) :
    ∀ b : Bool, Label.reset b ∉ w := by
  intro b hb
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hb
  rw [read_append,read_cons] at hm
  exact dead_not_mergeable source target h
    (dead_read source target h
      (reset_dead source target (read (pairStep ((delta (E:=E) source target))) p u) b) v) hm

/-- A reset-free word ending at an old vertex has followed graph
edges throughout, and has taken a nonempty graph path if it is nonempty. -/
private theorem clean_vertex_path (p : State V) (w : List (Label E)) (y : V)
    (hclean : ∀ b : Bool, Label.reset b ∉ w)
    (hy : read ((delta (E:=E) source target)) p w = .vertex y) :
    ∃ x : V, p = .vertex x ∧ ((w = [] ∧ x = y) ∨ TransGen E x y) := by
  induction w generalizing p with
  | nil => exact ⟨y,hy,Or.inl ⟨rfl,rfl⟩⟩
  | cons a w ih =>
    have hc : ∀ b : Bool, Label.reset b ∉ w :=
      fun b hb => hclean b (List.mem_cons_of_mem _ hb)
    obtain ⟨z,hz,ht⟩ := ih ((delta (E:=E) source target) p a) hc hy
    cases a with
    | reset b => exact (hclean b (List.mem_cons_self ..)).elim
    | finish =>
      cases p with
      | trap | done => contradiction
      | vertex x =>
        simp only [delta] at hz
        split at hz <;> contradiction
    | arc e =>
      obtain ⟨⟨u,v⟩,he⟩ := e
      cases p with
      | trap | done => contradiction
      | vertex x =>
        simp only [delta] at hz
        by_cases hx : x=u
        · subst x
          simp at hz
          subst z
          have hp : ReflTransGen E v y := by
            rcases ht with ⟨_,rfl⟩ | ht
            · exact ReflTransGen.refl
            · exact ht.to_reflTransGen
          exact ⟨u,rfl,Or.inr (TransGen.head' he hp)⟩
        · simp [hx] at hz

private theorem old_reach {x y : V} (h : ReflTransGen E x y) :
    Reach ((delta (E:=E) source target)) (.vertex x) (.vertex y) := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | @tail u v _ he ih =>
    exact ih.trans ⟨[.arc ⟨(u,v),he⟩],by simp [delta]⟩

private theorem no_return_at_merging_pair (h : ¬ ReflTransGen E source target)
    (acyclic : ∀ x : V, ¬ TransGen E x x) (p : State V × State V)
    (hm : Mergeable ((delta (E:=E) source target)) p) (w : List (Label E))
    (hw : w ≠ []) : read (pairStep ((delta (E:=E) source target))) p w ≠ p := by
  intro he
  have clean := clean_of_merging_endpoint source target h p w (he.symm ▸ hm)
  have h₁ : read ((delta (E:=E) source target)) p.1 w = p.1 := by
    rw [read_pairStep] at he
    exact congrArg Prod.fst he
  have h₂ : read ((delta (E:=E) source target)) p.2 w = p.2 := by
    rw [read_pairStep] at he
    exact congrArg Prod.snd he
  have notOld (r : State V) (hr : read ((delta (E:=E) source target)) r w = r) :
      ∀ x : V, r ≠ .vertex x := by
    intro x hx
    subst r
    obtain ⟨u,hu,hcycle⟩ := clean_vertex_path source target _ w x clean hr
    cases hu
    exact acyclic _ (hcycle.resolve_left (fun h => hw h.1))
  obtain ⟨x,y⟩ := p
  have hd : Dead (E:=E) source (x,y) := by
    cases x with
    | vertex x => exact (notOld _ h₁ _ rfl).elim
    | trap =>
      cases y with
      | vertex y => exact (notOld _ h₂ _ rfl).elim
      | trap => exact Or.inl rfl
      | done => exact Or.inr (Or.inl ⟨trivial,rfl⟩)
    | done =>
      cases y with
      | vertex y => exact (notOld _ h₂ _ rfl).elim
      | trap => exact Or.inr (Or.inr ⟨rfl,trivial⟩)
      | done => exact Or.inl rfl
  exact dead_not_mergeable source target h hd hm

/-- The exact DAG reachability reduction used in the manuscript, before
an implementation or resource bound for emitting transition lists. -/
theorem reach_iff_branch (acyclic : ∀ x : V, ¬ TransGen E x x) :
    ReflTransGen E source target ↔
      ∃ p, Mergeable ((delta (E:=E) source target) : State V → Label E → _) p ∧
        InternalBranch (pairStep ((delta (E:=E) source target))) p := by
  classical
  constructor
  · intro h
    obtain ⟨w,hw⟩ := old_reach source target h
    refine ⟨(.vertex source,.done), ⟨by simp, .done,w ++ [.finish],?_⟩, ?_⟩
    · rw [read_pairStep,read_done,read_append,hw]
      simp [delta]
    · exact ⟨.reset false,.reset true,by simp,⟨[],rfl⟩,⟨[],rfl⟩⟩
  · rintro ⟨p,hm,a,_,_,⟨w,hret⟩,_⟩
    by_contra h
    exact no_return_at_merging_pair source target h acyclic p hm (a::w) (by simp) hret

/-- The accepting polarity of the semantic reduction. The output type
semigroup is generated internally by the reduction's letter actions. -/
theorem reach_iff_failure [Fintype V] (acyclic : ∀ x : V, ¬ TransGen E x x)
    (K : MinimalIdeal (Generated (delta (E:=E) source target))) :
    ReflTransGen E source target ↔
      ¬ FibreCondition K (Generated.typing (delta (E:=E) source target)) :=
  (reach_iff_branch source target acyclic).trans
    ((Generated.failure_iff_branch (delta (E:=E) source target) K).symm)

end P11.FixedTyping.LabelledGraph.DagReduction
