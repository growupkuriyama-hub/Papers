import P10.BooleanContext
import P10.FiniteMacros

namespace P10

def Rooted2.cheapLevel {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S) :
    Nat → Term S → Prop
  | 0, t => t = bad ∨ t = good
  | n+1, t => t = bad ∨
      ∃ x y, r.cheapLevel good bad n x ∧ r.cheapLevel good bad n y ∧ t = r.fill x y

theorem Rooted2.cheapLevel_bad {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S)
    (n : Nat) : r.cheapLevel good bad n bad := by
  cases n <;> exact Or.inl rfl

theorem Rooted2.cheapLevel_rare {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S)
    (n : Nat) : r.cheapLevel good bad n (r.rare good n) := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih => exact Or.inr ⟨_,_,ih,ih,rfl⟩

theorem Rooted2.cheapLevel_unique {S : Signature.{0}} {A : Type}
    (r : Rooted2 S) (a : Algebra S A) (p : A)
    (h : ∀ x y, r.eval a x y = p ↔ x = p ∧ y = p)
    (good bad : Term S) (hg : good.eval a = p) (hb : bad.eval a ≠ p)
    (n : Nat) :
    (r.rare good n).eval a = p ∧
      ∀ t, r.cheapLevel good bad n t → t.eval a = p → t = r.rare good n := by
  induction n with
  | zero =>
    refine ⟨hg,?_⟩
    intro t ht he
    rcases ht with rfl | rfl
    · exact False.elim (hb he)
    · rfl
  | succ n ih =>
    refine ⟨?_,?_⟩
    · rw [Rooted2.rare,r.eval_fill]
      exact (h _ _).mpr ⟨ih.1,ih.1⟩
    · intro t ht he
      rcases ht with rfl | ⟨x,y,hx,hy,rfl⟩
      · exact False.elim (hb he)
      · rw [r.eval_fill] at he
        obtain ⟨h₁,h₂⟩ := (h _ _).mp he
        rw [ih.2 x hx h₁,ih.2 y hy h₂]
        rfl

def cheapRows {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S)
    (n : Nat) (i : Fin (n+1)) : List (Template S (Fin (n+1))) :=
  [Template.ground bad,
    if h : i.val = 0 then Template.ground good
    else
      let j : Fin (n+1) := ⟨i.val-1,by have := i.isLt; omega⟩
      Template.applyPair r (.var j) (.var j)]

theorem cheapRows_forms {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S)
    (n : Nat) (i : Fin (n+1)) (p : Template S (Fin (n+1)))
    (hp : p ∈ cheapRows r good bad n i) :
    p = Template.ground bad ∨ p = Template.ground good ∨
      ∃ j : Fin (n+1), p = Template.applyPair r (.var j) (.var j) := by
  by_cases hi : i.val=0
  · simp [cheapRows,hi] at hp
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp [cheapRows,hi] at hp
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨_,h⟩)

theorem cheapRows_nonvar {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S)
    (n : Nat) (i : Fin (n+1)) (p : Template S (Fin (n+1)))
    (hp : p ∈ cheapRows r good bad n i) :
    ∃ f ps, p = .node f ps := by
  rcases cheapRows_forms r good bad n i p hp with rfl | rfl | ⟨j,rfl⟩
  · cases bad with | node f cs => exact ⟨f,_,rfl⟩
  · cases good with | node f cs => exact ⟨f,_,rfl⟩
  · exact ⟨r.symbol,_,rfl⟩

theorem cheapRows_equations {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S)
    (n : Nat) (i : Fin (n+1)) (t : Term S) :
    r.cheapLevel good bad i.val t ↔
      ∃ p ∈ cheapRows r good bad n i,
        p.Matches (fun j : Fin (n+1) => r.cheapLevel good bad j.val) t := by
  by_cases hi : i.val=0
  · simp [cheapRows,hi,Rooted2.cheapLevel,Template.matches_ground,or_and_right,exists_or]
  · conv_lhs => rw [show i.val = (i.val-1)+1 by omega]
    simp [cheapRows,hi,Rooted2.cheapLevel,Template.matches_ground,
      Template.matches_pair,Template.matches_var_iff,or_and_right,exists_or]

def cheapBudget {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S) : Nat :=
  max (max good.nodes bad.nodes) (r.shellNodes+2)

theorem cheapRows_budget {S : Signature.{0}} (r : Rooted2 S) (good bad : Term S)
    (n : Nat) (i : Fin (n+1)) (p : Template S (Fin (n+1)))
    (hp : p ∈ cheapRows r good bad n i) : p.mass 1 (fun _ => 1) ≤ cheapBudget r good bad := by
  rcases cheapRows_forms r good bad n i p hp with rfl | rfl | ⟨j,rfl⟩
  · rw [Template.mass_ground,Nat.one_mul]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [Template.mass_ground,Nat.one_mul]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · simp only [Template.mass_pair,Template.mass,Nat.one_mul]
    change r.shellNodes+2 ≤ cheapBudget r good bad
    exact
        (le_max_right (max good.nodes bad.nodes) (r.shellNodes+2))

theorem Rooted2.constant_thickness_exponential {S : Signature.{0}} [Finite S.Symbol]
    {A : Type} [Fintype A] (r : Rooted2 S) (a : Algebra S A) (p : A)
    (h : ∀ x y, r.eval a x y = p ↔ x = p ∧ y = p)
    (good bad : Term S) (hg : good.eval a = p) (hb : bad.eval a ≠ p) :
    ∃ C : Nat, ∀ n : Nat,
      ∃ (Q : Type) (iq : Fintype Q), letI := iq
      ∃ g : RTG S Q,
        (∀ q, g.productive q) ∧ Fintype.card Q ≤ C*(n+1) ∧
        g.ruleCount ≤ C*(n+1) ∧ g.ordinaryThickness ≤ C ∧
        2^n ≤ g.typedThickness a := by
  let V := cheapBudget r good bad
  have hV : 1 ≤ V := (by omega : 1 ≤ r.shellNodes+2).trans (le_max_right _ _)
  let C := 2+2*V+bad.nodes*V
  refine ⟨C,fun n => ?_⟩
  let rows := cheapRows r good bad n
  let start := fun i : Fin (n+1) => i.val = n
  let m := finiteMacros start rows
  let L := fun i : Fin (n+1) => r.cheapLevel good bad i.val
  have hmass := cheapRows_budget r good bad n
  have hlen (i : Fin (n+1)) : (rows i).length ≤ 2 := by rfl
  have he : m.Equations L := finiteMacros_equations start rows
    (cheapRows_nonvar r good bad n) L (cheapRows_equations r good bad n)
  have ht := finiteMacros_thickness start rows he (fun _ => bad)
    (fun i => r.cheapLevel_bad good bad i.val)
    bad.nodes V bad.nodes_pos hV (fun _ => le_rfl) hmass
  have hc := finiteMacros_aux_budget start rows 2 V hlen hmass
  have hr := finiteMacros_rule_budget start rows 2 hlen
  have hbound : m.compile.ruleCount ≤ C*(n+1) := by
    calc
      _ ≤ Fintype.card (Fin (n+1))*2 + Fintype.card (Fin (n+1))*(2*V) :=
        hr.trans (Nat.add_le_add_left hc _)
      _ = (n+1)*(2+2*V) := by simp [Nat.mul_add]
      _ ≤ _ := by rw [Nat.mul_comm C]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hn : 2^n ≤ m.compile.typedThickness a := by
    have hlang := m.compile_initial_language he (finiteMacros_nonvar start rows)
      (finiteMacros_closed start rows)
    have hL (t : Term S) : m.compile.lang t ↔ r.cheapLevel good bad n t := by
      rw [hlang]
      constructor
      · rintro ⟨i,hi,ht⟩
        change i.val = n at hi
        exact hi ▸ ht
      · intro ht
        exact ⟨⟨n,by omega⟩,rfl,ht⟩
    have hu := r.cheapLevel_unique a p h good bad hg hb n
    exact (r.rare_nodes good n).trans
      (m.compile.typedThickness_unique_type_lower a _
        ((hL _).mpr (r.cheapLevel_rare good bad n))
        (fun t ht he => hu.2 t ((hL t).mp ht) (he.trans hu.1)))
  refine ⟨m.State,inferInstance,m.compile,ht.1,?_,hbound,?_,hn⟩
  · exact (m.compile.states_le_ruleCount ht.1).trans hbound
  · exact ht.2.trans (Nat.le_add_left _ _)

theorem nonaffine_boolean_constant_thickness_lower {S : Signature.{0}} [Finite S.Symbol]
    (a : Algebra S B2) (onto : ∀ p, ∃ t : Term S, t.eval a = p) (hna : ¬ BooleanAffine a) :
    ∃ C : Nat, ∀ n : Nat,
      ∃ (Q : Type) (iq : Fintype Q), letI := iq
      ∃ g : RTG S Q,
        (∀ q, g.productive q) ∧ Fintype.card Q ≤ C*(n+1) ∧
        g.ruleCount ≤ C*(n+1) ∧ g.ordinaryThickness ≤ C ∧ 2^n ≤ g.typedThickness a := by
  obtain ⟨r,b,hr⟩ := nonaffine_boolean_conjunctive_root a onto hna
  obtain ⟨good,hg⟩ := onto (boolGroup b)
  obtain ⟨bad,hb⟩ := onto (boolGroup (!b))
  have hn : bad.eval a ≠ boolGroup b := by
    rw [hb]
    intro he
    have hb' : !b = b := by simpa using congrArg groupBool he
    cases b <;> simp_all
  exact r.constant_thickness_exponential a (boolGroup b) hr good bad hg hn

end P10
