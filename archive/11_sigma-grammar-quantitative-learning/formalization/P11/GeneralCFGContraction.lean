import P11.GeneralCFG
import Mathlib.Data.Nat.Find

/-! Typed contraction in arbitrary CFG derivations, including empty,
unit and terminal-bearing right-hand sides. Repeat detection is on each
branch, never across siblings. -/
namespace P11.FixedTyping.GeneralCFG

open FreeMonoid
variable {N A M : Type*} [Monoid M]
variable {G : GeneralCFG N A}

/-- Explicit derivation forests needed for secondary minimization by
node count. Each step holds the right-hand-side forest and its siblings
separately. An empty list is an empty forest, not a nonterminal node. -/
inductive Forest (G : GeneralCFG N A) : List (A ⊕ N) → Type _
  | nil : Forest G []
  | letter {a rs} : Forest G rs → Forest G (.inl a :: rs)
  | step {X rhs rs} : (X,rhs) ∈ G.rules →
      Forest G rhs → Forest G rs → Forest G (.inr X :: rs)

namespace Forest

def yield : {l : List (A ⊕ N)} → Forest G l → List A
  | _, .nil => []
  | _, .letter (a := a) rs => a :: rs.yield
  | _, .step _ p rs => p.yield ++ rs.yield

def nodes : {l : List (A ⊕ N)} → Forest G l → ℕ
  | _, .nil => 0
  | _, .letter rs => rs.nodes+1
  | _, .step _ p rs => p.nodes+rs.nodes+1

variable {l : List (A ⊕ N)}

theorem toParse (p : Forest G l) : G.Parse l p.yield := by
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter ih
  | step h _ _ ih iq => exact .step h ih iq

theorem exists_of_parse {u : List A} (p : G.Parse l u) : ∃ t : Forest G l, t.yield = u := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | letter _ ih =>
    obtain ⟨p,rfl⟩ := ih
    exact ⟨.letter p,rfl⟩
  | step h _ _ ih iq =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨q,rfl⟩ := iq
    exact ⟨.step h p q,rfl⟩

def append {r : List (A ⊕ N)} :
    {l : List (A ⊕ N)} → Forest G l → Forest G r → Forest G (l ++ r)
  | _, .nil, q => q
  | _, .letter p, q => .letter (append p q)
  | _, .step h p rs, q => .step h p (append rs q)

theorem append_yield {r : List (A ⊕ N)} (p : Forest G l) (q : Forest G r) :
    (p.append q).yield = p.yield ++ q.yield := by
  induction p with
  | nil => rfl
  | letter _ ih => simp [append,yield,ih]
  | step _ _ _ _ ih => simp [append,yield,ih,List.append_assoc]

theorem append_nodes {r : List (A ⊕ N)} (p : Forest G l) (q : Forest G r) :
    (p.append q).nodes = p.nodes + q.nodes := by
  induction p with
  | nil => simp [append,nodes]
  | letter _ ih => simp [append,nodes,ih]; omega
  | step _ _ _ _ ih => simp [append,nodes,ih]; omega

variable (s : FreeMonoid A →* M)

/-- All nonterminal occurrences of the forest, used only to detect
a strict descendant of the current nonterminal. -/
def keys : {l : List (A ⊕ N)} → Forest G l → List (N × M)
  | _, .nil => []
  | _, .letter rs => keys rs
  | _, .step (X := X) _ p rs => (X,s (ofList p.yield)) :: (keys p ++ keys rs)

/-- Two equal keys on the same path are forbidden; equal keys in distinct
siblings are unrestricted. Each check is against the child forest alone. -/
def NoRepeatedKey : {l : List (A ⊕ N)} → Forest G l → Prop
  | _, .nil => True
  | _, .letter rs => NoRepeatedKey rs
  | _, .step (X := X) _ p rs => (X,s (ofList p.yield)) ∉ p.keys s ∧
      NoRepeatedKey p ∧ NoRepeatedKey rs

private theorem keyWitness (p : Forest G l) {k : N × M} (hk : k ∈ p.keys s) :
    ∃ q : Forest G [.inr k.1], s (ofList q.yield) = k.2 ∧
      q.yield.length ≤ p.yield.length ∧ q.nodes ≤ p.nodes := by
  induction p with
  | nil => simp [keys] at hk
  | letter p ih =>
    obtain ⟨q,hq,hl,hn⟩ := ih hk
    exact ⟨q,hq,hl.trans (Nat.le_succ _),hn.trans (Nat.le_succ _)⟩
  | @step X rhs rs h p t ihp iht =>
    rcases List.mem_cons.mp hk with he | he
    · subst k
      exact ⟨.step h p .nil,by simp [yield],by simp [yield],by simp [nodes]⟩
    · rcases List.mem_append.mp he with hp | ht
      · obtain ⟨q,hq,hl,hn⟩ := ihp hp
        refine ⟨q,hq,?_,?_⟩ <;> simp only [yield,List.length_append,nodes] <;> omega
      · obtain ⟨q,hq,hl,hn⟩ := iht ht
        refine ⟨q,hq,?_,?_⟩ <;> simp only [yield,List.length_append,nodes] <;> omega

private theorem replace_of_repeat (p : Forest G l) (h : ¬ p.NoRepeatedKey s) :
    ∃ q : Forest G l, s (ofList q.yield) = s (ofList p.yield) ∧
      q.yield.length ≤ p.yield.length ∧ q.nodes < p.nodes := by
  classical
  induction p with
  | nil => exact (h trivial).elim
  | letter p ih =>
    obtain ⟨q,he,hl,hn⟩ := ih h
    refine ⟨.letter q, ?_, Nat.succ_le_succ hl, Nat.succ_lt_succ hn⟩
    simp only [yield,ofList_cons,map_mul,he]
  | @step X rhs rs hr p t ihp iht =>
    simp only [NoRepeatedKey,not_and_or,not_not] at h
    rcases h with hh | hp | ht
    · obtain ⟨q,he,hl,hn⟩ := p.keyWitness s hh
      refine ⟨q.append t, ?_, ?_, ?_⟩
      · simp only [append_yield,yield,ofList_append,map_mul,he]
      · simp only [append_yield,yield,List.length_append]
        omega
      · simp only [append_nodes,nodes]
        omega
    · obtain ⟨q,he,hl,hn⟩ := ihp hp
      exact ⟨.step hr q t, by simp only [yield,ofList_append,map_mul,he],
        by simp only [yield,List.length_append]; omega, by simp only [nodes]; omega⟩
    · obtain ⟨q,he,hl,hn⟩ := iht ht
      exact ⟨.step hr p q, by simp only [yield,ofList_append,map_mul,he],
        by simp only [yield,List.length_append]; omega, by simp only [nodes]; omega⟩

structure LexBest (P : Set M) (p : Forest G l) : Prop where
  admissible : s (ofList p.yield) ∈ P
  shortest : ∀ q : Forest G l, s (ofList q.yield) ∈ P → p.yield.length ≤ q.yield.length
  fewest : ∀ q : Forest G l, s (ofList q.yield) ∈ P →
    q.yield.length = p.yield.length → p.nodes ≤ q.nodes

/-- Every lexicographic minimizer, not just some shortest derivation,
satisfies the path condition in Lemma 2.5. -/
theorem LexBest.noRepeatedKey {P : Set M} {p : Forest G l} (hp : LexBest s P p) :
    p.NoRepeatedKey s := by
  by_contra h
  obtain ⟨q,he,hl,hn⟩ := p.replace_of_repeat s h
  have hP : s (ofList q.yield) ∈ P := he.symm ▸ hp.admissible
  exact (Nat.not_le_of_lt hn) (hp.fewest q hP (le_antisymm hl (hp.shortest q hP)))

theorem exists_lexBest (P : Set M) (h : ∃ p : Forest G l, s (ofList p.yield) ∈ P) :
    ∃ p : Forest G l, LexBest s P p ∧ p.NoRepeatedKey s := by
  classical
  have hl : ∃ n, ∃ p : Forest G l, s (ofList p.yield) ∈ P ∧ p.yield.length = n :=
    let ⟨p,hp⟩ := h; ⟨p.yield.length,p,hp,rfl⟩
  have hd : ∃ d, ∃ p : Forest G l, s (ofList p.yield) ∈ P ∧
      p.yield.length = Nat.find hl ∧ p.nodes = d :=
    let ⟨p,hp,he⟩ := Nat.find_spec hl; ⟨p.nodes,p,hp,he,rfl⟩
  obtain ⟨p,hp,he,hn⟩ := Nat.find_spec hd
  have hbest : LexBest s P p :=
    ⟨hp, fun q hq => he.trans_le (Nat.find_min' hl ⟨q,hq,rfl⟩),
      fun q hq hq' => hn.trans_le (Nat.find_min' hd ⟨q,hq,hq'.trans he,rfl⟩)⟩
  exact ⟨p,hbest,hbest.noRepeatedKey s⟩

/-- Contraction at a given nonterminal, with the existence hypothesis
expressed in the original (unannotated) CFG parser. -/
theorem contract_at (X : N) (P : Set M)
    (h : ∃ w, G.Parse [.inr X] w ∧ s (ofList w) ∈ P) :
    ∃ p : Forest G [.inr X], LexBest s P p ∧ p.NoRepeatedKey s := by
  obtain ⟨w,hw,ht⟩ := h
  obtain ⟨p,rfl⟩ := exists_of_parse hw
  exact exists_lexBest s P ⟨p,ht⟩

end Forest
end P11.FixedTyping.GeneralCFG
