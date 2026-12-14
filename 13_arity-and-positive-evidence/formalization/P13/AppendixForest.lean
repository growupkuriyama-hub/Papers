import P13.AppendixHeavyBound

/-! Data-bearing derivation forests for nullable CFGs. Under joint
(length, node count) minimality, a proper descendant with the same
nonterminal and yield type can never occur. -/
namespace P13.AppendixForest

open P11.FixedTyping P13.AppendixHeavy
variable {A N S : Type*} [Semigroup S]
variable {G : GeneralCFG N A}

inductive Forest (G : GeneralCFG N A) : List (A ⊕ N) → Type _
  | nil : Forest G []
  | letter (a : A) {ss : List (A ⊕ N)} : Forest G ss → Forest G (.inl a::ss)
  | step {X rhs ss} : (X,rhs)∈G.rules → Forest G rhs → Forest G ss → Forest G (.inr X::ss)

namespace Forest

def yield : {ss : List (A ⊕ N)} → Forest G ss → List A
  | _, .nil => []
  | _, .letter a f => a::f.yield
  | _, .step _ f t => f.yield++t.yield

def nodes : {ss : List (A ⊕ N)} → Forest G ss → ℕ
  | _, .nil => 0
  | _, .letter _ f => f.nodes
  | _, .step _ f t => f.nodes+t.nodes+1

theorem parse {ss} (f : Forest G ss) : G.Parse ss f.yield := by
  induction f with
  | nil => exact .nil
  | letter a _ ih => exact .letter ih
  | step hr _ _ ihL ihR => exact .step hr ihL ihR

theorem exists_of_parse {ss : List (A ⊕ N)} {w : List A} (p : G.Parse ss w) :
    ∃ f : Forest G ss,f.yield=w := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | letter _ ih =>
    obtain ⟨f,rfl⟩ := ih
    exact ⟨.letter _ f,rfl⟩
  | step hr _ _ ihL ihR =>
    obtain ⟨f,rfl⟩ := ihL
    obtain ⟨g,rfl⟩ := ihR
    exact ⟨.step hr f g,rfl⟩

def append {ss ts : List (A ⊕ N)} (f : Forest G ss) (g : Forest G ts) : Forest G (ss++ts) :=
  match f with
  | .nil => g
  | .letter a t => .letter a (t.append g)
  | .step hr h t => .step hr h (t.append g)

@[simp] theorem append_yield {ss ts : List (A ⊕ N)} (f : Forest G ss) (g : Forest G ts) :
    (f.append g).yield=f.yield++g.yield := by
  induction f with
  | nil => rfl
  | letter a t ih => simp [append,yield,ih]
  | step hr h t ihL ihR => simp [append,yield,ihR,List.append_assoc]

@[simp] theorem append_nodes {ss ts : List (A ⊕ N)} (f : Forest G ss) (g : Forest G ts) :
    (f.append g).nodes=f.nodes+g.nodes := by
  induction f with
  | nil => exact (Nat.zero_add _).symm
  | letter a t ih => exact ih
  | step hr h t ihL ihR =>
    change h.nodes+(t.append g).nodes+1=h.nodes+t.nodes+1+g.nodes
    rw [ihR]
    omega

def Optimal (s : PosWord A →ₙ* S) {ss} (f : Forest G ss) : Prop :=
  ∀ g : Forest G ss,val s g.yield=val s f.yield →
    f.yield.length ≤ g.yield.length ∧ (g.yield.length=f.yield.length → f.nodes ≤ g.nodes)

theorem exists_optimal (s : PosWord A →ₙ* S) {ss} (f : Forest G ss) :
    ∃ g : Forest G ss,val s g.yield=val s f.yield ∧ g.Optimal s := by
  classical
  let P (n : ℕ) := ∃ g : Forest G ss,g.yield.length=n ∧ val s g.yield=val s f.yield
  have hp : ∃ n,P n := ⟨f.yield.length,f,rfl,rfl⟩
  let Q (m : ℕ) := ∃ g : Forest G ss,g.yield.length=Nat.find hp ∧ val s g.yield=val s f.yield ∧ g.nodes=m
  obtain ⟨q,hL,hV⟩ := Nat.find_spec hp
  have hq : ∃ m,Q m := ⟨q.nodes,q,hL,hV,rfl⟩
  obtain ⟨r,hrL,hrV,hrN⟩ := Nat.find_spec hq
  refine ⟨r,hrV,fun w hw => ⟨?_,?_⟩⟩
  · rw [hrL]
    exact Nat.find_min' hp ⟨w,rfl,hw.trans hrV⟩
  · intro hl
    rw [hrN]
    exact Nat.find_min' hq ⟨w,hl.trans hrL,hw.trans hrV,rfl⟩

theorem opt_tail_letter (s : PosWord A →ₙ* S) {ss} (a : A) {f : Forest G ss}
    (h : (.letter a f : Forest G (.inl a::ss)).Optimal s) : f.Optimal s := by
  intro g hg
  have hc : val s (Forest.letter a g).yield=val s (Forest.letter a f).yield := by
    change val s ([a]++g.yield)=val s ([a]++f.yield)
    rw [val_append,val_append,hg]
  obtain ⟨hL,hN⟩ := h (.letter a g) hc
  change (a::f.yield).length≤(a::g.yield).length at hL
  refine ⟨by simpa using hL,fun he => hN (by simpa [yield] using he)⟩

theorem opt_body (s : PosWord A →ₙ* S) {X rhs ss}
    (hr : (X,rhs)∈G.rules) {f : Forest G rhs} {t : Forest G ss}
    (h : (.step hr f t : Forest G (.inr X::ss)).Optimal s) : f.Optimal s := by
  intro g hg
  have hc : val s (Forest.step hr g t).yield=val s (Forest.step hr f t).yield := by
    simp only [yield,val_append,hg]
  obtain ⟨hL,hN⟩ := h (.step hr g t) hc
  simp only [yield,List.length_append] at hL
  have hLen : f.yield.length≤g.yield.length := by omega
  refine ⟨hLen,fun he => ?_⟩
  have hNodes := hN (by simp [yield,he])
  change f.nodes+t.nodes+1≤g.nodes+t.nodes+1 at hNodes
  omega

theorem opt_tail (s : PosWord A →ₙ* S) {X rhs ss}
    (hr : (X,rhs)∈G.rules) {f : Forest G rhs} {t : Forest G ss}
    (h : (.step hr f t : Forest G (.inr X::ss)).Optimal s) : t.Optimal s := by
  intro g hg
  have hc : val s (Forest.step hr f g).yield=val s (Forest.step hr f t).yield := by
    simp only [yield,val_append,hg]
  obtain ⟨hL,hN⟩ := h (.step hr f g) hc
  simp only [yield,List.length_append] at hL
  have hLen : t.yield.length≤g.yield.length := by omega
  refine ⟨hLen,fun he => ?_⟩
  have hNodes := hN (by simp [yield,he])
  change f.nodes+t.nodes+1≤f.nodes+g.nodes+1 at hNodes
  omega

noncomputable def allLabels (s : PosWord A →ₙ* S) : {ss : List (A ⊕ N)} → Forest G ss → List (N × WithOne S)
  | _, .nil => []
  | _, .letter _ f => allLabels s f
  | _, .step (X:=X) _ f t => (X,val s f.yield)::(allLabels s f++allLabels s t)

theorem label_descendant (s : PosWord A →ₙ* S) {ss} (f : Forest G ss) {X : N} {m : WithOne S}
    (h : (X,m)∈f.allLabels s) :
    ∃ a : Forest G [.inr X],val s a.yield=m ∧ a.yield.length≤f.yield.length ∧ a.nodes≤f.nodes := by
  induction f with
  | nil => simp [allLabels] at h
  | letter a t ih =>
    obtain ⟨r,hr,hl,hn⟩ := ih h
    exact ⟨r,hr,hl.trans (Nat.le_succ _),hn⟩
  | @step Y rhs ss hr b t ihL ihR =>
    simp only [allLabels,List.mem_cons,List.mem_append] at h
    rcases h with hEq|(hL|hR)
    · have hYX : Y=X := congrArg Prod.fst hEq.symm
      subst Y
      have hm : val s b.yield=m := congrArg Prod.snd hEq.symm
      refine ⟨.step hr b .nil,by simpa [yield] using hm,?_,?_⟩
      · simp [yield,List.length_append]
      · simp [nodes]
    · obtain ⟨f,hF,hL,hN⟩ := ihL hL
      refine ⟨f,hF,?_,?_⟩
      · rw [yield,List.length_append]; omega
      · rw [nodes]; omega
    · obtain ⟨f,hF,hL,hN⟩ := ihR hR
      refine ⟨f,hF,?_,?_⟩
      · rw [yield,List.length_append]; omega
      · rw [nodes]; omega

theorem fresh_below (s : PosWord A →ₙ* S) {X rhs ss}
    (hr : (X,rhs)∈G.rules) {f : Forest G rhs} {t : Forest G ss}
    (h : (.step hr f t : Forest G (.inr X::ss)).Optimal s) :
    (X,val s f.yield)∉f.allLabels s := by
  intro hm
  obtain ⟨a,ha,hL,hN⟩ := label_descendant s f hm
  have hSame : val s (a.append t).yield=val s (Forest.step hr f t).yield := by
    simp only [append_yield,yield,val_append,ha]
  obtain ⟨hLen,hNodes⟩ := h (a.append t) hSame
  simp only [yield,append_yield,List.length_append] at hLen hNodes
  have he : a.yield.length=f.yield.length := by omega
  have hn := hNodes (by rw [he])
  simp only [nodes,append_nodes] at hn
  omega

end Forest
end P13.AppendixForest
