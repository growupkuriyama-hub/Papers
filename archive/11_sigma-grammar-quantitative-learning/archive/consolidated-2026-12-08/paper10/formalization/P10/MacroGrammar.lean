import P10.Filter
import P10.Role
import Mathlib.Data.Fintype.Sum

namespace P10

inductive Template (S : Signature.{0}) (X : Type) : Type
  | var : X → Template S X
  | node (f : S.Symbol) (children : Fin (S.arity f) → Template S X) : Template S X

inductive Template.Matches {S : Signature.{0}} {X : Type} (L : X → Term S → Prop) :
    Template S X → Term S → Prop
  | var {x t} : L x t → Matches L (.var x) t
  | node {f ps ts} : (∀ i, Matches L (ps i) (ts i)) →
      Matches L (.node f ps) (.node f ts)

theorem Template.matches_var_iff {S : Signature.{0}} {X : Type}
    {L : X → Term S → Prop} {x : X} {t : Term S} :
    Template.Matches L (.var x) t ↔ L x t := by
  constructor
  · intro h; cases h with | var h => exact h
  · exact .var

structure MacroGrammar (S : Signature.{0}) (X : Type) where
  initial : X → Prop
  templates : X → (f : S.Symbol) → (Fin (S.arity f) → Template S X) → Prop
  aux : Finset (Template S X)

abbrev MacroGrammar.State {S : Signature.{0}} {X : Type} (m : MacroGrammar S X) :=
  X ⊕ ↥m.aux

def MacroGrammar.decode {S : Signature.{0}} {X : Type} (m : MacroGrammar S X) :
    m.State → Template S X
  | .inl x => .var x
  | .inr p => p.val

def MacroGrammar.roots {S : Signature.{0}} {X : Type} (m : MacroGrammar S X) :
    m.State → (f : S.Symbol) → (Fin (S.arity f) → Template S X) → Prop
  | .inl x => m.templates x
  | .inr p => fun f ps => p.val = .node f ps

def MacroGrammar.compile {S : Signature.{0}} {X : Type} (m : MacroGrammar S X) :
    RTG S m.State where
  start q := match q with
    | .inl x => m.initial x
    | .inr _ => False
  rule q f cs := m.roots q f (fun i => m.decode (cs i))

def MacroGrammar.Closed {S : Signature.{0}} {X : Type} (m : MacroGrammar S X) : Prop :=
  ∀ q f ps, m.roots q f ps → ∀ i, ∃ s, m.decode s = ps i

def MacroGrammar.Equations {S : Signature.{0}} {X : Type} (m : MacroGrammar S X)
    (L : X → Term S → Prop) : Prop :=
  ∀ x t, L x t ↔ ∃ f ps, m.templates x f ps ∧ Template.Matches L (.node f ps) t

theorem MacroGrammar.matches_eq_roots {S : Signature.{0}} {X : Type}
    (m : MacroGrammar S X) {L : X → Term S → Prop} (he : m.Equations L)
    (haux : ∀ p ∈ m.aux, ∃ f ps, p = Template.node f ps)
    (q : m.State) (t : Term S) :
    Template.Matches L (m.decode q) t ↔
    ∃ f ps, m.roots q f ps ∧ Template.Matches L (.node f ps) t := by
  cases q with
  | inl x => exact Template.matches_var_iff.trans (he x t)
  | inr p =>
    obtain ⟨f,ps,hp⟩ := haux _ p.property
    constructor
    · intro hm
      exact ⟨f,ps,hp,hp ▸ hm⟩
    · rintro ⟨f',ps',he',hm⟩
      change Template.Matches L p.val t
      exact he'.symm ▸ hm

theorem MacroGrammar.compile_sound {S : Signature.{0}} {X : Type}
    (m : MacroGrammar S X) {L : X → Term S → Prop} (he : m.Equations L)
    (haux : ∀ p ∈ m.aux, ∃ f ps, p = Template.node f ps)
    {q : m.State} {t : Term S} (hd : m.compile.Derives q t) :
    Template.Matches L (m.decode q) t := by
  induction hd with
  | @node q f qs cs hr hc ih =>
    apply (m.matches_eq_roots he haux q _).mpr
    exact ⟨f,_,hr,.node ih⟩

theorem Template.matches_node_inv {S : Signature.{0}} {X : Type}
    {L : X → Term S → Prop} {f g : S.Symbol}
    {ps : Fin (S.arity f) → Template S X} {ts : Fin (S.arity g) → Term S}
    (h : Template.Matches L (.node f ps) (.node g ts)) :
    ∃ e : f = g, ∀ i : Fin (S.arity f),
      Template.Matches L (ps i) (ts (e ▸ i)) := by
  cases h with
  | node hc => exact ⟨rfl,hc⟩

theorem MacroGrammar.compile_complete {S : Signature.{0}} {X : Type}
    (m : MacroGrammar S X) {L : X → Term S → Prop} (he : m.Equations L)
    (haux : ∀ p ∈ m.aux, ∃ f ps, p = Template.node f ps)
    (hcl : m.Closed) (t : Term S) :
    ∀ q, Template.Matches L (m.decode q) t → m.compile.Derives q t := by
  induction t with
  | node f cs ih =>
    intro q hm
    obtain ⟨s,ps,hr,hh⟩ := (m.matches_eq_roots he haux q _).mp hm
    obtain ⟨e,hc⟩ := Template.matches_node_inv hh
    subst s
    classical
    choose qi hqi using hcl q f ps hr
    refine RTG.Derives.node ?_ (fun i => ih i (qi i) (hqi i ▸ hc i))
    change m.roots q f (fun i => m.decode (qi i))
    simpa only [hqi] using hr

theorem MacroGrammar.compile_initial_language {S : Signature.{0}} {X : Type}
    [Fintype X] (m : MacroGrammar S X) {L : X → Term S → Prop} (he : m.Equations L)
    (haux : ∀ p ∈ m.aux, ∃ f ps, p = Template.node f ps)
    (hcl : m.Closed) :
    m.compile.lang = fun t => ∃ x, m.initial x ∧ L x t := by
  funext t
  apply propext
  constructor
  · rintro ⟨q,hq,hd⟩
    cases q with
    | inl x => exact ⟨x,hq,Template.matches_var_iff.mp (m.compile_sound he haux hd)⟩
    | inr p => exact False.elim hq
  · rintro ⟨x,hx,hl⟩
    exact ⟨.inl x,hx,m.compile_complete he haux hcl t (.inl x) (.var hl)⟩

theorem MacroGrammar.compile_regular {S : Signature.{0}} {X : Type}
    [Fintype X] (m : MacroGrammar S X) {L : X → Term S → Prop} (he : m.Equations L)
    (haux : ∀ p ∈ m.aux, ∃ f ps, p = Template.node f ps)
    (hcl : m.Closed) :
    Regular (fun t => ∃ x, m.initial x ∧ L x t) :=
  ⟨m.State,inferInstance,m.compile,m.compile_initial_language he haux hcl⟩

theorem MacroGrammar.decode_injective {S : Signature.{0}} {X : Type}
    (m : MacroGrammar S X)
    (haux : ∀ p ∈ m.aux, ∃ f ps, p = Template.node f ps) :
    Function.Injective m.decode := by
  intro q q' h
  cases q with
  | inl x =>
    cases q' with
    | inl y =>
      change Template.var x = Template.var y at h
      cases h
      rfl
    | inr p =>
      obtain ⟨f,ps,hp⟩ := haux _ p.property
      change Template.var x = p.val at h
      rw [hp] at h
      cases h
  | inr p =>
    cases q' with
    | inl x =>
      obtain ⟨f,ps,hp⟩ := haux _ p.property
      change p.val = Template.var x at h
      rw [hp] at h
      cases h
    | inr p' =>
      exact congrArg Sum.inr (Subtype.ext h)

theorem MacroGrammar.compile_deterministic {S : Signature.{0}} {X : Type}
    (m : MacroGrammar S X)
    (hsep : ∀ q q' f ps, m.roots q f ps → m.roots q' f ps → q = q') :
    m.compile.Deterministic := by
  intro q q' f qs h h'
  exact hsep q q' f (fun i => m.decode (qs i)) h h'

theorem MacroGrammar.compile_resetFree {S : Signature.{0}} {X : Type}
    (m : MacroGrammar S X)
    (haux : ∀ p ∈ m.aux, ∃ f ps, p = Template.node f ps)
    (hsep : ∀ q f (ps ps' : Fin (S.arity f) → Template S X) j,
      m.roots q f ps → m.roots q f ps' →
      (∀ i, i ≠ j → ps i = ps' i) → ps j = ps' j) :
    m.compile.ResetFree := by
  intro q f qs qs' j hr hr' hh
  apply m.decode_injective haux
  exact hsep q f (fun i => m.decode (qs i)) (fun i => m.decode (qs' i)) j
    hr hr' (fun i hi => congrArg m.decode (hh i hi))

end P10
