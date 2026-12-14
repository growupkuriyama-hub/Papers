import P13.MCFGLocalDecision
import P13.MCFGDecidableSyntax
import P13.MCFGParikhShadow

/-! Materialize the finite annotation product, preserving the
exact annotated derivation tree and its spelled tuple. -/
namespace P13.MCFG.Materialized
open P11.FixedTyping P13.Lower P13.MCFG.FanOne

variable {A N Q : Type*} (G : Grammar A N) (edge : Q→A→Q→Prop)

def fan (X : Label G Q) : ℕ := G.fan X.1

def production {X : N} (outer : Fin (G.fan X)→Q×Q) (r : Shape A N G.fan X)
    (jump : Var (fun i => G.fan (r.child i))→Q×Q) : Shape A (Label G Q) (fan G) ⟨X,outer⟩ :=
  ⟨r.rank,(fun i => ⟨r.child i,fun j => jump ⟨i,j⟩⟩),r.template⟩

def Valid {X : N} (outer : Fin (G.fan X)→Q×Q) (r : Shape A N G.fan X)
    (jump : Var (fun i => G.fan (r.child i))→Q×Q) : Prop :=
  ∀ i,LocalRun edge jump (outer i).1 (r.template.body i) (outer i).2

def grammar : Grammar A (Label G Q) where
  fan := fan G
  fan_pos := fun X => G.fan_pos X.1
  rules X := {s | ∃ r∈G.rules X.1, ∃ jump, Valid G edge X.2 r jump ∧ production G X.2 r jump=s}

theorem legal {X : N} (outer : Fin (G.fan X)→Q×Q) (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (jump : Var (fun i => G.fan (r.child i))→Q×Q) (hJ : Valid G edge outer r jump) :
    production G outer r jump ∈ (grammar G edge).rules ⟨X,outer⟩ := ⟨r,hr,jump,hJ,rfl⟩

theorem encode_tree {ℓ : Label G Q} (t : ATree G edge ℓ) :
    ∃ u : Tree (grammar G edge) ℓ, u.eval=t.eval := by
  induction t with
  | @node X outer r hr jump rows kids ih =>
    choose ts hTs using ih
    refine ⟨.node (production G outer r jump) (legal G edge outer r hr jump rows) ts,?_⟩
    change r.template.eval (fun i => (ts i).eval)=r.template.eval (fun i => (kids i).eval)
    exact congrArg (fun xs => r.template.eval xs) (funext (fun i : Fin r.rank => hTs i))

theorem decode_tree {ℓ : Label G Q} (t : Tree (grammar G edge) ℓ) :
    ∃ u : ATree G edge ℓ, u.eval=t.eval := by
  induction t with
  | @node X s hrs kids ih =>
    change ∃ r∈G.rules X.1, ∃ jump, Valid G edge X.2 r jump ∧ production G X.2 r jump=s at hrs
    obtain ⟨r,hr,jump,rows,hS⟩ := hrs
    subst s
    rcases X with ⟨X,outer⟩
    choose ts hTs using ih
    refine ⟨.node r hr jump rows ts,?_⟩
    change r.template.eval (fun i => (ts i).eval)=r.template.eval (fun i => (kids i).eval)
    exact congrArg (fun xs => r.template.eval xs) (funext (fun i : Fin r.rank => hTs i))

variable [DecidableEq A] [DecidableEq N] [DecidableEq Q] [Fintype Q]
variable [∀ p a q, Decidable (edge p a q)]

instance checkValid {X : N} (outer : Fin (G.fan X)→Q×Q) (r : Shape A N G.fan X)
    (jump : Var (fun i => G.fan (r.child i))→Q×Q) :
    Decidable (Valid G edge outer r jump) := by unfold Valid; infer_instance

variable (H : CountedMCFG A N)

abbrev Ends (r : RuleId H.grammar) :=
  (Fin (H.grammar.fan r.1)→Q×Q) × (Var (fun i => H.grammar.fan (r.2.child i)) → Q×Q)

def tableOne (r : RuleId H.grammar) : Finset (RuleId (grammar H.grammar edge)) :=
  ((Finset.univ : Finset (Ends H r)).filter (fun z => Valid H.grammar edge z.1 r.2 z.2)).image
    (fun z => ⟨⟨r.1,z.1⟩,production H.grammar z.1 r.2 z.2⟩)

def table : Finset (RuleId (grammar H.grammar edge)) := H.ruleTable.biUnion (tableOne edge H)

theorem table_exact (p : RuleId (grammar H.grammar edge)) :
    p∈table edge H ↔ p.2∈(grammar H.grammar edge).rules p.1 := by
  constructor
  · intro h
    obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨outer,jump⟩,hV,rfl⟩ := Finset.mem_image.mp h
    exact legal H.grammar edge outer r.2 ((H.exactRules r).mp hr) jump (Finset.mem_filter.mp hV).2
  · rcases p with ⟨⟨X,outer⟩,s⟩
    intro h
    change s ∈ (grammar H.grammar edge).rules ⟨X,outer⟩ at h
    obtain ⟨r,hr,jump,hV,hs⟩ := h
    change production H.grammar outer r jump=s at hs
    rw [←hs]
    apply Finset.mem_biUnion.mpr
    let old : RuleId H.grammar := ⟨X,r⟩
    refine ⟨old,(H.exactRules old).mpr hr,Finset.mem_image.mpr ?_⟩
    exact ⟨(outer,jump),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV⟩,rfl⟩

def counted (outer : Fin (H.grammar.fan H.start)→Q×Q) : CountedMCFG A (Label H.grammar Q) where
  grammar := grammar H.grammar edge
  start := ⟨H.start,outer⟩
  rootFan := H.rootFan
  ruleTable := table edge H
  exactRules := table_exact edge H

end P13.MCFG.Materialized
