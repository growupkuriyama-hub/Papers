import P13.IndependentGoodMCFGLowerBound

/-! Project the only output row of an arbitrary positive fan-out-one
MCFG rule to a CFG rule. Projection forgets variable indices; the
right-to-left simulation restores them from the original rule. -/
namespace P13.MCFG.FanOneProjection
open P11.FixedTyping P13.Lower P13.OriginalThickness FreeMonoid MCFG.FanOne

variable {A N : Type*} (G : CountedMCFG A N)

abbrev H := G.grammar

def slot (hFan : ∀ X, G.grammar.fan X=1) (X : N) : Fin (G.grammar.fan X) :=
  ⟨0,by rw [hFan]; decide⟩

theorem slot_eq (hFan : ∀ X, G.grammar.fan X=1) (X : N)
    (i : Fin (G.grammar.fan X)) : i=slot G hFan X := by
  apply Fin.ext
  have hi : i.val < 1 := (hFan X) ▸ (show i.val < G.grammar.fan X from i.isLt)
  change i.val=0
  omega

def proj {X : N} (r : Shape A N G.grammar.fan X) :
    Symbol A (fun i => G.grammar.fan (r.child i)) → A⊕N
  | .inl a => .inl a
  | .inr v => .inr (r.child v.1)

def row (hFan : ∀ X, G.grammar.fan X=1) {X : N} (r : Shape A N G.grammar.fan X) :=
  r.template.body (slot G hFan X)

theorem flatten_eq_row (hFan : ∀ X, G.grammar.fan X=1) {X : N}
    (r : Shape A N G.grammar.fan X) :
    (List.ofFn r.template.body).flatten=row G hFan r := by
  have h : List.ofFn r.template.body = [row G hFan r] := by
    apply List.ext_getElem
    · simp [hFan]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_singleton]
      exact congrArg r.template.body (slot_eq G hFan X _)
  simp [h]

theorem allVars_nodup (hFan : ∀ X, G.grammar.fan X=1) {X : N}
    (r : Shape A N G.grammar.fan X) :
    (enumerate (fun i => G.grammar.fan (r.child i))).Nodup := by
  have hEach (i : Fin r.rank) :
      (List.ofFn fun j : Fin (G.grammar.fan (r.child i)) => (⟨i,j⟩ : Var _)) =
        [ (⟨i,slot G hFan (r.child i)⟩ : Var (fun j : Fin r.rank => G.grammar.fan (r.child j))) ] := by
    apply List.ext_getElem
    · simp [hFan]
    · intro j h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_singleton]
      exact congrArg (Sigma.mk i) (slot_eq G hFan _ _)
  have he :
      List.ofFn (fun i : Fin r.rank =>
        List.ofFn fun j : Fin (G.grammar.fan (r.child i)) => (⟨i,j⟩ : Var _)) =
      List.ofFn (fun i : Fin r.rank => [ (⟨i,slot G hFan (r.child i)⟩ : Var _) ]) :=
    congrArg List.ofFn (funext hEach)
  have flat (l : List (Var (fun i : Fin r.rank => G.grammar.fan (r.child i)))) :
      (l.map (·::[])).flatten=l := by
    induction l with
    | nil => rfl
    | cons v l ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]
  unfold enumerate
  let f (i : Fin r.rank) : Var (fun j => G.grammar.fan (r.child j)) := ⟨i,slot G hFan (r.child i)⟩
  have hf : List.ofFn (fun i => [f i])=(List.ofFn f).map (·::[]) :=
    (List.map_ofFn (g:=(·::[])) (f:=f)).symm
  rw [he]
  change (List.ofFn (fun i => [f i])).flatten.Nodup
  rw [hf,flat,List.nodup_ofFn]
  exact fun _ _ h => congrArg Sigma.fst h

theorem row_nodup (hFan : ∀ X, G.grammar.fan X=1) {X : N}
    (r : Shape A N G.grammar.fan X) : (readVars (row G hFan r)).Nodup := by
  have hp := r.template.linear
  rw [flatten_eq_row G hFan] at hp
  exact hp.nodup_iff.mpr (allVars_nodup G hFan r)

theorem row_mem (hFan : ∀ X, G.grammar.fan X=1) {X : N}
    (r : Shape A N G.grammar.fan X) (v : Var (fun i => G.grammar.fan (r.child i))) :
    v∈readVars (row G hFan r) := by
  have hp := r.template.linear
  rw [flatten_eq_row G hFan] at hp
  apply hp.mem_iff.mpr
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨v.1,rfl⟩,List.mem_ofFn.mpr ⟨v.2,rfl⟩⟩

def rhs (hFan : ∀ X, G.grammar.fan X=1) (r : RuleId G.grammar) : List (A⊕N) :=
  (row G hFan r.2).map (proj G r.2)

noncomputable def cfg (hFan : ∀ X, G.grammar.fan X=1) : GeneralCFG N A := by
  classical
  exact ⟨{G.start},G.ruleTable.image (fun r => (r.1,rhs G hFan r))⟩

theorem cfg_rule (hFan : ∀ X, G.grammar.fan X=1) {X : N}
    (r : Shape A N G.grammar.fan X) (hr : r∈G.grammar.rules X) :
    (X,rhs G hFan ⟨X,r⟩)∈(cfg G hFan).rules := by
  classical
  exact Finset.mem_image.mpr ⟨⟨X,r⟩,(G.exactRules _).mpr hr,rfl⟩

theorem cfg_open (hFan : ∀ X, G.grammar.fan X=1) (p : N × List (A⊕N))
    (hp : p∈(cfg G hFan).rules) :
    ∃ r : Shape A N G.grammar.fan p.1, r∈G.grammar.rules p.1 ∧ rhs G hFan ⟨p.1,r⟩=p.2 := by
  classical
  obtain ⟨⟨X,r⟩,hR,he⟩ := Finset.mem_image.mp hp
  change (X,rhs G hFan ⟨X,r⟩)=p at he
  subst p
  exact ⟨r,(G.exactRules ⟨X,r⟩).mp hR,rfl⟩

theorem cfg_positive (hFan : ∀ X, G.grammar.fan X=1) : PositiveRules (cfg G hFan) := by
  intro p hp
  obtain ⟨r,_,hr⟩ := cfg_open G hFan p hp
  rw [←hr]
  intro h
  exact r.template.positive _ (List.map_eq_nil_iff.mp h)

end P13.MCFG.FanOneProjection
