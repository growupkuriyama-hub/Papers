import P13.MCFGDecoratedGrammar
import P13.IndependentGoodMCFGLowerBound
import Mathlib.Data.Fintype.Pi

/-! Finite syntax enumeration for independently decorated
terminals. Variables are preserved in the same order and never
receive a choice of decoration. -/
namespace P13.MCFG.ErasedPath
open P11.FixedTyping P13.Lower P13.MCFG.FanOne
variable {A B N : Type*} {k : ℕ} {arity : Fin k → ℕ}
variable [DecidableEq A] [DecidableEq B] [Fintype B]

def rowOptions (f : B→A) : List (Symbol A arity)→Finset (List (Symbol B arity))
  | [] => {[]}
  | Sum.inl a :: xs =>
    (Finset.univ.filter (fun b => f b=a)).biUnion
      (fun b => (rowOptions f xs).image (Sum.inl b::·))
  | Sum.inr v :: xs => (rowOptions f xs).image (Sum.inr v::·)

theorem row_exact (f : B→A) (xs : List (Symbol A arity)) (ys : List (Symbol B arity)) :
    ys∈rowOptions f xs ↔ ys.map (erase f)=xs := by
  induction xs generalizing ys with
  | nil => simp [rowOptions]
  | cons z xs ih =>
    cases z with
    | inl a =>
      simp only [rowOptions,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_image,ih]
      constructor
      · rintro ⟨b,hB,ls,he,rfl⟩
        simp only [erase] at he
        simp only [List.map_cons,erase,Sum.map_inl,he,hB]
      · intro h
        cases ys with
        | nil => cases h
        | cons y ys =>
          cases y with
          | inl b =>
            simp only [List.map_cons,erase,Sum.map_inl,List.cons.injEq,Sum.inl.injEq] at h
            exact ⟨b,h.1,ys,h.2,rfl⟩
          | inr v => cases h
    | inr v =>
      simp only [rowOptions,Finset.mem_image,ih]
      constructor
      · rintro ⟨ls,he,rfl⟩
        simp only [erase] at he
        simp only [List.map_cons,erase,Sum.map_inr,id_eq,he]
      · intro h
        cases ys with
        | nil => cases h
        | cons y ys =>
          cases y with
          | inl b => cases h
          | inr z =>
            simp only [List.map_cons,erase,Sum.map_inr,id_eq,List.cons.injEq,Sum.inr.injEq] at h
            exact ⟨ys,h.2,by rw [h.1]⟩

variable (f : B→A) (G : CountedMCFG A N)
variable [DecidableEq (RuleId (grammar f G.grammar))]

def rowTable (r : RuleId G.grammar) :
    Finset (Fin (G.grammar.fan r.1) → List (Symbol B (fun i => G.grammar.fan (r.2.child i)))) :=
  Fintype.piFinset (fun j => rowOptions f (r.2.template.body j))

omit [DecidableEq (RuleId (grammar f G.grammar))] in
theorem rowTable_exact (r : RuleId G.grammar) (rows : Fin (G.grammar.fan r.1) → List (Symbol B (fun i => G.grammar.fan (r.2.child i)))) :
    rows ∈ rowTable f G r ↔ ∀ j,(rows j).map (erase f)=r.2.template.body j := by
  simp only [rowTable,Fintype.mem_piFinset,row_exact]

def tableOne (r : RuleId G.grammar) : Finset (RuleId (grammar f G.grammar)) :=
  (rowTable f G r).attach.image
    (fun z =>
      let ss : Rule B (G.grammar.fan r.1) (fun i => G.grammar.fan (r.2.child i)) :=
        buildRule f r.2.template z.val ((rowTable_exact f G r z.val).mp z.property)
      ⟨r.1,Deco r.2 ss⟩)

def table : Finset (RuleId (grammar f G.grammar)) := G.ruleTable.biUnion (tableOne f G)

theorem table_exact (z : RuleId (grammar f G.grammar)) :
    z∈table f G ↔ z.2∈(grammar f G.grammar).rules z.1 := by
  constructor
  · intro h
    obtain ⟨r,hr,hR⟩ := Finset.mem_biUnion.mp h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hR
    exact shape_legal f r.2 ((G.exactRules r).mp hr) _ ((rowTable_exact f G r w.val).mp w.property)
  · rcases z with ⟨X,z⟩
    intro h
    change z∈(grammar f G.grammar).rules X at h
    obtain ⟨r,hr,s,hS,hz⟩ := h
    rw [←hz]
    let old : RuleId G.grammar := ⟨X,r⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨old,(G.exactRules old).mpr hr,Finset.mem_image.mpr ?_⟩
    let w := (rowTable_exact f G old s.body).mpr hS
    exact ⟨⟨s.body,w⟩,Finset.mem_attach _ _,by cases s; rfl⟩

def counted : CountedMCFG B N where
  grammar := grammar f G.grammar
  start := G.start
  rootFan := G.rootFan
  ruleTable := table f G
  exactRules := table_exact f G

end P13.MCFG.ErasedPath
