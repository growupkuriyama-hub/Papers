import P10.PreciseRareGrammar
import P10.Thickness
import Mathlib.Data.Finite.Card

namespace P10
open scoped BigOperators

def Template.instantiate {S : Signature.{0}} {X : Type} (u : X → Term S) :
    Template S X → Term S
  | .var x => u x
  | .node f cs => .node f fun i => instantiate u (cs i)

theorem Template.matches_instantiate {S : Signature.{0}} {X : Type}
    (L : X → Term S → Prop) (u : X → Term S) (hu : ∀ x, L x (u x)) (p : Template S X) :
    p.Matches L (p.instantiate u) := by
  induction p with
  | var x => exact .var (hu x)
  | node f cs ih => exact .node ih

theorem Template.nodes_instantiate {S : Signature.{0}} {X : Type}
    (u : X → Term S) (p : Template S X) :
    (p.instantiate u).nodes = p.mass 1 (fun x => (u x).nodes) := by
  induction p with
  | var x => rfl
  | node f cs ih => simp only [Template.instantiate,Term.nodes_node,Template.mass,ih]

theorem Template.mass_le_mul {S : Signature.{0}} {X : Type}
    (M : Nat) (hM : 1 ≤ M) (w : X → Nat) (hw : ∀ x, w x ≤ M)
    (p : Template S X) : p.mass 1 w ≤ M * p.mass 1 (fun _ => 1) := by
  induction p with
  | var x => simpa [Template.mass] using hw x
  | node f cs ih =>
    simp only [Template.mass, Nat.mul_add, Nat.mul_one, Finset.mul_sum]
    exact Nat.add_le_add hM (Finset.sum_le_sum fun i _ => ih i)

theorem Template.length_nodeSubterms {S : Signature.{0}} {X : Type}
    (p : Template S X) :
    p.nodeSubterms.length = p.mass 1 (fun _ => 0) := by
  induction p with
  | var x => rfl
  | node f cs ih =>
    simp only [nodeSubterms,mass,List.length_cons,List.length_flatten,List.map_ofFn,
      Function.comp_apply,ih,List.sum_ofFn,Nat.add_comm]

theorem Template.mass_var_mono {S : Signature.{0}} {X : Type}
    (k : Nat) (w w' : X → Nat) (h : ∀ x, w x ≤ w' x) (p : Template S X) :
    p.mass k w ≤ p.mass k w' := by
  induction p with
  | var x => exact h x
  | node f cs ih =>
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) _

def rareTemplateBudget {S : Signature.{0}} (r : Rooted2 S) (seed good bad : Term S) : Nat :=
  max seed.nodes (r.variantBudget good bad)

theorem rareTemplate_mass_le {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) {i : Fin (n+1)} {p : Template S (Fin (n+1))}
    (hp : p ∈ RareTemplates r seed good bad n i) :
    p.mass 1 (fun _ => 1) ≤ rareTemplateBudget r seed good bad := by
  rcases mem_rareTemplates_forms r seed good bad n i hp with ⟨_,rfl⟩ | ⟨j,b,_,rfl⟩
  · rw [Template.mass_ground,Nat.one_mul]
    exact le_max_left _ _
  · exact (rareVariant_mass_le r good bad j b).trans (le_max_right _ _)

theorem rareAux_mass_le {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) {p : Template S (Fin (n+1))}
    (h : p ∈ (preciseRareMacro r seed good bad n).aux) :
    p.mass 1 (fun _ => 1) ≤ rareTemplateBudget r seed good bad := by
  obtain ⟨i,root,hi,hs⟩ := (mem_rareMacro_aux r seed good bad n _).mp
    ((preciseRareMacro_mem r seed good bad n _).mp h).1
  exact (Template.mass_le_of_subterm 1 (fun _ => 1) hs).trans (rareTemplate_mass_le r seed good bad n hi)

def thinBudget {S : Signature.{0}} (r : Rooted2 S) (seed good bad : Term S) (n : Nat) : Nat :=
  seed.nodes + n*(2*r.shellNodes + good.nodes + bad.nodes)

theorem preciseRareMacro_productive_and_ordinary {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (htall : r.variantBudget good bad < seed.nodes) :
    let m := preciseRareMacro r seed good bad n
    let g := m.compile
    (∀ q, g.productive q) ∧ g.ordinaryThickness ≤
      rareTemplateBudget r seed good bad * thinBudget r seed good bad n := by
  classical
  intro m g
  let V := rareTemplateBudget r seed good bad
  let M := thinBudget r seed good bad n
  let L := fun i : Fin (n+1) => r.level seed good bad i.val
  let u := fun i : Fin (n+1) => r.thin seed good bad i.val
  have hV : 1 ≤ V := le_trans seed.nodes_pos (le_max_left _ _)
  have hM : 1 ≤ M := by dsimp only [M,thinBudget]; have := seed.nodes_pos; omega
  have hu (i : Fin (n+1)) : (u i).nodes ≤ M := by
    have hv : i.val ≤ n := by have := i.isLt; omega
    exact (r.thin_nodes seed good bad i.val).le.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _)
  have hm (q : m.State) : (m.decode q).mass 1 (fun _ => 1) ≤ V := by
    cases q with
    | inl i => exact hV
    | inr p => exact rareAux_mass_le r seed good bad n p.property
  have hsmall (q : m.State) : ∃ t, g.Derives q t ∧ t.nodes ≤ V*M := by
    let p := m.decode q
    refine ⟨p.instantiate u,?_,?_⟩
    · exact m.compile_complete (rareMacro_equations r seed good bad n)
        (preciseRareMacro_aux_nonvar r seed good bad n)
        (preciseRareMacro_closed r seed good bad n htall) _ q
        (Template.matches_instantiate L u (fun i => r.thin_mem seed good bad i.val) p)
    · rw [Template.nodes_instantiate,Nat.mul_comm V M]
      exact (Template.mass_le_mul M hM _ hu p).trans (Nat.mul_le_mul_left M (hm q))
  refine ⟨fun q => ⟨_,(hsmall q).choose_spec.1⟩,?_⟩
  unfold RTG.ordinaryThickness
  apply Finset.sup_le
  intro q _
  obtain ⟨t,ht,hs⟩ := hsmall q
  obtain ⟨t',ht',he,hmin⟩ := minimumSize_attains (show ∃ t', g.Derives q t' from ⟨t,ht⟩)
  exact he ▸ (hmin t ht).trans hs

theorem rareTemplates_length_le {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (i : Fin (n+1)) :
    (RareTemplates r seed good bad n i).length ≤ 2 := by
  by_cases h : i.val=0 <;> simp [RareTemplates,h]

theorem rareTemplates_sum_subterms_le {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (i : Fin (n+1)) :
    ((RareTemplates r seed good bad n i).flatMap Template.nodeSubterms).length ≤
      2 * rareTemplateBudget r seed good bad := by
  let V := rareTemplateBudget r seed good bad
  let ts := RareTemplates r seed good bad n i
  have h (p) (hp : p ∈ ts) : p.nodeSubterms.length ≤ V := by
    rw [Template.length_nodeSubterms]
    exact (Template.mass_var_mono 1 _ _ (fun _ => by decide) p).trans
      (rareTemplate_mass_le r seed good bad n hp)
  have aux (l : List (Template S (Fin (n+1)))) (hl : ∀ p ∈ l, p.nodeSubterms.length ≤ V) :
      (l.flatMap Template.nodeSubterms).length ≤ l.length * V := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have hh := hl p (List.mem_cons_self)
      have hp := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      omega
  exact (aux ts h).trans (Nat.mul_le_mul_right _ (rareTemplates_length_le r seed good bad n i))

theorem rareAllAux_card_le {S : Signature.{0}} (r : Rooted2 S) (seed good bad : Term S) (n : Nat) :
    (rareMacro r seed good bad n).aux.card ≤ (n+1)*(2*rareTemplateBudget r seed good bad) := by
  classical
  let l := (List.ofFn (RareTemplates r seed good bad n)).flatten
  have ha : (rareMacro r seed good bad n).aux.card ≤ (l.flatMap Template.nodeSubterms).length :=
    List.toFinset_card_le _
  apply ha.trans
  change ((List.ofFn (RareTemplates r seed good bad n)).flatten.flatMap Template.nodeSubterms).length ≤ _
  have hflat (ts : List (List (Template S (Fin (n+1))))) :
      ts.flatten.flatMap Template.nodeSubterms =
        (ts.map fun xs => xs.flatMap Template.nodeSubterms).flatten := by
    induction ts with
    | nil => rfl
    | cons xs ys ih => simp [List.flatMap_append,ih]
  rw [hflat]
  simp only [List.length_flatten,List.map_map,List.map_ofFn, Function.comp_apply,List.sum_ofFn]
  have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) =>
    rareTemplates_sum_subterms_le r seed good bad n i
  simpa using h

abbrev RTG.Rules {S : Signature.{0}} {Q : Type} (g : RTG S Q) :=
  {z : Q × (Σ f : S.Symbol, Fin (S.arity f) → Q) // g.rule z.1 z.2.1 z.2.2}

noncomputable def RTG.ruleCount {S : Signature.{0}} {Q : Type} (g : RTG S Q) : Nat :=
  Nat.card g.Rules

theorem preciseRareMacro_rule_count {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    (preciseRareMacro r seed good bad n).compile.ruleCount ≤
      (n+1)*(2*rareTemplateBudget r seed good bad) := by
  classical
  let m := preciseRareMacro r seed good bad n
  let all := (rareMacro r seed good bad n).aux
  have hm (z : m.compile.Rules) :
      Template.node z.val.2.1 (fun i => m.decode (z.val.2.2 i)) ∈ all := by
    obtain ⟨⟨q,⟨f,cs⟩⟩,hr⟩ := z
    cases q with
    | inl x =>
      apply (mem_rareMacro_aux r seed good bad n _).mpr
      exact ⟨x,_,hr,by simp [Template.nodeSubterms]⟩
    | inr p =>
      change p.val = Template.node f (fun i => m.decode (cs i)) at hr
      exact hr ▸ ((preciseRareMacro_mem r seed good bad n p.val).mp p.property).1
  let code (z : m.compile.Rules) : ↥all :=
    ⟨Template.node z.val.2.1 (fun i => m.decode (z.val.2.2 i)),hm z⟩
  have he : Function.Injective code := by
    rintro ⟨⟨q,⟨f,ps⟩⟩,hr⟩ ⟨⟨q',⟨f',ps'⟩⟩,hr'⟩ h
    have hh := Template.node.inj (congrArg Subtype.val h)
    obtain ⟨hf,hh⟩ := hh
    change f = f' at hf
    subst f'
    have hchildren : ps = ps' := funext fun i =>
      m.decode_injective (preciseRareMacro_aux_nonvar r seed good bad n)
        (congrFun (eq_of_heq hh) i)
    subst ps'
    have hq := preciseRareMacro_deterministic r seed good bad n q q' f ps hr hr'
    subst q'
    rfl
  calc
    _ ≤ Nat.card ↥all := Finite.card_le_of_injective code he
    _ = all.card := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := rareAllAux_card_le r seed good bad n

end P10
