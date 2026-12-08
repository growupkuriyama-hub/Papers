import P10.RareBudget

namespace P10
open scoped BigOperators

variable {S : Signature.{0}} {X : Type} [Fintype X]

noncomputable def finiteMacros (start : X → Prop) (rows : X → List (Template S X)) :
    MacroGrammar S X :=
  open Classical in
  { initial := start
    templates := fun x f ps => .node f ps ∈ rows x
    aux := (Finset.univ.biUnion fun x => ((rows x).flatMap Template.nodeSubterms).toFinset) }

theorem finiteMacros_aux_mem (start : X → Prop) (rows : X → List (Template S X))
    (p : Template S X) : p ∈ (finiteMacros start rows).aux ↔
      ∃ x root, root ∈ rows x ∧ p ∈ root.nodeSubterms := by
  classical
  simp [finiteMacros,List.mem_flatMap]

theorem finiteMacros_nonvar (start : X → Prop) (rows : X → List (Template S X)) :
    ∀ p ∈ (finiteMacros start rows).aux, ∃ f ps, p = .node f ps := by
  intro p hp
  obtain ⟨_,_,_,h⟩ := (finiteMacros_aux_mem start rows p).mp hp
  exact Template.node_of_mem_nodeSubterms h

theorem finiteMacros_closed (start : X → Prop) (rows : X → List (Template S X)) :
    (finiteMacros start rows).Closed := by
  let m := finiteMacros start rows
  intro q f ps hr i
  have hroot : Template.node f ps ∈ m.aux := by
    cases q with
    | inl x =>
      exact (finiteMacros_aux_mem start rows _).mpr
        ⟨x,_,hr,by simp [Template.nodeSubterms]⟩
    | inr p =>
      change p.val = Template.node f ps at hr
      exact hr ▸ p.property
  cases he : ps i with
  | var x => exact ⟨.inl x,rfl⟩
  | node g gs =>
    obtain ⟨x,root,hx,hs⟩ := (finiteMacros_aux_mem start rows _).mp hroot
    have hp : Template.node g gs ∈ m.aux := (finiteMacros_aux_mem start rows _).mpr
      ⟨x,root,hx,Template.child_nodeSubterms_subset hs i _ (by simp [he,Template.nodeSubterms])⟩
    exact ⟨.inr ⟨_,hp⟩,rfl⟩

theorem finiteMacros_equations (start : X → Prop) (rows : X → List (Template S X))
    (hn : ∀ x p, p ∈ rows x → ∃ f ps, p = Template.node f ps)
    (L : X → Term S → Prop)
    (he : ∀ x t, L x t ↔ ∃ p ∈ rows x, p.Matches L t) :
    (finiteMacros start rows).Equations L := by
  intro x t
  rw [he]
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨f,ps,rfl⟩ := hn x p hp
    exact ⟨f,ps,hp,hm⟩
  · rintro ⟨f,ps,hp,hm⟩
    exact ⟨.node f ps,hp,hm⟩

omit [Fintype X] in
theorem list_nodeSubterms_budget (ts : List (Template S X)) (V : Nat)
    (h : ∀ p ∈ ts, p.mass 1 (fun _ => 1) ≤ V) :
    (ts.flatMap Template.nodeSubterms).length ≤ ts.length * V := by
  induction ts with
  | nil => simp
  | cons p ps ih =>
    have hh := h p List.mem_cons_self
    have hp := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hn := (Template.mass_var_mono 1 (fun _ : X => 0) (fun _ => 1)
       (fun _ => Nat.zero_le 1) p).trans hh
    rw [← Template.length_nodeSubterms] at hn
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem finiteMacros_aux_budget (start : X → Prop) (rows : X → List (Template S X))
    (B V : Nat) (hlen : ∀ x, (rows x).length ≤ B)
    (hmass : ∀ x p, p ∈ rows x → p.mass 1 (fun _ => 1) ≤ V) :
    (finiteMacros start rows).aux.card ≤ Fintype.card X * (B*V) := by
  classical
  unfold finiteMacros
  refine (Finset.card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _x : X, B*V := Finset.sum_le_sum fun x _ =>
      (List.toFinset_card_le _).trans ((list_nodeSubterms_budget (rows x) V (hmass x)).trans
        (Nat.mul_le_mul_right _ (hlen x)))
    _ = _ := by simp

theorem finiteMacros_rule_budget (start : X → Prop) (rows : X → List (Template S X))
    (B : Nat) (hlen : ∀ x, (rows x).length ≤ B) :
    (finiteMacros start rows).compile.ruleCount ≤
      Fintype.card X * B + (finiteMacros start rows).aux.card := by
  classical
  let m := finiteMacros start rows
  let choices : m.State → Finset (Template S X)
    | .inl x => (rows x).toFinset
    | .inr p => {p.val}
  let codes := Finset.univ.sigma choices
  let enc (z : m.compile.Rules) : Σ _q : m.State, Template S X :=
    ⟨z.val.1,.node z.val.2.1 (fun i => m.decode (z.val.2.2 i))⟩
  have hm (z : m.compile.Rules) : enc z ∈ codes := by
    obtain ⟨⟨q,⟨f,cs⟩⟩,hr⟩ := z
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _,?_⟩
    cases q with
    | inl x => exact List.mem_toFinset.mpr hr
    | inr p => exact Finset.mem_singleton.mpr hr.symm
  let code (z : m.compile.Rules) : ↥codes := ⟨enc z,hm z⟩
  have hinj : Function.Injective code := by
    rintro ⟨⟨q,⟨f,cs⟩⟩,hr⟩ ⟨⟨q',⟨f',cs'⟩⟩,hr'⟩ h
    have he := congrArg Subtype.val h
    have hq : q=q' := congrArg Sigma.fst he
    subst q'
    have hh := Template.node.inj (congrArg Sigma.snd he)
    obtain ⟨hf,hcs⟩ := hh
    change f=f' at hf
    subst f'
    have hc : cs=cs' := funext fun i =>
      m.decode_injective (finiteMacros_nonvar start rows)
        (congrFun (eq_of_heq hcs) i)
    subst cs'
    rfl
  calc
    _ ≤ Nat.card ↥codes := Finite.card_le_of_injective code hinj
    _ = codes.card := by simp [Nat.card_eq_fintype_card]
    _ = ∑ q : m.State, (choices q).card := Finset.card_sigma _ _
    _ ≤ Fintype.card X * B + m.aux.card := by
      rw [Fintype.sum_sum_type]
      have hx : (∑ x : X, (choices (.inl x)).card) ≤ ∑ _x : X, B :=
        Finset.sum_le_sum fun x _ => (List.toFinset_card_le _).trans (hlen x)
      have hy : (∑ p : ↥m.aux, (choices (.inr p)).card) = m.aux.card := by simp [choices]
      rw [hy]
      simpa using Nat.add_le_add_right hx m.aux.card

theorem finiteMacros_thickness (start : X → Prop) (rows : X → List (Template S X))
    {L : X → Term S → Prop} (he : (finiteMacros start rows).Equations L)
    (u : X → Term S) (hu : ∀ x, L x (u x))
    (M V : Nat) (hM : 1 ≤ M) (hV : 1 ≤ V) (hsize : ∀ x, (u x).nodes ≤ M)
    (hmass : ∀ x p, p ∈ rows x → p.mass 1 (fun _ => 1) ≤ V) :
    let g := (finiteMacros start rows).compile
    (∀ q, g.productive q) ∧ g.ordinaryThickness ≤ M*V := by
  let m := finiteMacros start rows
  have hsmall (q : m.State) :
      ∃ t, m.compile.Derives q t ∧ t.nodes ≤ M*V := by
    let p := m.decode q
    have hb : p.mass 1 (fun _ => 1) ≤ V := by
      cases q with
      | inl x => exact hV
      | inr aux =>
        obtain ⟨x,root,hx,hs⟩ := (finiteMacros_aux_mem start rows _).mp aux.property
        exact (Template.mass_le_of_subterm 1 (fun _ => 1) hs).trans (hmass x root hx)
    refine ⟨p.instantiate u, m.compile_complete he (finiteMacros_nonvar start rows)
      (finiteMacros_closed start rows) _ q (Template.matches_instantiate L u hu p),?_⟩
    rw [Template.nodes_instantiate]
    exact (Template.mass_le_mul M hM _ hsize p).trans (Nat.mul_le_mul_left M hb)
  refine ⟨fun q => ⟨_,(hsmall q).choose_spec.1⟩,?_⟩
  apply Finset.sup_le
  intro q _
  obtain ⟨t,ht,hs⟩ := hsmall q
  obtain ⟨_,_,heq,hmin⟩ := minimumSize_attains (show ∃ t, m.compile.Derives q t from ⟨t,ht⟩)
  exact heq ▸ (hmin t ht).trans hs

end P10
