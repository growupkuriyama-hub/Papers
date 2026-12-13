import P13.FanOneProjection

/-! The CFG projection preserves native yields and genuine marked uses.
The reverse simulation is separate because it must restore variable
bindings, not just the output word. -/
namespace P13.MCFG.FanOneProjection
open P11.FixedTyping P13.Lower P13.OriginalThickness FreeMonoid MCFG.FanOne

variable {A N : Type*} (G : CountedMCFG A N)
variable (hFan : ∀ X, G.grammar.fan X=1)

def value {X : N} (t : Tree G.grammar X) : Word A :=
  (t.eval (slot G hFan X)).val

theorem value_weight {X : N} (t : Tree G.grammar X) : (value G hFan t).length=t.weight := by
  change _ = (List.ofFn fun j => (t.eval j).val.length).sum
  have h : List.ofFn (fun j => (t.eval j).val.length)=[(value G hFan t).length] := by
    apply List.ext_getElem
    · simp [hFan]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_singleton,value]
      exact congrArg (fun j => (t.eval j).val.length) (slot_eq G hFan X _)
  simp [h]

theorem parse_body {X : N} (r : Shape A N G.grammar.fan X)
    (kids : (i : Fin r.rank) → Tree G.grammar (r.child i))
    (hk : ∀ i, (cfg G hFan).Parse [.inr (r.child i)] (value G hFan (kids i)).toList)
    (ps : List (Symbol A (fun i => G.grammar.fan (r.child i)))) :
    (cfg G hFan).Parse (ps.map (proj G r)) (spell (fun i => (kids i).eval) ps).toList := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    cases p with
    | inl a => exact .letter ih
    | inr v =>
      simp only [List.map_cons,spell_cons,toList_mul,Symbol.render]
      rw [slot_eq G hFan (r.child v.1) v.2]
      exact (hk v.1).append ih

theorem tree_to_parse {X : N} (t : Tree G.grammar X) :
    (cfg G hFan).Parse [.inr X] (value G hFan t).toList := by
  induction t with
  | node r hr kids ih =>
    exact parse_singleton (cfg_rule G hFan r hr) (parse_body G hFan r kids ih (row G hFan r))

private theorem parse_prepend_uses {C : GeneralCFG N A}
    {q : C.RuleName} {p v : List (A⊕N)} {x y : List A}
    (f : C.Parse p x) (u : OriginalThickness.Uses C q v y) :
    OriginalThickness.Uses C q (p++v) (x++y) := by
  induction f with
  | nil => exact u
  | letter hf ih => exact .letter ih
  | step hr hP hS ihP ihS =>
    simpa only [List.cons_append,List.append_assoc] using OriginalThickness.Uses.later hr hP ihS

private theorem mem_as_call {k : ℕ} {arity : Fin k → ℕ}
    {xs : List (Symbol A arity)} {v : Var arity} (h : v∈readVars xs) :
    Sum.inr v∈xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | inl _ => exact List.mem_cons_of_mem _ (ih h)
    | inr u =>
      rw [readVars,List.mem_cons] at h
      rcases h with h|h
      · subst u; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem tree_uses_to_parse {X Y : N} {q : Shape A N G.grammar.fan X}
    (hq : q∈G.grammar.rules X) {t : Tree G.grammar Y} (u : MCFG.Uses q t) :
    OriginalThickness.Uses (cfg G hFan)
      ⟨(X,rhs G hFan ⟨X,q⟩),cfg_rule G hFan q hq⟩ [.inr Y] (value G hFan t).toList := by
  induction u with
  | root h kids =>
    exact uses_at_root _ (parse_body G hFan q kids (fun i => tree_to_parse G hFan _) (row G hFan q))
  | @down Y r h kids i sub ih =>
    let v : Var (fun i => G.grammar.fan (r.child i)) := ⟨i,slot G hFan (r.child i)⟩
    obtain ⟨p,z,hCut⟩ := List.mem_iff_append.mp (mem_as_call (row_mem G hFan r v))
    have hp := parse_body G hFan r kids (fun i => tree_to_parse G hFan _) p
    have hz := parse_body G hFan r kids (fun i => tree_to_parse G hFan _) z
    have hUse := parse_prepend_uses hp (ih.append_parse hz)
    have hRule : (Y,p.map (proj G r)++([.inr (r.child i)]++z.map (proj G r)))∈(cfg G hFan).rules := by
      have hG := cfg_rule G hFan r h
      simpa only [rhs,hCut,List.map_append,List.map_cons,List.map_nil,proj,List.append_assoc,
        List.singleton_append] using hG
    have hm := OriginalThickness.Uses.singleton_body hRule hUse
    change OriginalThickness.Uses _ _ _ (spell (fun i => (kids i).eval) (row G hFan r)).toList
    rw [hCut,spell_append,toList_mul,spell_cons,toList_mul]
    simpa only [List.singleton_append,List.append_assoc,value,Symbol.render,v] using hm

theorem cfg_thickness {T : ℕ} (ht : ThicknessLE G.grammar G.start T) (hT : 1≤T) :
    RuleThickness (cfg G hFan) T := by
  refine ⟨hT,?_⟩
  intro q
  obtain ⟨r,hR,hRhs⟩ := cfg_open G hFan q.val q.property
  obtain ⟨t,hUse,hLen⟩ := ht q.val.1 r hR
  have he : (⟨(q.val.1,rhs G hFan ⟨q.val.1,r⟩),cfg_rule G hFan r hR⟩ :
      (cfg G hFan).RuleName) = q := by
    apply Subtype.ext
    exact Prod.ext rfl hRhs
  exact ⟨G.start,by exact Finset.mem_singleton_self _,(value G hFan t).toList,
    he ▸ tree_uses_to_parse G hFan hR hUse,(value_weight G hFan t).trans_le hLen⟩

end P13.MCFG.FanOneProjection
