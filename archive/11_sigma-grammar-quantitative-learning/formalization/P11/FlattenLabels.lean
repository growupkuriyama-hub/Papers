import P11.FlattenLinear

namespace P11.GroundTrees.MarkerDecoder

theorem evaluated_params {ranks : Nat → Option Nat} {env : Nat → Option Tree} {o : Outer}
    {x : Tree} (hr : SourceReady ranks env o) (hx : evalDetached env o = some x)
    {j : Nat} (hj : hasRank j x = true) :
    (sourceInfo o).params.Perm (List.range j) := by
  obtain ⟨t,ht,_,_,hp⟩ := inline_total ranks env o hr
  have he : expand t = x := Option.some.inj ((inline_evaluates env o t ht).symm.trans hx)
  obtain ⟨js,hjs,hp'⟩ := (hasRank_spec _ _).mp hj
  have h : (inspect ranks t).params = js := by
    rw [← he] at hjs
    exact Option.some.inj ((expand_params ranks t).symm.trans hjs)
  exact hp.symm.trans (h ▸ hp')

mutual
  theorem ready_call_label {ranks : Nat → Option Nat} {env : Nat → Option Tree} :
      ∀ o i j, SourceReady ranks env o → (i,j) ∈ (sourceInfo o).calls →
        ∃ x, env i = some x ∧ hasRank j x = true
    | .param _,_,_,_,h => by simp [sourceInfo] at h
    | .term _ ts,i,j,hr,h => readyForest_call_label ts i j hr.2 h
    | .call k args,i,j,hr,h => by
      rcases List.mem_cons.mp h with eq | ht
      · cases eq
        obtain ⟨_,_,x,hx,hh,_⟩ := hr
        exact ⟨x,hx,hh⟩
      · exact readyArgs_call_label args i j hr.2.1 ht
  theorem readyForest_call_label {ranks : Nat → Option Nat} {env : Nat → Option Tree} :
      ∀ os i j, SourceForestReady ranks env os → (i,j) ∈ (sourceForestInfo os).calls →
        ∃ x, env i = some x ∧ hasRank j x = true
    | [],_,_,_,h => by simp [sourceForestInfo,emptyInfo] at h
    | o::os,i,j,hr,h => by
      rcases List.mem_append.mp h with ha | hb
      · exact ready_call_label o i j hr.1 ha
      · exact readyForest_call_label os i j hr.2 hb
  theorem readyArgs_call_label {ranks : Nat → Option Nat} {env : Nat → Option Tree} :
      ∀ os i j, SourceArgsReady ranks env os → (i,j) ∈ (sourceArgsInfo os).calls →
        ∃ x, env i = some x ∧ hasRank j x = true
    | [],_,_,_,h => by simp [sourceArgsInfo,emptyInfo] at h
    | (_,o)::os,i,j,hr,h => by
      rcases List.mem_append.mp h with ha | hb
      · exact ready_call_label o i j hr.1 ha
      · exact readyArgs_call_label os i j hr.2 hb
end

theorem hasRank_unique {a b : Nat} {t : Tree} (ha : hasRank a t = true) (hb : hasRank b t = true) :
    a = b := by
  obtain ⟨as,h₁,p₁⟩ := (hasRank_spec _ _).mp ha
  obtain ⟨bs,h₂,p₂⟩ := (hasRank_spec _ _).mp hb
  have h := Option.some.inj (h₁.symm.trans h₂)
  subst bs
  simpa using (p₁.symm.trans p₂).length_eq

theorem ready_unary_slot {ranks : Nat → Option Nat} {j : Nat} {o : Outer}
    (x : LegalValue ranks j) (hr : SourceReady ranks (unaryInput x.val) o) :
    ∀ a ∈ (sourceInfo o).calls, a = (0,j) := by
  rintro ⟨i,l⟩ ha
  obtain ⟨t,ht,hl⟩ := ready_call_label o i l hr ha
  by_cases he : i = 0
  · subst i
    have e : x.val.val = t := by simpa [unaryInput] using ht
    subst t
    rw [hasRank_unique hl x.val.property]
  · simp [unaryInput,he] at ht

universe u
variable {k : Nat} {ranks : Nat → Option Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → LegalValue ranks i.val → B i}

theorem linear_flatten_labels {ops : Set (LegalOp ranks h)} (S : ∀ f ∈ ops, LegalOp.Source f)
    {i out : Fin (k+1)} {c : LegalValue ranks i.val → LegalValue ranks out.val}
    (hc : LinearContext ops i out c) (w : LegalValue ranks i.val) :
    ∃ p : Outer, (sourceInfo p).params.Perm (List.range out.val) ∧
      (∀ a ∈ (sourceInfo p).calls, a = (0,i.val)) ∧
      (∀ x : LegalValue ranks i.val, SourceReady ranks (unaryInput x.val) p ∧
        evalDetached (unaryInput x.val) p = some (c x).val.val) := by
  obtain ⟨p,H⟩ := linear_flatten_eval S hc w
  exact ⟨p,evaluated_params (H w).1 (H w).2 (c w).val.property,ready_unary_slot w (H w).1,H⟩

end P11.GroundTrees.MarkerDecoder
