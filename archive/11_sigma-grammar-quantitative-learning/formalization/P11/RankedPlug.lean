import P11.RankedGrammarBridge

namespace P11.GroundTrees.MarkerDecoder

mutual
  theorem instantiate_closed (env : Nat → Option Tree) :
      ∀ (s : Tree) (js : List Nat), holeLabels s = some js →
        (∀ j ∈ js, ∃ u, env j = some u ∧ holeLabels u = some []) →
        ∃ w, instantiate env s = some w ∧ holeLabels w = some []
    | .node f ts, js, hs, hu => by
      by_cases hf : f % 2 = 0
      · have hh : forestLabels ts = some js := by simpa [holeLabels,hf] using hs
        obtain ⟨ys,hey,hly⟩ := instantiateForest_closed env ts js hh hu
        exact ⟨.node f ys,by simp [instantiate,hf,hey],by simp [holeLabels,hf,hly]⟩
      · cases ts with
        | nil =>
          have he : [f/2] = js := by simpa [holeLabels,hf] using hs
          subst js
          obtain ⟨u,he,hl⟩ := hu _ List.mem_cons_self
          exact ⟨u,by simp [instantiate,hf,he],hl⟩
        | cons t ts => simp [holeLabels,hf] at hs
  theorem instantiateForest_closed (env : Nat → Option Tree) :
      ∀ (ss : List Tree) (js : List Nat), forestLabels ss = some js →
        (∀ j ∈ js, ∃ u, env j = some u ∧ holeLabels u = some []) →
        ∃ ws, instantiateForest env ss = some ws ∧ forestLabels ws = some []
    | [], _, _, _ => ⟨[],rfl,rfl⟩
    | s :: ss, js, hs, hu => by
      cases h₁ : holeLabels s with
      | none => simp [forestLabels,h₁] at hs
      | some js₁ =>
        cases h₂ : forestLabels ss with
        | none => simp [forestLabels,h₁,h₂] at hs
        | some js₂ =>
          have he : js₁ ++ js₂ = js := by simpa [forestLabels,h₁,h₂] using hs
          subst js
          obtain ⟨w,hw,hw'⟩ := instantiate_closed env s js₁ h₁
            (fun j hj => hu j (List.mem_append_left _ hj))
          obtain ⟨ws,hws,hws'⟩ := instantiateForest_closed env ss js₂ h₂
            (fun j hj => hu j (List.mem_append_right _ hj))
          exact ⟨w::ws,by simp [instantiateForest,hw,hws],by simp [forestLabels,hw',hws']⟩
end


mutual
  theorem ground_identity (env : Nat → Option Tree) :
      ∀ t : Tree, holeLabels t = some [] → instantiate env t = some t
    | .node f ts, h => by
      by_cases hf : f % 2 = 0
      · have he : forestLabels ts = some [] := by simpa [holeLabels,hf] using h
        simp [instantiate,hf,groundForest_identity env ts he]
      · cases ts <;> simp [holeLabels,hf] at h
  theorem groundForest_identity (env : Nat → Option Tree) :
      ∀ ts : List Tree, forestLabels ts = some [] → instantiateForest env ts = some ts
    | [],_ => rfl
    | t::ts,h => by
      cases ht : holeLabels t with
      | none => simp [forestLabels,ht] at h
      | some js =>
        cases hs : forestLabels ts with
        | none => simp [forestLabels,ht,hs] at h
        | some ks =>
          have he : js ++ ks = [] := by simpa [forestLabels,ht,hs] using h
          have ha : js = [] := List.append_eq_nil_iff.mp he |>.1
          have hb : ks = [] := List.append_eq_nil_iff.mp he |>.2
          subst js
          subst ks
          simp [instantiateForest,ground_identity env t ht,groundForest_identity env ts hs]
end

theorem rank_zero_labels (u : RankValue 0) : holeLabels u.val = some [] := by
  obtain ⟨js,hj,hp⟩ := (hasRank_spec _ _).mp u.property
  have he : js = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hp.length_eq)
  simpa [he] using hj

def oneEnv (u : RankValue 0) (i : Nat) : Option Tree :=
  if i = 0 then some u.val else none

theorem plugOne_total (s : RankValue 1) (u : RankValue 0) :
    ∃ w, instantiate (oneEnv u) s.val = some w ∧ hasRank 0 w = true := by
  obtain ⟨js,hs,hp⟩ := (hasRank_spec _ _).mp s.property
  have ha (j : Nat) (hj : j ∈ js) : ∃ w, oneEnv u j = some w ∧ holeLabels w = some [] := by
    have he : j = 0 := by simpa using hp.mem_iff.mp hj
    exact ⟨u.val,by simp [oneEnv,he],rank_zero_labels u⟩
  obtain ⟨w,hw,hl⟩ := instantiate_closed (oneEnv u) s.val js hs ha
  exact ⟨w,hw,(hasRank_spec _ _).mpr ⟨[],hl,by simp⟩⟩

/-- Total and executable rank-one-to-rank-zero application. -/
def plugOne (s : RankValue 1) (u : RankValue 0) : RankValue 0 :=
  match h : instantiate (oneEnv u) s.val with
  | none => False.elim (by obtain ⟨w,hw,_⟩ := plugOne_total s u; simp [h] at hw)
  | some w => ⟨w,by
      obtain ⟨v,hv,hr⟩ := plugOne_total s u
      have e : w = v := Option.some.inj (h.symm.trans hv)
      exact e.symm ▸ hr⟩

theorem plugOne_spec (s : RankValue 1) (u : RankValue 0) :
    instantiate (oneEnv u) s.val = some (plugOne s u).val := by
  unfold plugOne
  split
  · rename_i h
    obtain ⟨w,hw,_⟩ := plugOne_total s u
    simp [h] at hw
  · assumption

end P11.GroundTrees.MarkerDecoder
