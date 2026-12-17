import P11.GrammarFragmentCover

namespace P11.GroundTrees

theorem PrunesForest.set_of_get {k : Nat} {ts : List Tree} {j : Nat} {x y : Tree}
    (hx : ts[j]? = some x) (hy : Prunes k y x) : PrunesForest k (ts.set j y) ts := by
  induction ts generalizing j with
  | nil => simp at hx
  | cons t ts ih =>
    cases j with
    | zero =>
      have h : t = x := Option.some.inj hx
      subst x
      exact .cons hy (PrunesForest.refl k ts)
    | succ j =>
      have hj : ts[j]? = some x := by simpa using hx
      exact .cons (Prunes.refl k t) (ih hj)

theorem cutAt_prunes {k : Nat} {t s : Tree} {p : Address} {j : Nat}
    (hj : j < k) (h : cutAt t (p,j) = some s) : Prunes k s t := by
  change replaceAt t (parameter j) p = some s at h
  induction p generalizing t s with
  | nil =>
    have he : parameter j = s := Option.some.inj h
    subst s
    exact .hole j hj t
  | cons i p ih =>
    cases t with
    | node f ts =>
      cases hi : ts[i]? with
      | none => simp [replaceAt,hi] at h
      | some x =>
        cases hp : replaceAt x (parameter j) p with
        | none => simp [replaceAt,hi,hp] at h
        | some y =>
          have he : .node f (ts.set i y) = s := by simpa [replaceAt,hi,hp] using h
          subst s
          exact .keep f (PrunesForest.set_of_get hi (ih hp))

theorem cutAll_prunes {k : Nat} {t s : Tree} {ms : List (Address × Nat)}
    (hk : ∀ m ∈ ms, m.2 < k) (h : cutAll t ms = some s) : Prunes k s t := by
  induction ms generalizing t with
  | nil =>
    have he : t = s := Option.some.inj h
    subst s
    exact Prunes.refl k t
  | cons m ms ih =>
    rcases m with ⟨p,j⟩
    cases hc : cutAt t (p,j) with
    | none => simp [cutAll,hc] at h
    | some u =>
      have hu : cutAll u ms = some s := by simpa [cutAll,hc] using h
      exact (ih (fun m hm => hk m (List.mem_cons_of_mem _ hm)) hu).trans
        (cutAt_prunes (hk _ List.mem_cons_self) hc)

theorem selected_subtree {t s : Tree} (p : Address) (h : atAddress t p = some s) :
    Subtree s t := by
  induction p generalizing t with
  | nil =>
    have he : t = s := Option.some.inj h
    subst s
    exact .refl t
  | cons j p ih =>
    cases t with
    | node f ts =>
      cases hget : ts[j]? with
      | none => simp [atAddress,hget] at h
      | some x =>
        exact .descend (List.mem_of_getElem? hget) (ih (by simpa [atAddress,hget] using h))

/-- Sound half of agreement between the polynomial-count address search
    and the recursive fragment specification. -/
theorem contextCover_fragment {k : Nat} {t s : Tree}
    (h : s ∈ contextCover t k) : Fragment k s t := by
  obtain ⟨p,u,hp,hu⟩ := (mem_contextCover t s k).mp h
  obtain ⟨ms,_,hm,he⟩ := (mem_contextCuts u s k).mp hu
  have hc : s ∈ cuts u k := (List.mem_filterMap.mpr ⟨ms,hm,he⟩)
  obtain ⟨as,_,ha,he⟩ := (mem_cuts u s k).mp hc
  exact ⟨u,selected_subtree p hp,cutAll_prunes (fun m hm => (ha m hm).2) he⟩

end P11.GroundTrees
