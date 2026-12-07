import P11.MarkerCoverage

namespace P11.GroundTrees

private theorem forest_set_count {ys : List Tree} {j : Nat} {y : Tree}
    (h : ys[j]? = some y) (z : Tree) :
    forestCount (ys.set j z) + nodeCount y = forestCount ys + nodeCount z := by
  induction ys generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero =>
      have e : x = y := Option.some.inj h
      subst y
      simp only [List.set_cons_zero,forestCount]
      omega
    | succ j =>
      have hh := ih (by simpa using h : xs[j]? = some y)
      simp only [List.set_cons_succ,forestCount]
      omega

theorem replace_count_le {p : Address} {t u w : Tree}
    (h : replaceAt t u p = some w) (hu : ∀ x : Tree, nodeCount u ≤ nodeCount x) :
    nodeCount w ≤ nodeCount t := by
  induction p generalizing t w with
  | nil =>
    have he : u = w := Option.some.inj h
    subst w
    exact hu t
  | cons j p ih =>
    cases t with
    | node f ts =>
      cases ht : ts[j]? with
      | none => simp [replaceAt,ht] at h
      | some x =>
        cases hx : replaceAt x u p with
        | none => simp [replaceAt,ht,hx] at h
        | some y =>
          have he : Tree.node f (ts.set j y) = w := by simpa [replaceAt,ht,hx] using h
          subst w
          have hr := ih hx
          have hs := forest_set_count ht y
          simp only [nodeCount]
          omega

theorem nodeCount_pos' (t : Tree) : 0 < nodeCount t := by cases t; simp [nodeCount]

theorem cut_count_le {t u : Tree} {ms : List (Address × Nat)}
    (h : cutAll t ms = some u) : nodeCount u ≤ nodeCount t := by
  induction ms generalizing t with
  | nil => cases h; exact le_refl _
  | cons m ms ih =>
    cases hm : cutAt t m with
    | none => simp [cutAll,hm] at h
    | some x =>
      have hh : cutAll x ms = some u := by simpa [cutAll,hm] using h
      exact (ih hh).trans (replace_count_le hm (fun y => by
        have hy := nodeCount_pos' y
        simp [parameter,nodeCount,forestCount]
        omega))

theorem contextCover_result_count {t u : Tree} {k : Nat}
    (h : u ∈ contextCover t k) : nodeCount u ≤ nodeCount t := by
  obtain ⟨p,s,hp,hs⟩ := (mem_contextCover t u k).mp h
  obtain ⟨marks,_,_,hc⟩ := (mem_contextCuts s u k).mp hs
  have he := positions_count_subtree p hp
  rw [position_length,position_length] at he
  exact (cut_count_le hc).trans he

namespace MarkerDecoder

/-- For every ranked cut, enumerate all valid bounded inlined applications
    yielding that cut. Duplicate derivations/cuts are intentionally retained. -/
def searchCuts (ranks : Nat → Option Nat) (j k b : Nat) (t : Tree) :
    List (Tree × (List Nat × Template)) :=
  (contextCoverOfRank t k j).flatMap fun s =>
    (recoveredAtBounds ranks j k b s).map (Prod.mk s)

theorem searchCuts_exact (ranks : Nat → Option Nat) (j k b : Nat) (t s : Tree)
    (ks : List Nat) (u : Template) :
    (s,ks,u) ∈ searchCuts ranks j k b t ↔
      s ∈ contextCoverOfRank t k j ∧
      (ks.length ≤ b ∧ ∀ l ∈ ks, l ≤ k) ∧ expand u = s ∧ valid ranks ks j u = true := by
  simp only [searchCuts,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨s',hs,a,ha,rfl,rfl⟩
    exact ⟨hs,(recoveredAtBounds_exact _ _ _ _ _ _ _).mp ha⟩
  · rintro ⟨hs,hu⟩
    exact ⟨s,hs,(ks,u),(recoveredAtBounds_exact _ _ _ _ _ _ _).mpr hu,rfl,rfl⟩

private theorem flatMap_bound {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- An explicit product bound for the combined cut-and-template search,
    with N the expanded size of the original queried tree. -/
theorem searchCuts_count (ranks : Nat → Option Nat) (j k b : Nat) (t : Tree) :
    (searchCuts ranks j k b t).length ≤
      (nodeCount t * (nodeCount t * k + 1)^k) *
      ((k+2)^b * (Nat.factorial (b*(k+1)) * (nodeCount t)^(b*(k+1)))) := by
  unfold searchCuts
  apply (flatMap_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ (rankCover_bound t k j))
  intro u hu
  simp only [List.length_map]
  have hN := contextCover_result_count ((mem_rankCover t u k j).mp hu).1
  apply (recoveredAtBounds_count ranks j k b u).trans
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _))

end MarkerDecoder
end P11.GroundTrees
