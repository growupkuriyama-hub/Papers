import P11.PruneAddressSound

namespace P11.GroundTrees

abbrev CutMark := Address × Nat

def prependMark (i : Nat) (a : CutMark) : CutMark := (i::a.1,a.2)

mutual
  /- Mark all parameter leaves in the desired result, including a parameter
     that was retained rather than introduced by a pruning. -/
  def resultMarks : Tree → List CutMark
    | .node f ts =>
      if f % 2 = 0 then resultForestMarks ts 0
      else [([],f/2)]
  def resultForestMarks : List Tree → Nat → List CutMark
    | [],_ => []
    | t::ts,i => (resultMarks t).map (prependMark i) ++ resultForestMarks ts (i+1)
end

theorem cutAll_append (t : Tree) (as bs : List CutMark) :
    cutAll t (as++bs) = (cutAll t as).bind (fun s => cutAll s bs) := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih =>
    cases h : cutAt t a with
    | none => simp [cutAll,h]
    | some s => simp [cutAll,h,ih]

theorem cutAt_child (f : Nat) (pre post : List Tree) (t : Tree) (a : CutMark) :
    cutAt (.node f (pre++t::post)) (prependMark pre.length a) =
      (cutAt t a).map (fun s => .node f (pre++s::post)) := by
  obtain ⟨p,j⟩ := a
  cases h : replaceAt t (parameter j) p <;>
    simp [cutAt,prependMark,replaceAt,List.getElem?_append_right (Nat.le_refl _),h]

theorem cutAll_child (f : Nat) (pre post : List Tree) (t : Tree) (ms : List CutMark) :
    cutAll (.node f (pre++t::post)) (ms.map (prependMark pre.length)) =
      (cutAll t ms).map (fun s => .node f (pre++s::post)) := by
  induction ms generalizing t with
  | nil => rfl
  | cons a ms ih =>
    simp only [List.map_cons,cutAll,cutAt_child]
    cases h : cutAt t a <;> simp [h,ih]

private theorem is_even_or_odd_parameter (f : Nat) (h : f % 2 ≠ 0) :
    parameter (f/2) = .node f [] := by
  have he : 2*(f/2)+1=f := by omega
  simp [parameter,he]

mutual
  theorem replay_prunes {k : Nat} {s t : Tree} (h : Prunes k s t)
      {js : List Nat} (hj : holeLabels s = some js) :
      cutAll t (resultMarks s) = some s := by
    cases h with
    | hole i hi t =>
      have he : (2*i+1)/2 = i := by omega
      simp [resultMarks,parameter,he,cutAll,cutAt,replaceAt]
    | keep f hf =>
      by_cases he : f%2=0
      · rename_i ss ts
        have hh : forestLabels ss = some js := by simpa [holeLabels,he] using hj
        simpa [resultMarks,he] using replay_pruneForest hf f [] hh
      · rename_i ss ts
        cases ss with
        | cons s ss => simp [holeLabels,he] at hj
        | nil =>
          cases hf
          simp [resultMarks,he,cutAll,cutAt,replaceAt,is_even_or_odd_parameter f he]
  theorem replay_pruneForest {k : Nat} {ss ts : List Tree} (h : PrunesForest k ss ts)
      (f : Nat) (pre : List Tree) {js : List Nat} (hj : forestLabels ss = some js) :
      cutAll (.node f (pre ++ ts)) (resultForestMarks ss pre.length) = some (.node f (pre ++ ss)) := by
    cases h with
    | nil => rfl
    | cons hs hss =>
      rename_i s t ss ts
      cases ha : holeLabels s with
      | none => simp [forestLabels,ha] at hj
      | some as =>
        cases hb : forestLabels ss with
        | none => simp [forestLabels,ha,hb] at hj
        | some bs =>
          rw [resultForestMarks,cutAll_append,cutAll_child,replay_prunes hs ha]
          have hh := replay_pruneForest hss f (pre++[s]) hb
          simpa [List.append_assoc] using hh
end

end P11.GroundTrees
