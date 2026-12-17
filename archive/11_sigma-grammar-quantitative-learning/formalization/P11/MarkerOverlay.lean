import P11.MarkerSemantics

namespace P11.GroundTrees.MarkerDecoder

open MarkerSearch

def stackAt (xs : List (Marker × Address)) (p : Address) : List Marker :=
  xs.filterMap fun (m,q) => if p = q then some m else none

def wrap (stack : List Marker) (t : Marked) : Marked :=
  match stack with
  | [] => t
  | .entry i :: ss => .entry i (wrap ss t)
  | .exit i j :: ss => .exit i j (wrap ss t)

theorem erase_wrap (ss : List Marker) (t : Marked) : erase (wrap ss t) = erase t := by
  induction ss with
  | nil => rfl
  | cons m ss ih => cases m <;> simp [wrap,erase,ih]

mutual
  /-- Address writes are simultaneous in the undecorated tree. In particular,
      adding a unary marker never shifts the original addresses of another. -/
  def overlay (xs : List (Marker × Address)) (p : Address) : Tree → Option Marked
    | .node f ts =>
      if f % 2 = 0 then
        (overlayForest xs p ts 0).map (fun ys => wrap (stackAt xs p) (.term (f/2) ys))
      else if ts.isEmpty then some (wrap (stackAt xs p) (.param (f/2))) else none
  def overlayForest (xs : List (Marker × Address)) (p : Address) :
      List Tree → Nat → Option (List Marked)
    | [], _ => some []
    | t :: ts, i => do
      let a ← overlay xs (p ++ [i]) t
      let b ← overlayForest xs p ts (i+1)
      return a :: b
end

mutual
  theorem overlay_preserves (xs : List (Marker × Address)) (p : Address) :
      ∀ (t : Tree) (u : Marked), overlay xs p t = some u → erase u = t
    | .node f ts, u, h => by
      by_cases hf : f % 2 = 0
      · cases hs : overlayForest xs p ts 0 with
        | none => simp [overlay,hf,hs] at h
        | some ys =>
          have hu : wrap (stackAt xs p) (.term (f/2) ys) = u := by
            simpa [overlay,hf,hs] using h
          subst u
          have he : 2*(f/2) = f := by omega
          simp [erase_wrap,erase,he,overlayForest_preserves xs p ts 0 ys hs]
      · cases ts with
        | nil =>
          have hu : wrap (stackAt xs p) (.param (f/2)) = u := by
            simpa [overlay,hf] using h
          subst u
          have he : 2*(f/2)+1 = f := by omega
          simp [erase_wrap,erase,parameter,he]
        | cons t ts => simp [overlay,hf] at h
  theorem overlayForest_preserves (xs : List (Marker × Address)) (p : Address) :
      ∀ (ts : List Tree) (i : Nat) (us : List Marked),
        overlayForest xs p ts i = some us → eraseForest us = ts
    | [], _, us, h => by simp [overlayForest] at h; subst us; rfl
    | t :: ts, i, us, h => by
      cases ha : overlay xs (p ++ [i]) t with
      | none => simp [overlayForest,ha] at h
      | some a =>
        cases hb : overlayForest xs p ts (i+1) with
        | none => simp [overlayForest,ha,hb] at h
        | some b =>
          have he : a :: b = us := by simpa [overlayForest,ha,hb] using h
          subst us
          simp [eraseForest,overlay_preserves xs _ t a ha,
            overlayForest_preserves xs p ts (i+1) b hb]
end

def decodeAllocation (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat)
    (t : Tree) (xs : List (Marker × Address)) : Option Template :=
  (overlay xs [] t).bind (decode ranks ks rank)

/-- Enumerate terminal/rank-valid template decompositions by the bounded
    allocation search, retaining only parses with an exact round trip. -/
def recoveredTemplates (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat)
    (t : Tree) : List Template :=
  (allocations t (markers ks)).filterMap (decodeAllocation ranks ks rank t)

theorem recoveredTemplates_spec (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat)
    (t : Tree) (r : Template) :
    r ∈ recoveredTemplates ranks ks rank t ↔
      ∃ xs ∈ allocations t (markers ks),
        overlay xs [] t = some (encode r) ∧ valid ranks ks rank r = true := by
  simp only [recoveredTemplates,List.mem_filterMap]
  constructor
  · rintro ⟨xs,hx,hd⟩
    cases ho : overlay xs [] t with
    | none => simp [decodeAllocation,ho] at hd
    | some s =>
      obtain ⟨he,hv⟩ := (decode_spec ranks ks rank s r).mp
        (by simpa [decodeAllocation,ho] using hd)
      exact ⟨xs,hx,he.symm ▸ ho,hv⟩
  · rintro ⟨xs,hx,ho,hv⟩
    exact ⟨xs,hx,by simp [decodeAllocation,ho,decode,parse_encode,hv]⟩

theorem recoveredTemplates_sound {ranks : Nat → Option Nat} {ks : List Nat} {rank : Nat}
    {t : Tree} {r : Template} (h : r ∈ recoveredTemplates ranks ks rank t) :
    expand r = t ∧ valid ranks ks rank r = true := by
  obtain ⟨xs,_,ho,hv⟩ := (recoveredTemplates_spec ranks ks rank t r).mp h
  exact ⟨(erase_encode r).symm.trans (overlay_preserves xs [] t _ ho), hv⟩


/-- Every returned decomposition preserves the target tree and satisfies
    the independently stated terminal, operand and parameter conditions. -/
theorem recoveredTemplates_verified {ranks : Nat → Option Nat} {ks : List Nat} {rank : Nat}
    {t : Tree} {r : Template} (h : r ∈ recoveredTemplates ranks ks rank t) :
    expand r = t ∧ localValid ranks r ∧
      (inspect ranks r).calls.Perm (expectedProfile ks) ∧
      (inspect ranks r).params.Perm (List.range rank) := by
  obtain ⟨he,hv⟩ := recoveredTemplates_sound h
  exact ⟨he,(valid_profile_spec ranks ks rank r).mp hv⟩

theorem recoveredTemplates_count (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat)
    (t : Tree) :
    (recoveredTemplates ranks ks rank t).length ≤
      Nat.factorial (markers ks).length * (nodeCount t)^(markers ks).length := by
  unfold recoveredTemplates
  simpa only [allocations_count,position_length] using
    List.length_filterMap_le (decodeAllocation ranks ks rank t) (allocations t (markers ks))

end P11.GroundTrees.MarkerDecoder
