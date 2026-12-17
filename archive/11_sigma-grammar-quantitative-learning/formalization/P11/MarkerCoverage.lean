import P11.MarkerCompleteness

namespace P11.GroundTrees.MarkerDecoder

open MarkerSearch

def profileMarkers (calls : List (Nat × Nat)) : List Marker :=
  calls.flatMap fun (i,j) => .entry i :: (List.range j).map (.exit i)

theorem profileMarkers_expected (ks : List Nat) (i : Nat) :
    profileMarkers (expectedProfile ks i) = markers ks i := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    change (.entry i :: (List.range k).map (.exit i)) ++ profileMarkers (expectedProfile ks (i+1)) =
      markers (k::ks) i
    rw [ih]
    rfl

def slotMarkers (i : Nat) (as : List (Nat × Template)) : List Marker :=
  as.map fun jt => .exit i jt.1

private theorem move_middle {X : Type} (a b c d : List X) :
    ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a

mutual
  theorem record_encode_profile (ranks : Nat → Option Nat) :
      ∀ (t : Template) (p : Address), localValid ranks t →
        ((record p (encode t)).map Prod.fst).Perm (profileMarkers (inspect ranks t).calls)
    | .param _, _, _ => by simp [record,encode,inspect,profileMarkers]
    | .term f ts, p, h => by
      have ht : localValidForest ranks ts := h.2
      simpa [encode,record,inspect,checkNode] using recordForest_encode_profile ranks ts p 0 ht
    | .call i b, p, h => by
      have hh := record_encodeBody_profile ranks i b p h.2
      have hp : (slotMarkers i (arguments b)).Perm
          ((List.range ((arguments b).map Prod.fst).length).map (.exit i)) := by
        simpa [slotMarkers,List.map_map,Function.comp_def] using h.1.map (Marker.exit i)
      simpa [encode,record,inspect,profileMarkers,List.append_assoc] using
        ((hh.trans (hp.append_right (profileMarkers (inspectBody ranks b).calls))).cons (.entry i))
  theorem recordForest_encode_profile (ranks : Nat → Option Nat) :
      ∀ (ts : List Template) (p : Address) (off : Nat), localValidForest ranks ts →
        ((recordForest p (encodeForest ts) off).map Prod.fst).Perm
          (profileMarkers (inspectForest ranks ts).calls)
    | [], _, _, _ => by simp [recordForest,encodeForest,inspectForest,emptyInfo,profileMarkers]
    | t :: ts, p, off, h => by
      have h₁ := record_encode_profile ranks t (p++[off]) h.1
      have h₂ := recordForest_encode_profile ranks ts p (off+1) h.2
      simpa [encodeForest,recordForest,inspectForest,joinInfo,profileMarkers] using h₁.append h₂
  theorem record_encodeBody_profile (ranks : Nat → Option Nat) (i : Nat) :
      ∀ (b : Body) (p : Address), localValidBody ranks b →
        ((record p (encodeBody i b)).map Prod.fst).Perm
          (slotMarkers i (arguments b) ++ profileMarkers (inspectBody ranks b).calls)
    | .slot j t,p,h => by
      simpa [encodeBody,record,arguments,slotMarkers,inspectBody] using
        (record_encode_profile ranks t p h).cons (.exit i j)
    | .term f ts,p,h => by
      simpa [encodeBody,record,arguments,inspectBody,checkNode] using
        recordForest_encodeBody_profile ranks i ts p 0 h.2
  theorem recordForest_encodeBody_profile (ranks : Nat → Option Nat) (i : Nat) :
      ∀ (ts : List Body) (p : Address) (off : Nat), localValidBodyForest ranks ts →
        ((recordForest p (encodeBodyForest i ts) off).map Prod.fst).Perm
          (slotMarkers i (argumentsForest ts) ++ profileMarkers (inspectBodyForest ranks ts).calls)
    | [],_,_,_ => by
      simp [recordForest,encodeBodyForest,argumentsForest,slotMarkers,inspectBodyForest,emptyInfo,
        profileMarkers]
    | t :: ts,p,off,h => by
      have h₁ := record_encodeBody_profile ranks i t (p++[off]) h.1
      have h₂ := recordForest_encodeBody_profile ranks i ts p (off+1) h.2
      have h₃ := (h₁.append h₂).trans (move_middle (slotMarkers i (arguments t))
        (profileMarkers (inspectBody ranks t).calls) (slotMarkers i (argumentsForest ts))
        (profileMarkers (inspectBodyForest ranks ts).calls))
      simpa [encodeBodyForest,recordForest,argumentsForest,slotMarkers,inspectBodyForest,
        joinInfo,profileMarkers] using h₃
end

theorem encoded_record_is_allocation {ranks : Nat → Option Nat} {ks : List Nat} {rank : Nat}
    {t : Template} (hv : valid ranks ks rank t = true) :
    record [] (encode t) ∈ allocations (expand t) (markers ks) := by
  obtain ⟨hl,hp,_⟩ := (valid_profile_spec ranks ks rank t).mp hv
  apply (mem_allocations _ _ _).mpr
  constructor
  · have hm : (profileMarkers (inspect ranks t).calls).Perm
        (profileMarkers (expectedProfile ks)) := by
      simpa [profileMarkers] using hp.flatMap_right (fun (a : Nat × Nat) => Marker.entry a.1 :: (List.range a.2).map (Marker.exit a.1))
    have hh := (record_encode_profile ranks t [] hl).trans hm
    simpa only [profileMarkers_expected ks 0] using hh
  · intro x hx
    obtain ⟨q,u,hq,hu⟩ := record_address (encode t) [] x hx
    exact ⟨u,by simpa [hq,erase_encode] using hu⟩

/-- Global completeness, not just completeness conditional on a
    selected allocation: the encoding of a valid template always
    supplies its own allocation and round-trips through the decoder. -/
theorem recoveredTemplates_complete {ranks : Nat → Option Nat} {ks : List Nat} {rank : Nat}
    {t : Template} (h : valid ranks ks rank t = true) :
    t ∈ recoveredTemplates ranks ks rank (expand t) := by
  apply (recoveredTemplates_spec _ _ _ _ _).mpr
  exact ⟨record [] (encode t),encoded_record_is_allocation h,
    by simpa only [erase_encode] using overlay_record (encode t) [],h⟩

theorem recoveredTemplates_exact (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat)
    (s : Tree) (t : Template) :
    t ∈ recoveredTemplates ranks ks rank s ↔ expand t = s ∧ valid ranks ks rank t = true :=
  ⟨recoveredTemplates_sound,fun ⟨he,hv⟩ => he ▸ recoveredTemplates_complete hv⟩

theorem recoveredAtBounds_exact (ranks : Nat → Option Nat) (rank k b : Nat) (s : Tree)
    (ks : List Nat) (t : Template) :
    (ks,t) ∈ recoveredAtBounds ranks rank k b s ↔
      (ks.length ≤ b ∧ ∀ j ∈ ks, j ≤ k) ∧ expand t = s ∧ valid ranks ks rank t = true := by
  rw [recoveredAtBounds_iff,mem_profiles,recoveredTemplates_exact]

end P11.GroundTrees.MarkerDecoder
