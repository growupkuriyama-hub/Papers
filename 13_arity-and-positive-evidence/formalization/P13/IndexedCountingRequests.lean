import P13.IndexedDiagnosticMembership

/-! Factor the indexed counting controller into a request and a
continuation. One step can ask about at most one virtual edge.
This lets the physical driver reuse a single oracle area instead
of materializing any part of the virtual adjacency matrix. -/
namespace P13.Diagnostics.Indexed
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.IndexedMachine

abbrev EdgeRequest (v : ℕ) := Option (Fin v×Fin v)

def sameResponse {v : ℕ} (e f : Fin v→Fin v→Bool) : EdgeRequest v→Prop
  | none => True
  | some (p,q) => e p q=f p q

def scanRequest {v : ℕ} (vertex : ℕ→Fin v) (flagTarget : Option (Fin v)) :
    Frame ScanReg (WalkReg (Fin v))→Choice (Fin v)→EdgeRequest v
  | .inl _,_ => none
  | .inr (_,_,p,_),.inr a => some (p,a)
  | .inr (s,_),.inl _ => flagTarget.map (fun q => (vertex (s.1-1),q))

def routeTest {v : ℕ} (e : Fin v→Fin v→Bool) (z : Fin v) : Option (Fin v)→Fin v→Bool
  | none,p => decide (p=z)
  | some q,p => stutteringEdge e p q

theorem scan_code_one_request {v : ℕ} (e f : Fin v→Fin v→Bool) (vertex : ℕ→Fin v)
    (s z : Fin v) (depth : ℕ) (target : Option (Fin v))
    (state : Frame ScanReg (WalkReg (Fin v))) (a : Choice (Fin v))
    (h : sameResponse e f (scanRequest vertex target state a)) :
    scanCode (adjacencyStep e) vertex s depth (routeTest e z target) state a=
      scanCode (adjacencyStep f) vertex s depth (routeTest f z target) state a := by
  rcases state with st|⟨⟨k,c,b⟩,⟨q,p,fuel⟩⟩
  · rfl
  · rcases a with b'|a
    · by_cases he : p=q
      · cases k with
        | zero => simp [scanCode,driver,walkCode,he,scanResume]
        | succ k =>
          rcases target with _|u
          · simp [scanCode,driver,walkCode,he,scanResume,routeTest]
          · have h' : e (vertex k) u=f (vertex k) u := h
            simp [scanCode,driver,walkCode,he,scanResume,routeTest,stutteringEdge,h']
      · simp [scanCode,driver,walkCode,he]
    · have h' : e p a=f p a := h
      cases fuel <;> simp [scanCode,driver,walkCode,adjacencyStep,h']

def roundRequest {v : ℕ} (vertex : ℕ→Fin v) : RoundFrame (Fin v)→Choice (Fin v)→EdgeRequest v
  | .inl _,_ => none
  | .inr (_,z,st),a => scanRequest vertex (some z) st a

theorem round_code_one_request {v : ℕ} (e f : Fin v→Fin v→Bool) (vertex : ℕ→Fin v)
    (s : Fin v) (n depth old : ℕ) (state : RoundFrame (Fin v)) (a : Choice (Fin v))
    (h : sameResponse e f (roundRequest vertex state a)) :
    roundCode (adjacencyStep e) vertex s n depth old (stutteringEdge e) state a=
      roundCode (adjacencyStep f) vertex s n depth old (stutteringEdge f) state a := by
  rcases state with state|⟨state,z,scan⟩
  · rfl
  · have hs := scan_code_one_request e f vertex s s depth (some z) scan a h
    change scanCode (adjacencyStep e) vertex s depth (fun p => stutteringEdge e p z) scan a=
      scanCode (adjacencyStep f) vertex s depth (fun p => stutteringEdge f p z) scan a at hs
    simp only [roundCode,driver,paramCode,hs]

def layerRequest {v : ℕ} (vertex : ℕ→Fin v) : LayerFrame (Fin v)→Choice (Fin v)→EdgeRequest v
  | .inl _,_ => none
  | .inr (_,_,round),a => roundRequest vertex round a

theorem layer_code_one_request {v : ℕ} (e f : Fin v→Fin v→Bool) (vertex : ℕ→Fin v)
    (s : Fin v) (n : ℕ) (state : LayerFrame (Fin v)) (a : Choice (Fin v))
    (h : sameResponse e f (layerRequest vertex state a)) :
    layerCode (adjacencyStep e) vertex s n (stutteringEdge e) state a=
      layerCode (adjacencyStep f) vertex s n (stutteringEdge f) state a := by
  rcases state with state|⟨state,⟨depth,old⟩,round⟩
  · rfl
  · have hR := round_code_one_request e f vertex s n depth old round a h
    simp only [layerCode,driver,paramCode,hR]

def countingRequest {v : ℕ} (vertex : ℕ→Fin v) : Control (Fin v)→Choice (Fin v)→EdgeRequest v
  | .inl layer,a => layerRequest vertex layer a
  | .inr (_,scan),a => scanRequest vertex none scan a

theorem counting_code_one_request {v : ℕ} (e f : Fin v→Fin v→Bool) (vertex : ℕ→Fin v)
    (s z : Fin v) (depth n : ℕ) (state : Control (Fin v)) (a : Choice (Fin v))
    (h : sameResponse e f (countingRequest vertex state a)) :
    nonreachCode (adjacencyStep e) vertex s z n depth (stutteringEdge e) state a=
      nonreachCode (adjacencyStep f) vertex s z n depth (stutteringEdge f) state a := by
  rcases state with layer|⟨cnt,scan⟩
  · have he := layer_code_one_request e f vertex s n layer a h
    simp only [nonreachCode,thenCode,he]
  · have he := scan_code_one_request e f vertex s z depth none scan a h
    change scanCode (adjacencyStep e) vertex s depth (fun p => decide (p=z)) scan a=
      scanCode (adjacencyStep f) vertex s depth (fun p => decide (p=z)) scan a at he
    simp only [nonreachCode,thenCode,finalCode,paramCode,filterCode,he]

theorem layout_one_request {v : ℕ} (e f : Fin v→Fin v→Bool) (vertex : ℕ→Fin v)
    (s z : Fin v) (depth n : ℕ) (hd : depth≤n) (state : Layout n (Fin v)) (a : Choice (Fin v))
    (h : sameResponse e f (countingRequest vertex (unpackControl state) a)) :
    layoutCode (adjacencyStep e) vertex s z depth n (stutteringEdge e) hd state a=
      layoutCode (adjacencyStep f) vertex s z depth n (stutteringEdge f) hd state a := by
  unfold layoutCode
  split
  · rename_i hv
    have he := counting_code_one_request e f vertex s z depth n (unpackControl state) a h
    have he' := restrict_forget (nonreach_safe (adjacencyStep e) vertex s z depth n (stutteringEdge e) hd)
      ⟨unpackControl state,hv⟩ a
    have hf' := restrict_forget (nonreach_safe (adjacencyStep f) vertex s z depth n (stutteringEdge f) hd)
      ⟨unpackControl state,hv⟩ a
    have hEq := he'.trans (he.trans hf'.symm)
    let forget : {t : Control (Fin v) // nonreachInv n t} ⊕ Unit → Control (Fin v) ⊕ Unit :=
      Sum.map Subtype.val id
    have hInj : Function.Injective forget := by
      intro p q he
      rcases p with p|p <;> rcases q with q|q
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
      · contradiction
      · contradiction
      · exact congrArg Sum.inr (Sum.inr.inj he)
    have hInjMap : Function.Injective (Option.map forget) := by
      intro p q he
      cases p with
      | none => cases q <;> simp_all
      | some p =>
        cases q with
        | none => simp at he
        | some q =>
          change some (forget p)=some (forget q) at he
          exact congrArg some (hInj (Option.some.inj he))
    apply congrArg (Option.map (Sum.map (packControl n) id))
    exact hInjMap hEq
  · rfl

def singleAnswer {v : ℕ} (key : EdgeRequest v) (value : Bool) (p q : Fin v) : Bool :=
  if key=some (p,q) then value else false

theorem single_answer_exact {v : ℕ} (e : Fin v→Fin v→Bool) (key : EdgeRequest v) :
    sameResponse e (singleAnswer key (key.elim false (fun (p,q) => e p q))) key := by
  rcases key with _|⟨p,q⟩
  · trivial
  · simp [sameResponse,singleAnswer]

def membershipRequest (n m : ℕ) :
    let v := vertexWidth n m (n^2-1)
    Layout v (Fin v)→Choice (Fin v)→EdgeRequest v :=
  let b := n^2-1
  fun st a => countingRequest (ordinalVertex (firstIndex n m b)) (unpackControl st) a

def membershipContinue (n m : ℕ) :
    let v := vertexWidth n m (n^2-1)
    Layout v (Fin v)→Choice (Fin v)→Bool→Option (Layout v (Fin v)⊕Unit) :=
  let b := n^2-1
  let v := vertexWidth n m b
  let s := firstIndex n m b
  let z := lastIndex n m b
  fun st a ans =>
    let e := singleAnswer (membershipRequest n m st a) ans
    layoutCode (adjacencyStep e) (ordinalVertex s) s z (v-1) v (stutteringEdge e) (Nat.sub_le _ _) st a

theorem membership_step_only_one {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (st : Layout (vertexWidth n m (n^2-1)) (Fin (vertexWidth n m (n^2-1))))
    (a : Choice (Fin (vertexWidth n m (n^2-1)))) :
    let key := membershipRequest n m st a
    dagMembership d st a=membershipContinue n m st a (key.elim false (fun (p,q) => ordinalEdge d p q)) := by
  unfold dagMembership membershipContinue
  dsimp only
  apply layout_one_request
  exact single_answer_exact (ordinalEdge d) (membershipRequest n m st a)

end P13.Diagnostics.Indexed
