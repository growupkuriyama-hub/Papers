import P13.PhysicalCounting.ImplicitGraphRecordSpec
import P13.PhysicalCounting.ReachabilityGraphDecode

/-! The two ordinal divisions for a configuration-graph record run on
the binary work tape, starting at the same bank and input heads as the
DFA writer. The divisor is a protected header; the entire arithmetic
uses only the seven columns already available to a graph query. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev implicitStateCount : Fin 128 := 126
abbrev implicitSourceState : Fin 128 := fjReadIndex
abbrev implicitTargetState : Fin 128 := fjReadPosition
abbrev implicitNextLayer : Fin 128 := fjReadOne
abbrev implicitTargetLayer : Fin 128 := fjCellColumn

def implicitSourceDiv : Fin 5↪Fin 128 :=
  ⟨![implicitStateCount,implicitSourceState,fjSeekScratch,implicitNextLayer,fjDivOneCol],by decide⟩

def implicitTargetDiv : Fin 5↪Fin 128 :=
  ⟨![implicitStateCount,implicitTargetState,fjSeekScratch,implicitTargetLayer,fjDivOneCol],by decide⟩

private def implicitCopies : List (Fin 128×Fin 128) :=
  [(fjReadState,implicitSourceState),(fjReadLetter,implicitTargetState),
   (fjDivOneCol,implicitNextLayer),(initZero,implicitTargetLayer)]

private def implicitDivisions := [implicitSourceDiv,implicitTargetDiv]

def implicitDecode : AlignedRoutine :=
  (copyRoutine initZero implicitCopies).thenCall (serialCalls (implicitDivisions.map divCall))

private theorem implicit_division_frame (v : BankNumbers) (k : Fin 128)
    (hk : GraphCellStable k) :
    divValues implicitTargetDiv (divValues implicitSourceDiv v) k=v k := by
  have a : k≠implicitSourceState := fun h => hk.2.2.2 (.inr (.inl h))
  have b : k≠implicitTargetState := fun h => hk.2.2.2 (.inr (.inr (.inl h)))
  have c : k≠implicitNextLayer := fun h => hk.2.2.2 (.inl h)
  simp only [divValues,show implicitSourceDiv 1=implicitSourceState from rfl,
    show implicitSourceDiv 3=implicitNextLayer from rfl,
    show implicitTargetDiv 1=implicitTargetState from rfl,
    show implicitTargetDiv 3=implicitTargetLayer from rfl,a,b,c,hk.1,if_false]

private theorem implicit_copy_frame (k : Fin 128) (hk : GraphCellStable k) :
    copyOrigin implicitCopies k=k := by
  have a : k≠implicitSourceState := fun h => hk.2.2.2 (.inr (.inl h))
  have b : k≠implicitTargetState := fun h => hk.2.2.2 (.inr (.inr (.inl h)))
  have c : k≠implicitNextLayer := fun h => hk.2.2.2 (.inl h)
  simp only [implicitCopies,copyOrigin,a,b,c,hk.1,if_false]

private theorem next_layer_fits {s W p n : ℕ} (hs : 0<s) (hp : p<s*s)
    (hn : n=s*s) (hf : n<2^W) : 1+p/s<2^W := by
  have h : p/s<s := (Nat.div_lt_iff_lt_mul hs).mpr hp
  have h2 : s≤s*s := Nat.le_mul_of_pos_left _ hs
  omega

set_option maxHeartbeats 1600000 in
theorem implicit_decode_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (s p z : ℕ)
    (hs : 0<s) (hp : p<s*s) (hCard : bankNumbers ws initN=s*s)
    (hSize : bankNumbers ws implicitStateCount=s)
    (hP : bankNumbers ws fjReadState=p) (hZ : bankNumbers ws fjReadLetter=z)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun implicitDecode x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out implicitNextLayer=p/s+1 ∧ bankNumbers out implicitTargetLayer=z/s ∧
      bankNumbers out implicitSourceState=p%s ∧ bankNumbers out implicitTargetState=z%s ∧
      ∀ k,GraphCellStable k → bankNumbers out k=bankNumbers ws k := by
  obtain ⟨tA,hA,hDataA,hLA,hRA⟩ := copy_routine_first initZero implicitCopies x i b t ws hL hRows hR
  let a := runCopies implicitCopies ws
  let v := bankNumbers a
  let m := divValues implicitSourceDiv v
  let f := divValues implicitTargetDiv m
  have ha : a.length=ws.length := runCopies_length _ _
  have cp (r j : Fin 128) (he : copyOrigin implicitCopies r=j) : v r=bankNumbers ws j :=
    congrArg value ((runCopies_column implicitCopies ws r).trans (congrArg (fun k => column k ws) he))
  have hvS := (cp implicitStateCount implicitStateCount (by decide)).trans hSize
  have hvP := (cp implicitSourceState fjReadState (by decide)).trans hP
  have hvZ := (cp implicitTargetState fjReadLetter (by decide)).trans hZ
  have hvN := (cp implicitNextLayer fjDivOneCol (by decide)).trans h1
  have hvT := (cp implicitTargetLayer initZero (by decide)).trans h0
  have hv1 := (cp fjDivOneCol fjDivOneCol (by decide)).trans h1
  have hmS : m implicitStateCount=s := by simpa (disch := decide) [m,divValues,implicitSourceDiv] using hvS
  have hmZ : m implicitTargetState=z := by simpa (disch := decide) [m,divValues,implicitSourceDiv] using hvZ
  have hmT : m implicitTargetLayer=0 := by simpa (disch := decide) [m,divValues,implicitSourceDiv] using hvT
  have hm1 : m fjDivOneCol=1 := by simpa (disch := decide) [m,divValues,implicitSourceDiv] using hv1
  have hNext : 1+p/s<2^a.length := by
    rw [ha]
    exact next_layer_fits hs hp hCard (column_value_fits initN ws)
  have hTarget : z/s<2^a.length := by
    rw [←hvZ]
    exact (Nat.div_le_self _ _).trans_lt (column_value_fits implicitTargetState a)
  have hSafe : ∃ d, ValidDivisionSchedule fjSeekScratch a.length implicitDivisions v f d := by
    refine ⟨_,.cons rfl ?_ ?_ ?_ (.cons rfl ?_ ?_ ?_ .nil)⟩
    · change 0<v implicitStateCount
      rwa [hvS]
    · exact hv1
    · change v implicitNextLayer+v implicitSourceState/v implicitStateCount<2^a.length
      rwa [hvN,hvP,hvS]
    · change 0<m implicitStateCount
      rwa [hmS]
    · exact hm1
    · change m implicitTargetLayer+m implicitTargetState/m implicitStateCount<2^a.length
      rwa [hmT,hmZ,hmS,zero_add]
  obtain ⟨d,hSafe⟩ := hSafe
  obtain ⟨u,out,hB,hData,hLen,hVal,hLeft,hRight⟩ :=
    physical_division_schedule fjSeekScratch implicitDivisions v f hSafe x i b tA a rfl
      (fun _ _ => rfl) hLA hDataA (by rwa [ha])
  rw [ha] at hB hLen hRight
  refine ⟨u,out,_,hA.then hB,hData,hLen,hLeft,hRight,?_,?_,?_,?_,?_⟩
  · apply (hVal _ (by decide)).trans
    change v implicitNextLayer+v implicitSourceState/v implicitStateCount=p/s+1
    rw [hvN,hvP,hvS,Nat.add_comm]
  · apply (hVal _ (by decide)).trans
    change m implicitTargetLayer+m implicitTargetState/m implicitStateCount=z/s
    rw [hmT,hmZ,hmS,zero_add]
  · apply (hVal _ (by decide)).trans
    change v implicitSourceState%v implicitStateCount=p%s
    rw [hvP,hvS]
  · apply (hVal _ (by decide)).trans
    change m implicitTargetState%m implicitStateCount=z%s
    rw [hmZ,hmS]
  · intro k hk
    exact (hVal _ hk.2.2.1).trans ((implicit_division_frame v k hk).trans (cp _ _ (implicit_copy_frame k hk)))

end P13.Diagnostics.ReachabilityDFA
