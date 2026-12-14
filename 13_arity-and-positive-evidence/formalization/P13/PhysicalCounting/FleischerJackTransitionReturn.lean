import P13.PhysicalCounting.FleischerJackAddressedTransition
import P13.PhysicalCounting.FleischerJackPackCell
import P13.PhysicalCounting.AlignedBankPhase
import P13.PhysicalPreparedQuery

/-! A literal transition lookup with repeatable initialization of
its four columns and a real rewind to the common payload-loop entry. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker rewindInput rewindConfig rewindExit)
open DiagnosticColumns

abbrev fjTransitionZero : Fin 128 := 120
abbrev fjTransitionWidth : Fin 128 := 121
abbrev fjTransitionOne : Fin 128 := 122

def fjTransitionRegister : Fin 4↪Fin 128 :=
  ⟨![fjTransitionZero,fjTransitionWidth,fjTransitionOne,fjNextStateColumn],by decide⟩

def fjTransitionCopies : List (Fin 128×Fin 128) :=
  [(initZero,fjTransitionZero),(initW,fjTransitionWidth),(108,fjTransitionOne),(initZero,fjNextStateColumn)]

def fjTransitionRead := addressedTransitionCall fjTransitionRegister
def fjTransitionReadEntry := markerEntry _ fjTransitionRead
def fjTransitionRewind :=
  link fjTransitionReadEntry rewindInput (markerEntryExit (addressedTransitionExit fjTransitionRegister)) (fun _ => 0)

def fjTransitionQuery :=
  (copyRoutine initZero fjTransitionCopies).thenCall ⟨_,fjTransitionRewind,secondExit rewindExit⟩

theorem fj_transition_query_first {n m : ℕ}
    (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) (p : Fin n) (a : Fin m)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=m) (hW : bankNumbers ws initW=tableBitWidth n)
    (hState : bankNumbers ws fjReadState=p.val) (hLet : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (h1 : bankNumbers ws 108=1)
    (hWF : tableBitWidth n<ws.length) (hFit : (encodeDfaSource d q₀ final).length<2^ws.length)
    (hL : t b=marker) (hData : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let cap := b+1+128*ws.length
    ∃ u zs debit, AlignedRun fjTransitionQuery x 0 (b+1) cap debit t u ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers zs fjNextStateColumn=(d p a).val ∧
      ∀ k,k≠fjSeekScratch → ¬DfaReadTemp k → k∉Set.range fjTransitionRegister →
        bankNumbers zs k=bankNumbers ws k := by
  let x := dfaSourceInput d q₀ final
  let cap := b+1+128*ws.length
  obtain ⟨tA,hRunA,hRowsA,hLA,hRA⟩ := copy_routine_first initZero fjTransitionCopies x 0 b t ws hL hData hR
  let wA := runCopies fjTransitionCopies ws
  have hLenA : wA.length=ws.length := runCopies_length _ _
  have hCol (r s : Fin 128) (h : copyOrigin fjTransitionCopies r=s) :
      bankNumbers wA r=bankNumbers ws s :=
    congrArg value ((runCopies_column fjTransitionCopies ws r).trans (congrArg (fun j => column j ws) h))
  have hColumns : ∀ k,k∉Set.range fjTransitionRegister → copyOrigin fjTransitionCopies k=k := by
    intro k hk
    have hne (i : Fin 4) : k≠fjTransitionRegister i := fun h => hk ⟨i,h.symm⟩
    have h0 : k≠fjTransitionZero := hne 0
    have h1 : k≠fjTransitionWidth := hne 1
    have h2 : k≠fjTransitionOne := hne 2
    have h3 : k≠fjNextStateColumn := hne 3
    simp [fjTransitionCopies,copyOrigin,h0,h1,h2,h3]
  have hOutside : ∀ k,¬DfaReadTemp (fjTransitionRegister k) := by unfold DfaReadTemp; decide
  have hSep : ∀ k,fjSeekScratch≠fjTransitionRegister k := by decide
  obtain ⟨as,u,zs,j,hRows,hLen,hLeft,hRight,hVal,_,hKeep,hE,hB⟩ :=
    dfa_addressed_transition_first fjTransitionRegister hOutside hSep d q₀ final p a 0 b tA wA
      ((hCol _ _ (by decide)).trans hN) ((hCol _ _ (by decide)).trans hM)
      ((hCol _ _ (by decide)).trans hW) ((hCol _ _ (by decide)).trans hState)
      ((hCol _ _ (by decide)).trans hLet) ((hCol _ _ (by decide)).trans hZ)
      ((hCol (fjTransitionRegister 0) initZero (by decide)).trans hZ)
      ((hCol (fjTransitionRegister 1) initW (by decide)).trans hW)
      ((hCol (fjTransitionRegister 2) 108 (by decide)).trans h1)
      ((hCol (fjTransitionRegister 3) initZero (by decide)).trans hZ)
      (hLenA.symm ▸ hWF) (hLenA.symm ▸ hFit) hLA hRowsA (by rwa [hLenA])
  rw [hLenA] at hB hRight
  have hc : b+1≤cap := by dsimp [cap]; omega
  obtain ⟨hEE,hBB⟩ := marker_entry_first fjTransitionRead
    (addressedTransitionExit fjTransitionRegister) x 0 b tA hc hE hB
  let fs := [0,0]++as
  let bs := List.replicate (j.val+1) (0 : Fin 1)
  let resume := fun (_ : Fin (virtualControls fjTransitionReadEntry)) => (0 : Fin 2)
  have hT := Counter.rewind_first_exit x j (b+1) u
  have hTB := rewind_bound x (rewindConfig 0 j (b+1) u) hc bs
  have hRest : ∀ s : Config (virtualControls fjTransitionReadEntry) (encodeDfaSource d q₀ final).length,
      (∃ pc,s=alignedAt pc j (b+1) u) → resumeConfig resume s=rewindConfig 0 j (b+1) u := by
    rintro _ ⟨pc,rfl⟩
    rfl
  let s : Config (virtualControls fjTransitionReadEntry) (encodeDfaSource d q₀ final).length := mapConfig (rightPC (q:=2)) (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
    (driveStart (liftDriver fjTransitionRegister blockDriver) 3 j (b+1) u))))
  have hEnter : resumeConfig resume s=rewindConfig 0 j (b+1) u := hRest s ⟨_,rfl⟩
  have hAll := linked_first_exit fjTransitionReadEntry rewindInput
    (markerEntryExit (addressedTransitionExit fjTransitionRegister)) rewindExit resume
    x (0 : Fin 1) hEE (hEnter.symm ▸ hT)
  obtain ⟨hAllB,_⟩ := hEE.chain_bounded fjTransitionReadEntry rewindInput
    (markerEntryExit (addressedTransitionExit fjTransitionRegister)) resume x (0 : Fin 1) hBB (hEnter.symm ▸ hTB)
  let A : AlignedRoutine := ⟨_,fjTransitionRewind,secondExit rewindExit⟩
  have hRun : AlignedRun A x 0 (b+1) cap (fs.length+1+bs.length) tA u :=
    ⟨⟨rightPC 1,fs++0::bs,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],hAllB,hAll⟩⟩
  refine ⟨u,zs,_,hRunA.then hRun,hRows,hLen.trans hLenA,hLeft,hRight,hVal,?_⟩
  intro k h1 h2 h3
  exact (hKeep k h1 h2 h3).trans (hCol _ _ (hColumns k h3))

end P13.Diagnostics.Indexed.PhysicalAdapter
