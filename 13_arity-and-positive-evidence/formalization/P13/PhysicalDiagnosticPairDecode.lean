import P13.PhysicalDiagnosticRawDecode
import P13.DiagnosticGuardFields

/-! Decode two running diagnostic ordinals in one physical bank,
preserving both outputs at return and all other register columns.
This supplies the prepared old/new fields for edge guards. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def fieldsRank {n m b : ℕ} (u : RunningFields n m b) :=
  runningRank u.1 u.2.1.pair.1 u.2.1.pair.2 u.2.1.2.1 u.2.1.a u.2.1.b
    u.2.2.1.1 u.2.2.1.2 u.2.2.2

def expectedFields {n m b : ℕ} (u : RunningFields n m b) : List ℕ×ℕ :=
  ([fieldValue u .fuel,fieldValue u .y,fieldValue u .x,fieldValue u .b,fieldValue u .a,
    fieldValue u .z,fieldValue u .q,fieldValue u .p],fieldValue u .phase)

def readyOrdinal {C n m b : ℕ} (layout : Fin 14↪Fin C) (u : RunningFields n m b)
    (ws : List (Row C)) : Prop :=
  value (column (layout 5) ws)=(fieldsRank u).val ∧
    ∀ k,k≠1 → k≠5 → value (column (layout k) ws)=diagnosticInput n m b 0 k

def readOrdinalFields {C : ℕ} (layout : Fin 14↪Fin C) (ws : List (Row C)) : List ℕ×ℕ :=
  diagnosticDigits (fun k => value (column (layout k) ws))

def ordinalFieldDebit {n m b : ℕ} (u : RunningFields n m b) (C width : ℕ) : ℕ :=
  (4*(C*width)+3)+1+
    (diagnosticModel n m b ((fieldsRank u).val-2) width).2*(4*(C*width)+3)

theorem field_ordinal_decode {C l n m b : ℕ} (layout : Fin 14↪Fin C) (two : Fin C)
    (u : RunningFields n m b) (x : Fin l→Bool) (i : Fin (l+2)) (origin : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hTwo : value (column two ws)=2)
    (hU : readyOrdinal layout u ws)
    (hL : t origin=marker) (hRows : Rows t (origin+1) ws) (hR : t (origin+1+C*ws.length)=marker) :
    ∃ s out, AlignedRun (rawDiagnosticRunning layout two) x i (origin+1) (origin+1+C*ws.length)
      (ordinalFieldDebit u C ws.length) t s ∧ Rows s (origin+1) out ∧ out.length=ws.length ∧
      readOrdinalFields layout out=expectedFields u ∧
      (∀ k : Fin C,k∉Set.range layout → column k out=column k ws) ∧
      s origin=marker ∧ s (origin+1+C*ws.length)=marker := by
  exact raw_diagnostic_running_first layout two i x origin t ws u.1 u.2.1.pair.1 u.2.1.pair.2
    u.2.1.2.1 u.2.1.a u.2.1.b u.2.2.1.1 u.2.2.1.2 u.2.2.2 hTwo hU.1 hU.2 hL hRows hR

theorem physical_running_pair_decode {C l n m b : ℕ}
    (left right : Fin 14↪Fin C) (two : Fin C) (u v : RunningFields n m b) (x : Fin l→Bool)
    (i : Fin (l+2)) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hDisjoint : Disjoint (Set.range left) (Set.range right))
    (hTwoOut : two∉Set.range left) (hTwo : value (column two ws)=2)
    (hU : readyOrdinal left u ws) (hV : readyOrdinal right v ws)
    (hL : t origin=marker) (hRows : Rows t (origin+1) ws) (hR : t (origin+1+C*ws.length)=marker) :
    ∃ s out, AlignedRun ((rawDiagnosticRunning left two).thenCall (rawDiagnosticRunning right two))
        x i (origin+1) (origin+1+C*ws.length) (ordinalFieldDebit u C ws.length+1+ordinalFieldDebit v C ws.length) t s ∧
      Rows s (origin+1) out ∧ out.length=ws.length ∧
      readOrdinalFields left out=expectedFields u ∧ readOrdinalFields right out=expectedFields v ∧
      (∀ k : Fin C,k∉Set.range left → k∉Set.range right → column k out=column k ws) ∧
      s origin=marker ∧ s (origin+1+C*ws.length)=marker := by
  obtain ⟨s,middle,hRun,hRows',hLen,hFields,hFrame,hLeft,hRight⟩ :=
    field_ordinal_decode left two u x i origin t ws hTwo hU hL hRows hR
  have hRFrame (p : Fin 14) : column (right p) middle=column (right p) ws :=
    hFrame _ (fun he => Set.disjoint_left.mp hDisjoint he ⟨p,rfl⟩)
  have hPrepared : readyOrdinal right v middle := by
    refine ⟨?_,?_⟩
    · rw [hRFrame]; exact hV.1
    · intro k h1 h5
      rw [hRFrame]
      exact hV.2 k h1 h5
  have hTwo' : value (column two middle)=2 := (congrArg value (hFrame two hTwoOut)).trans hTwo
  have hRight' : s (origin+1+C*middle.length)=marker := by rw [hLen]; exact hRight
  obtain ⟨z,out,hTail,hOut,hLen',hVFields,hOutside,hL',hR'⟩ :=
    field_ordinal_decode right two v x i origin s middle hTwo' hPrepared hLeft hRows' hRight'
  rw [hLen] at hTail hLen' hR'
  have hSame : (fun k : Fin 14 => value (column (left k) out))=
      fun k : Fin 14 => value (column (left k) middle) := by
    funext k
    rw [hOutside _ (fun he => Set.disjoint_left.mp hDisjoint ⟨k,rfl⟩ he)]
  refine ⟨z,out,hRun.then hTail,hOut,hLen',?_,hVFields,?_,hL',hR'⟩
  · unfold readOrdinalFields at hFields ⊢
    rw [hSame,hFields]
  · intro k hK hK'
    exact (hOutside k hK').trans (hFrame k hK)

end P13.Diagnostics.Indexed.PhysicalAdapter
