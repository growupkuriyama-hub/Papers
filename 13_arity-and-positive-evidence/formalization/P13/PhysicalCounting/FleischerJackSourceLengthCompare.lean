import P13.PhysicalCounting.FleischerJackSourceTotal

/-! Compare the literal raw length with the expected four-field
source length on the actual binary tape. The positive and negative
outcomes both have a bounded return with the same bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

private theorem compare_flag_numbers {C : ℕ} (a b : Fin C) (ws : List (Row C)) :
    (evaluate .compare a b false ws).1=false ↔ value (column a ws)=value (column b ws) := by
  rw [compare_flag]
  have hLen : (column a ws).length=(column b ws).length := by simp [column]
  constructor
  · exact fun h => congrArg value h.2
  · exact fun h => ⟨rfl,counter_value_unique hLen h⟩

private theorem compare_keeps_rows {C : ℕ} (a b : Fin C) (f : Bool) (ws : List (Row C)) :
    (evaluate .compare a b f ws).2=ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    have he : writeCol b (w b) w=w := by funext k; by_cases hk : k=b <;> simp [writeCol,hk]
    simp [evaluate,Register.cell,ih,he]

def alignedCompare {C : ℕ} (a b : Fin C) :=
  link (fixedAdvance 1) (Wide.program (c:=1) .compare a b false) (advanceExit (C:=1))
    (fun _ => (Wide.program (c:=1) .compare a b false).initial)

def alignedCompareExit {C : ℕ} : Fin (2+Wide.size C)→Bool := secondExit Wide.exit

def alignedCompareBad {C : ℕ} (p : Fin (2+Wide.size C)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr q => (Wide.doneFlag q).getD true

theorem aligned_compare_first {C N : ℕ} (a z : Fin C) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let M := alignedCompare a z
    ∃ (bad : Bool) (u : ℕ→Symbol) (as : List (Fin 1)) (p : Fin (virtualControls M)),
      Rows u (b+1) ws ∧ u b=marker ∧ u cap=marker ∧
      (bad=false ↔ value (column a ws)=value (column z ws)) ∧ alignedCompareBad p=bad ∧
      FirstExit M x alignedCompareExit (bankAt M.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace M x cap (bankAt M.initial i b t) as := by
  let cap := b+1+C*ws.length
  let Q := Wide.program (c:=1) .compare a z false
  let f := fun (_ : Fin 2) => Q.initial
  let bad := (evaluate .compare a z false ws).1
  obtain ⟨hGo,hGoB⟩ := fixed_advance_replay (C:=1) x i b 1 t (0 : Fin 2) rfl
  obtain ⟨cs,u,_,hExit,hReplay,hRows',hFrame⟩ :=
    bank_first_exit .compare a z false (0 : Fin 1) x i b t ws hl hRows hr
  have hEntry : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=
      Wide.active (Wide.ready a false) i (b+1) t := rfl
  have hAll := linked_first_exit (fixedAdvance 1) Q (advanceExit (C:=1)) Wide.exit f x
    (0 : Fin 1) hGo (hEntry.symm ▸ hExit)
  obtain ⟨hAllB,_⟩ := hGo.chain_bounded (fixedAdvance 1) Q (advanceExit (C:=1)) f x
    (0 : Fin 1) (hGoB.mono (Nat.le_add_right ..)) (hEntry.symm ▸ hReplay)
  rw [compare_keeps_rows] at hRows'
  exact ⟨bad,u,List.replicate 1 0++0::cs,rightPC ((Wide.codec C).symm (Wide.done bad)),
    hRows',(hFrame b (.inl le_rfl)).trans hl,(hFrame cap (.inr (by dsimp [cap]; omega))).trans hr,
    compare_flag_numbers a z ws,by simp [alignedCompareBad,rightPC],hAll,hAllB⟩

def sourceShapeDecisionPhase : BankPhase :=
  ⟨_,alignedCompare 0 totalCol,alignedCompareExit⟩

def sourceLengthDecision := sourceLengthBank.thenDo sourceShapeDecisionPhase

def sourceLengthBad (p : Fin sourceLengthDecision.controls) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr q => alignedCompareBad q

theorem source_length_decision_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0)
    (hFit : sourceExpectedLength (bankNumbers ws)<2^ws.length) :
    let cap := b+1+128*ws.length
    let M := sourceLengthDecision
    ∃ (bad : Bool) (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin M.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (bad=false ↔ bankNumbers ws 0=sourceExpectedLength (bankNumbers ws)) ∧ sourceLengthBad p=bad ∧
      (∀ r,¬SourceLengthTemp r → bankNumbers zs r=bankNumbers ws r) ∧
      FirstExit M.source x M.exit (bankAt M.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace M.source x cap (bankAt M.source.initial i b t) as := by
  let A := sourceLengthBank
  let D := sourceShapeDecisionPhase
  let f : Fin A.controls→Fin D.controls := fun _ => D.source.initial
  obtain ⟨u,zs,as,p,hData,hLen,hL,hR,hTotal,hKeep,hE,hB⟩ :=
    source_length_bank_first x i b t ws hl hRows hr hz hFit
  obtain ⟨bad,v,bs,q,hData',hL',hR',hSame,hFlag,hCheck,hCheckB⟩ :=
    aligned_compare_first (0 : Fin 128) totalCol x i b u zs hL hData (by rwa [hLen])
  change (bad=false ↔ bankNumbers zs 0=bankNumbers zs totalCol) at hSame
  rw [hKeep 0 (by unfold SourceLengthTemp; decide),hTotal] at hSame
  have hEntry : resumeConfig f (bankAt p i b u)=bankAt D.source.initial i b u := rfl
  rw [hLen] at hR' hCheckB
  have hAll := linked_first_exit A.source D.source A.exit D.exit f x (0 : Fin 1)
    hE (hEntry.symm ▸ hCheck)
  obtain ⟨hAllB,_⟩ := hE.chain_bounded A.source D.source A.exit f x (0 : Fin 1)
    hB (hEntry.symm ▸ hCheckB)
  exact ⟨bad,v,zs,as++0::bs,rightPC q,hData',hLen,hL',hR',hSame,
    (by simpa [sourceLengthBad,rightPC] using hFlag),hKeep,hAll,hAllB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
