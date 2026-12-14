import P13.PhysicalUnpackFields
import P13.PhysicalInitHandoff

/-! Strip the two reserved terminal codes and decode an actual
active ordinal held in a register. Geometry, divisors and initial
scratch values remain explicit preparation hypotheses. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev UnpackRankSize := Wide.size 10+(2+UnpackSize)

def dropRankOffset : Source (Wide.size 10) 1 := program .subtract 1 2 false

def enterUnpack : Source (2+UnpackSize) 1 :=
  link (fixedAdvance 1) unpackFields advanceExit (fun _ => unpackFields.initial)

def unpackRank : Source UnpackRankSize 1 :=
  link dropRankOffset enterUnpack exit (fun _ => enterUnpack.initial)

def unpackRankExit : Fin UnpackRankSize→Bool := secondExit (secondExit unpackExit)

theorem strip_rank_offset_first {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 10))
    (hTwo : value (column 1 ws)=2) (hOrdinal : 2≤value (column 2 ws))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+10*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 10)),
      as.length≤4*(10*ws.length)+2 ∧
      BoundedTrace dropRankOffset x (b+1+10*ws.length) (Wide.active (ready 1 false) i (b+1) t) as ∧
      FirstExit dropRankOffset x exit (Wide.active (ready 1 false) i (b+1) t) as
        (Wide.active (done false) i b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column 2 out)=value (column 2 ws)-2 ∧
      (∀ p,p≠2→column p out=column p ws) ∧ u b=marker ∧ u (b+1+10*ws.length)=marker := by
  let Q := evaluate .subtract (1 : Fin 10) 2 false ws
  have hValues := subtract_value (1 : Fin 10) 2 false ws
  change value (column 2 Q.2)+value (column 1 ws)+Register.bit false=
    value (column 2 ws)+2^ws.length*Register.bit Q.1 at hValues
  have hFit : value (column 2 Q.2)<2^ws.length := by
    simpa only [Q,eval_length] using column_value_fits 2 Q.2
  have hF : Q.1=false := by
    cases hh : Q.1
    · rfl
    · simp only [hh,hTwo,Register.bit,Bool.false_eq_true,if_false,if_true,Nat.add_zero,Nat.mul_one] at hValues
      omega
  have hv : value (column 2 Q.2)=value (column 2 ws)-2 := by
    simp only [hF,hTwo,Register.bit,Bool.false_eq_true,if_false,Nat.add_zero,Nat.mul_zero] at hValues
    omega
  obtain ⟨as,u,hA,hE,hS,hR,hFrame⟩ :=
    bank_first_exit .subtract (1 : Fin 10) 2 false (0 : Fin 1) x i b t ws hl hw hr
  change FirstExit dropRankOffset x exit (Wide.active (ready 1 false) i (b+1) t) as
    (Wide.active (done Q.1) i b u) at hE
  rw [hF] at hE
  refine ⟨as,u,Q.2,hA,hS,hE,hR,eval_length ..,hv,(fun p hp => other_column .subtract 1 2 p false ws hp),
    (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr⟩

theorem unpack_active_rank_first {q n k : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 10)) (s : Fin q) (I : Fin (n+2))
    (J : Fin (k+1)) (word : Fin (2^(k+1)))
    (hOne : value (column 0 ws)=1) (hTwo : value (column 1 ws)=2)
    (hOrdinal : value (column 2 ws)=(activeRank s I J word).val)
    (hW : value (column 3 ws)=2^(k+1)) (hJ : value (column 4 ws)=k+1) (hI : value (column 5 ws)=n+2)
    (h6 : value (column 6 ws)=0) (h7 : value (column 7 ws)=0) (h8 : value (column 8 ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+10*ws.length)=marker) :
    let raw := (activeRank s I J word).val-2
    let r₁ := raw/2^(k+1)
    let r₂ := r₁/(k+1)
    let cap := b+1+10*ws.length
    let start := mapConfig leftPC (Wide.active (ready (1 : Fin 10) false) i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 10)),
      as.length≤(4*(10*ws.length)+2)+3+
        ((4*r₁+2)*(4*(10*ws.length)+3)+1+
          ((4*r₂+2)*(4*(10*ws.length)+3)+1+(4*s.val+2)*(4*(10*ws.length)+3))) ∧
      BoundedTrace unpackRank x cap start as ∧
      FirstExit unpackRank x unpackRankExit start as
        (mapConfig rightPC (mapConfig rightPC
          (mapConfig rightPC (mapConfig rightPC (driveStart unpackInputHead 4 i (b+1) u))))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 2 out)=word.val ∧ value (column 6 out)=J.val ∧
      value (column 7 out)=I.val ∧ value (column 8 out)=s.val := by
  let cap := b+1+10*ws.length
  have hActive : 2≤value (column 2 ws) := by rw [hOrdinal,activeRank_value]; omega
  obtain ⟨as,t₁,u₁,hA,hAS,hAE,hRows,hLen,hRaw,hKeep,hLeft,hRight⟩ :=
    strip_rank_offset_first x i b t ws hTwo hActive hl hw hr
  rw [hOrdinal] at hRaw
  have hRight' : t₁ (b+1+10*u₁.length)=marker := by rw [hLen]; exact hRight
  obtain ⟨bs,u,out,hB,hBS,hBE,hR,hLen',hWord,hWork,hInput,hState⟩ :=
    unpack_fields_first x i b t₁ u₁ s I J word
      (by rw [hKeep 0 (by decide),hOne]) hRaw (by rw [hKeep 3 (by decide),hW])
      (by rw [hKeep 4 (by decide),hJ]) (by rw [hKeep 5 (by decide),hI])
      (by rw [hKeep 6 (by decide),h6]) (by rw [hKeep 7 (by decide),h7])
      (by rw [hKeep 8 (by decide),h8]) hLeft hRows hRight'
  rw [hLen] at hB hBS
  obtain ⟨hMove,hMoveS⟩ := fixed_advance_replay x i b 1 t₁ (0 : Fin 2) rfl
  let up₁ := fun (_ : Fin 2) => unpackFields.initial
  have hUp₁ : resumeConfig up₁ (advanceAt (Fin.last 1) i (b+1) t₁)=
      mapConfig leftPC (driveStart unpackWord 0 i (b+1) t₁) := rfl
  obtain ⟨hTail,_⟩ := hMove.chain_bounded (fixedAdvance 1) unpackFields advanceExit up₁
    x (0 : Fin 1) (hMoveS.mono (l:=cap) (by dsimp [cap]; omega)) (hUp₁.symm ▸ hBS)
  have hTailE := linked_first_exit (fixedAdvance 1) unpackFields advanceExit unpackExit up₁
    x (0 : Fin 1) hMove (hUp₁.symm ▸ hBE)
  let up₂ := fun (_ : Fin (Wide.size 10)) => enterUnpack.initial
  have hUp₂ : resumeConfig up₂ (Wide.active (done false) i b t₁)=
      mapConfig leftPC (advanceAt 0 i b t₁) := rfl
  obtain ⟨hAll,_⟩ := hAE.chain_bounded dropRankOffset enterUnpack exit up₂ x (0 : Fin 1)
    hAS (hUp₂.symm ▸ hTail)
  have hAllE := linked_first_exit dropRankOffset enterUnpack exit (secondExit unpackExit) up₂
    x (0 : Fin 1) hAE (hUp₂.symm ▸ hTailE)
  refine ⟨as++0::(0::0::bs),u,out,?_,hAll,hAllE,hR,hLen'.trans hLen,hWord,hWork,hInput,hState⟩
  simp only [List.length_append,List.length_cons]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
