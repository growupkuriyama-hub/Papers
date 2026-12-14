import P13.PhysicalCounting.TwoTrackGuardedCall
import P13.PhysicalCounting.TwoTrackVertexRange

/-! A positive-dimension gate for an aligned shape bank. Each
comparison is a real copy/subtract with zero as candidate. The
failure arm rejects, and the successful arm only writes scratch. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open TwoTrack.CommandLoop

def positiveColumnThen {C r : ℕ} (col zero scratch : Fin C) (K : Source r 2) :=
  let D := vertexDriver col zero scratch
  link (singleChoice (drive D) 2) (pad (Nat.le_succ r) K) (nodeExit vertexStop)
    (guardPC vertexFlag (fun _ => K.initial))

theorem positive_column_then_iff {C r N : ℕ} (col zero scratch : Fin C)
    (hDistinct : col≠scratch) (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column zero ws)=0)
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let D := vertexDriver col zero scratch
    let M := positiveColumnThen col zero scratch K
    let start := mapConfig (leftPC (r:=r+1)) (driveStart D 0 i (b+1) t)
    ∃ u zs, Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ p,p≠scratch→column p zs=column p ws) ∧
      ((∃ as, BoundedTrace M x cap start as ∧ read (TwoTrack.step M x) start as=none) ↔
        0<value (column col ws) ∧
        ∃ as, BoundedTrace K x cap (some (some (K.initial,i,b+1,u))) as ∧
          read (TwoTrack.step K x) (some (some (K.initial,i,b+1,u))) as=none) := by
  let cap := b+1+C*ws.length
  let D := vertexDriver col zero scratch
  let M := positiveColumnThen col zero scratch K
  let start := mapConfig (leftPC (r:=r+1)) (driveStart D 0 i (b+1) t)
  obtain ⟨as,u,_,hS,hExit,hBank,hFrame⟩ := vertex_range_first_exit col zero scratch hDistinct x i b t ws hl hRows hr
  rw [hZero] at hExit
  let ok := decide (0<value (column col ws))
  let pc := drivePC (C:=C) (vertexResult ok)
    ((Wide.codec C).symm (ready ((D.cmd (vertexResult ok)).src) ((D.cmd (vertexResult ok)).flag)))
  have hEnd : FirstExit (drive D) x (nodeExit vertexStop) (driveStart D 0 i (b+1) t)
      as (some (some (pc,i,b+1,u))) := hExit
  have hFlagAux (bit : Bool) : vertexFlag (drivePC (C:=C) (vertexResult bit)
      ((Wide.codec C).symm (ready ((D.cmd (vertexResult bit)).src) ((D.cmd (vertexResult bit)).flag))))=bit := by
    cases bit <;> simp [vertexFlag,drivePC,vertexResult]
  have hFlag : vertexFlag pc=ok := hFlagAux ok
  have hCall := compiled_guarded_call_iff (drive D) K (nodeExit vertexStop) vertexFlag
    (fun _ => K.initial) x hEnd hS
  have hL := (hFrame b (.inl le_rfl)).trans hl
  have hR := (hFrame cap (.inr (by dsimp [cap]; omega))).trans hr
  refine ⟨u,vertexRows col zero scratch ws,hBank,vertexRows_length ..,hL,hR,
    fun p hp => vertexRows_other col zero scratch p hp ws,?_⟩
  have hEntry : (vertexFlag pc=true) ↔ 0<value (column col ws) := by rw [hFlag]; simp [ok]
  have hTest := (bounded_compile_from_iff M x cap start).symm.trans hCall
  simpa only [hEntry] using hTest

def positiveDimensionsThen {C r : ℕ} (nCol mCol wCol zero scratch : Fin C) (K : Source r 2) :=
  positiveColumnThen nCol zero scratch
    (positiveColumnThen mCol zero scratch (positiveColumnThen wCol zero scratch K))

theorem positive_dimensions_then_iff {C r N : ℕ} (nCol mCol wCol zero scratch : Fin C)
    (hn : nCol≠scratch) (hm : mCol≠scratch) (hw : wCol≠scratch) (hz : zero≠scratch)
    (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column zero ws)=0)
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let M := positiveDimensionsThen nCol mCol wCol zero scratch K
    let start : Config (4*Wide.size C+(4*Wide.size C+(4*Wide.size C+(r+1)+1)+1)) N :=
      some (some (M.initial,i,b+1,t))
    ∃ u zs, Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ p,p≠scratch→column p zs=column p ws) ∧
      ((∃ as, BoundedTrace M x cap start as ∧ read (TwoTrack.step M x) start as=none) ↔
        (0<value (column nCol ws) ∧ 0<value (column mCol ws) ∧ 0<value (column wCol ws)) ∧
        ∃ as, BoundedTrace K x cap (some (some (K.initial,i,b+1,u))) as ∧
          read (TwoTrack.step K x) (some (some (K.initial,i,b+1,u))) as=none) := by
  let W := positiveColumnThen wCol zero scratch K
  let M := positiveColumnThen mCol zero scratch W
  obtain ⟨uN,wsN,hRowsN,hLenN,hLN,hRN,hKeepN,hGateN⟩ :=
    positive_column_then_iff nCol zero scratch hn M x i b t ws hZero hl hRows hr
  have hzN := (congrArg value (hKeepN zero hz)).trans hZero
  obtain ⟨uM,wsM,hRowsM,hLenM,hLM,hRM,hKeepM,hGateM⟩ :=
    positive_column_then_iff mCol zero scratch hm W x i b uN wsN hzN hLN hRowsN (by rwa [hLenN])
  have hzM := (congrArg value (hKeepM zero hz)).trans hzN
  obtain ⟨uW,wsW,hRowsW,hLenW,hLW,hRW,hKeepW,hGateW⟩ :=
    positive_column_then_iff wCol zero scratch hw K x i b uM wsM hzM hLM hRowsM (by rwa [hLenM])
  rw [hLenN,congrArg value (hKeepN mCol hm)] at hGateM
  rw [hLenM,hLenN,congrArg value (hKeepM wCol hw),congrArg value (hKeepN wCol hw)] at hGateW
  have hT := hGateN.trans (and_congr Iff.rfl (hGateM.trans (and_congr Iff.rfl hGateW)))
  refine ⟨uW,wsW,hRowsW,hLenW.trans (hLenM.trans hLenN),hLW,by rwa [hLenM,hLenN] at hRW,?_,?_⟩
  · exact fun p hp => (hKeepW p hp).trans ((hKeepM p hp).trans (hKeepN p hp))
  · simpa only [and_assoc] using hT

end P13.Diagnostics.Indexed.PhysicalAdapter
