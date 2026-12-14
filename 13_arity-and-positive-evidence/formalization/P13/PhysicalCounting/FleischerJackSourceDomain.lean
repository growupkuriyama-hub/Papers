import P13.PhysicalCounting.FleischerJackRawSourceShape
import P13.PhysicalCounting.DiagnosticPositiveDimensions
import P13.PhysicalCounting.DiagnosticWidthGuardedTest
import P13.PhysicalCounting.DiagnosticWidthBank

/-! Source-specific domain guard. The start index is checked against
the literal state count (strictly), and the alphabet must be nonempty.
Both checks consume only one shared scratch column. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open TwoTrack.CommandLoop

def rangeColumnThen {C r : ℕ} (sizeCol candidate scratch : Fin C) (K : Source r 2) :=
  let D := vertexDriver sizeCol candidate scratch
  link (singleChoice (drive D) 2) (pad (Nat.le_succ r) K) (nodeExit vertexStop)
    (guardPC vertexFlag (fun _ => K.initial))

theorem range_column_then_iff {C r N : ℕ} (sizeCol candidate scratch : Fin C)
    (hDistinct : sizeCol≠scratch) (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let D := vertexDriver sizeCol candidate scratch
    let M := rangeColumnThen sizeCol candidate scratch K
    let start := mapConfig (leftPC (r:=r+1)) (driveStart D 0 i (b+1) t)
    ∃ u zs, Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ p,p≠scratch→column p zs=column p ws) ∧
      ((∃ as, BoundedTrace M x cap start as ∧ read (TwoTrack.step M x) start as=none) ↔
        value (column candidate ws)<value (column sizeCol ws) ∧
        ∃ as, BoundedTrace K x cap (bankAt K.initial i (b+1) u) as ∧
          read (TwoTrack.step K x) (bankAt K.initial i (b+1) u) as=none) := by
  let cap := b+1+C*ws.length
  let D := vertexDriver sizeCol candidate scratch
  let M := rangeColumnThen sizeCol candidate scratch K
  let start := mapConfig (leftPC (r:=r+1)) (driveStart D 0 i (b+1) t)
  obtain ⟨as,u,_,hS,hExit,hBank,hFrame⟩ := vertex_range_first_exit sizeCol candidate scratch hDistinct x i b t ws hl hRows hr
  let ok := decide (value (column candidate ws)<value (column sizeCol ws))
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
  refine ⟨u,vertexRows sizeCol candidate scratch ws,hBank,vertexRows_length ..,hL,hR,
    fun p hp => vertexRows_other sizeCol candidate scratch p hp ws,?_⟩
  have hEntry : (vertexFlag pc=true) ↔ value (column candidate ws)<value (column sizeCol ws) := by
    rw [hFlag]
    simp [ok]
  have hTest := (bounded_compile_from_iff M x cap start).symm.trans hCall
  simpa only [hEntry,bankAt] using hTest

def sourceDomainThen {r : ℕ} (K : Source r 2) :=
  rangeColumnThen initN initStartState widthScratch
    (positiveColumnThen initM initZero widthScratch K)

theorem source_domain_then_frame {r N : ℕ} (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hz : bankNumbers ws initZero=0)
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker) :
    let cap := b+1+128*ws.length
    ∃ u zs, Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ p,p≠widthScratch → column p zs=column p ws) ∧
      (BankAccepts (sourceDomainThen K) x cap i (b+1) t ↔
        bankNumbers ws initStartState<bankNumbers ws initN ∧ 0<bankNumbers ws initM ∧
          BankAccepts K x cap i (b+1) u) := by
  let cap := b+1+128*ws.length
  let B := positiveColumnThen initM initZero widthScratch K
  let A := sourceDomainThen K
  obtain ⟨u,ys,hy,hLen,hL,hR,hKeep,hTest⟩ :=
    range_column_then_iff initN initStartState widthScratch (by decide) B x i b t ws hl hRows hr
  have hZ : value (column initZero ys)=0 := (congrArg value (hKeep _ (by decide))).trans hz
  obtain ⟨v,zs,hz',hLen',hL',hR',hKeep',hPos⟩ :=
    positive_column_then_iff initM initZero widthScratch (by decide) K x i b u ys hZ hL hy (by rwa [hLen])
  rw [hLen] at hR' hPos
  rw [hKeep initM (by decide)] at hPos
  refine ⟨v,zs,hz',hLen'.trans hLen,hL',hR',fun p hp => (hKeep' p hp).trans (hKeep p hp),?_⟩
  have hp := hTest.trans (and_congr Iff.rfl hPos)
  simpa only [A,B,sourceDomainThen,BankAccepts,bankAt] using hp

end P13.Diagnostics.Indexed.PhysicalAdapter
