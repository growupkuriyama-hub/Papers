import P13.PhysicalCounting.FleischerJackRawCellFallback

/-! Successful range returns of the physical writer. This adds the
non-emitting same-bank handoff needed for serial range, width and
cell gates, regardless of which scratch value the comparison left. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

theorem source_range_check_first {C N : ℕ}
    (sizeCol candidate scratch : Fin C) (hDistinct : sizeCol≠scratch)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let A := sourceRangeCheck sizeCol candidate scratch
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)) (q : Fin (virtualControls A)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,k≠scratch→column k zs=column k ws) ∧
      (sourceRangeBad q=false ↔ value (column candidate ws)<value (column sizeCol ws)) ∧
      FirstExit A x sourceRangeExit (bankAt A.initial i b t) as (bankAt q i (b+1) u) ∧
      BoundedTrace A x cap (bankAt A.initial i b t) as := by
  let cap := b+1+C*ws.length
  let D := vertexDriver sizeCol candidate scratch
  let ok := decide (value (column candidate ws)<value (column sizeCol ws))
  let p := drivePC (C:=C) (vertexResult ok)
    ((Wide.codec C).symm (ready ((D.cmd (vertexResult ok)).src) ((D.cmd (vertexResult ok)).flag)))
  let f : Fin 2→Fin (4*Wide.size C) := fun _ => (drive D).initial
  obtain ⟨hGo,hGoB⟩ := fixed_advance_replay (C:=1) x i b 1 t 0 (by decide)
  obtain ⟨bs,u,_,hTrace,hExit,hData,hFrame⟩ :=
    vertex_range_first_exit sizeCol candidate scratch hDistinct x i b t ws hl hRows hr
  have hExit' : FirstExit (drive D) x (nodeExit vertexStop) (driveStart D 0 i (b+1) t)
      bs (bankAt p i (b+1) u) := hExit
  have hEntry : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=driveStart D 0 i (b+1) t := rfl
  have hb : b+1≤cap := Nat.le_add_right ..
  have hAll := linked_first_exit (fixedAdvance 1) (drive D) (advanceExit (C:=1)) (nodeExit vertexStop)
    f x (0 : Fin 1) hGo (hEntry.symm ▸ hExit')
  obtain ⟨hAllB,_⟩ := hGo.chain_bounded (fixedAdvance 1) (drive D) (advanceExit (C:=1))
    f x (0 : Fin 1) (hGoB.mono hb) (hEntry.symm ▸ hTrace)
  have hFlag (v : Bool) : vertexFlag (drivePC (C:=C) (vertexResult v)
      ((Wide.codec C).symm (ready ((D.cmd (vertexResult v)).src) ((D.cmd (vertexResult v)).flag))))=v := by
    cases v <;> simp [vertexFlag,drivePC,vertexResult]
  have hTag : sourceRangeBad (rightPC p)=false ↔ value (column candidate ws)<value (column sizeCol ws) := by
    simp [sourceRangeBad,rightPC,p,hFlag,ok]
  exact ⟨u,_,_,rightPC p,hData,vertexRows_length ..,(hFrame b (.inl le_rfl)).trans hl,
    (hFrame cap (.inr (by dsimp [cap]; omega))).trans hr,
    fun k hk => vertexRows_other sizeCol candidate scratch k hk ws,hTag,hAll,hAllB⟩

def retreatSourceWriter {r : ℕ} (K : SourceWriter r 1) :=
  linkWriter (silentSourceWriter (fixedRetreat 1)) K (advanceExit (C:=1)) (fun _ => K.machine.initial)

theorem retreat_source_writer_output {r N cap : ℕ} (K : SourceWriter r 1) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (hb : b+1≤cap)
    {bs : List (Fin 1)} {out : List Bool}
    (hB : BoundedTrace K.machine x cap (bankAt K.machine.initial i b t) bs)
    (hA : read (TwoTrack.step K.machine x) (bankAt K.machine.initial i b t) bs=none)
    (hO : emission (TwoTrack.step K.machine x) (K.outputAt x) (bankAt K.machine.initial i b t) bs=out) :
    let W := retreatSourceWriter K
    let p := bankAt W.machine.initial i (b+1) t
    ∃ as, BoundedTrace W.machine x cap p as ∧ read (TwoTrack.step W.machine x) p as=none ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as=out := by
  let A := fixedRetreat 1
  let W := retreatSourceWriter K
  let f : Fin 2→Fin r := fun _ => K.machine.initial
  obtain ⟨hE,hT⟩ := fixed_retreat_first x i b 1 t (0 : Fin 2) (by decide)
  have hEnter : resumeConfig f (bankAt (Fin.last 1) i b t)=bankAt K.machine.initial i b t := rfl
  obtain ⟨hAll,hRead⟩ := hE.chain_bounded A K.machine (advanceExit (C:=1)) f x (0 : Fin 1)
    (hT.mono hb) (hEnter.symm ▸ hB)
  have hAcc : read (TwoTrack.step W.machine x) (bankAt W.machine.initial i (b+1) t)
      (List.replicate 1 0++0::bs)=none := by
    change read (TwoTrack.step (link A K.machine (advanceExit (C:=1)) f) x)
      (mapConfig leftPC (bankAt 0 i (b+1) t)) _=none
    rw [hRead,hEnter,hA]
    rfl
  have hEmit := linked_emission (silentSourceWriter A) K (advanceExit (C:=1)) f x hE (0 : Fin 1) bs
  change _ = emission (TwoTrack.step A x) ((silentSourceWriter A).outputAt x)
    (bankAt A.initial i (b+1) t) (List.replicate 1 0) ++
    emission (TwoTrack.step K.machine x) (K.outputAt x) (resumeConfig f (bankAt (Fin.last 1) i b t)) bs at hEmit
  rw [silent_source_emission,hEnter,hO,List.nil_append] at hEmit
  exact ⟨_,hAll,hAcc,hEmit⟩

theorem source_range_good_output {C r N : ℕ}
    (sizeCol candidate scratch : Fin C) (hDistinct : sizeCol≠scratch) (K : SourceWriter r 1)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    (hGood : value (column candidate ws)<value (column sizeCol ws))
    (out : List Bool)
    (hK : ∀ u zs, Rows u (b+1) zs → zs.length=ws.length →
       u b=marker → u (b+1+C*ws.length)=marker →
       (∀ k,k≠scratch→column k zs=column k ws) →
       ∃ bs, BoundedTrace K.machine x (b+1+C*ws.length) (bankAt K.machine.initial i (b+1) u) bs ∧
         read (TwoTrack.step K.machine x) (bankAt K.machine.initial i (b+1) u) bs=none ∧
         emission (TwoTrack.step K.machine x) (K.outputAt x) (bankAt K.machine.initial i (b+1) u) bs=out) :
    let cap := b+1+C*ws.length
    let W := sourceRangeOutput sizeCol candidate scratch K
    let M := compileWriter W
    let start := encode (bankAt W.machine.initial i b t)
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=out) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=out) := by
  obtain ⟨u,zs,as,q,hData,hLen,hL,hR,hFrame,hFlag,hE,hB⟩ :=
    source_range_check_first sizeCol candidate scratch hDistinct x i b t ws hl hRows hr
  obtain ⟨bs,hTrace,hRead,hWord⟩ := hK u zs hData hLen hL hR hFrame
  exact fallback_verdict_good_trace (sourceRangeCheck sizeCol candidate scratch)
    sourceRangeExit sourceRangeBad K x hE hB (hFlag.mpr hGood) hTrace hRead hWord

def checkedAlphabetWriter {r : ℕ} (K : SourceWriter r 1) :=
  sourceRangeOutput initM initZero widthScratch (retreatSourceWriter K)

def checkedDomainWriter {r : ℕ} (K : SourceWriter r 1) :=
  sourceRangeOutput initN initStartState widthScratch (retreatSourceWriter (checkedAlphabetWriter K))

private abbrev PreparedWrite {q N : ℕ} (W : SourceWriter q 1) (x : Fin N→Bool)
    (cap : ℕ) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (out : List Bool) : Prop :=
  ∃ as, BoundedTrace W.machine x cap (bankAt W.machine.initial i b t) as ∧
    read (TwoTrack.step W.machine x) (bankAt W.machine.initial i b t) as=none ∧
    emission (TwoTrack.step W.machine x) (W.outputAt x) (bankAt W.machine.initial i b t) as=out

theorem checked_domain_writer_output {r N : ℕ} (K : SourceWriter r 1)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0) (out : List Bool)
    (hK : bankNumbers ws initStartState<bankNumbers ws initN → 0<bankNumbers ws initM →
      ∀ u zs, Rows u (b+1) zs → zs.length=ws.length →
        u b=marker → u (b+1+128*ws.length)=marker →
        (∀ k,k≠widthScratch→column k zs=column k ws) →
        PreparedWrite K x (b+1+128*ws.length) i b u out) :
    let cap := b+1+128*ws.length
    let U := checkedDomainWriter K
    let M := compileWriter U
    let start := encode (bankAt U.machine.initial i b t)
    let wanted := if (bankNumbers ws initStartState<bankNumbers ws initN ∧ 0<bankNumbers ws initM)
                  then out else malformedFallbackBits
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=wanted) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=wanted) := by
  let cap := b+1+128*ws.length
  let V := checkedAlphabetWriter K
  let W := retreatSourceWriter V
  have hb : b+1≤cap := Nat.le_add_right ..
  by_cases hStart : bankNumbers ws initStartState<bankNumbers ws initN
  · by_cases hm : 0<bankNumbers ws initM
    · simp only [hStart,hm,true_and,if_true]
      apply source_range_good_output initN initStartState widthScratch (by decide) W x i b t ws hl hRows hr hStart out
      intro u us hData hLen hL hR hFrame
      have hM : value (column initM us)=bankNumbers ws initM := congrArg value (hFrame _ (by decide))
      have hZ : value (column initZero us)=0 := (congrArg value (hFrame _ (by decide))).trans hz
      have hGood : value (column initZero us)<value (column initM us) := by rwa [hM,hZ]
      obtain ⟨⟨as,hB,hA,hW⟩,_⟩ :=
        source_range_good_output initM initZero widthScratch (by decide) (retreatSourceWriter K)
          x i b u us hL hData (by rwa [hLen]) hGood out (by
            intro v vs hData' hLen' hL' hR' hFrame'
            rw [hLen] at hR' ⊢
            have hFrame'' (k : Fin 128) (hk : k≠widthScratch) := (hFrame' k hk).trans (hFrame k hk)
            obtain ⟨cs,hB',hA',hO'⟩ := hK hStart hm v vs hData' (hLen'.trans hLen) hL' hR' hFrame''
            exact retreat_source_writer_output K x i b v hb hB' hA' hO')
      rw [hLen] at hB
      obtain ⟨bs,hB',hA',hW'⟩ := deterministic_binary_output_to_virtual V x
        (bankAt V.machine.initial i b u) as out hB hA hW
      exact retreat_source_writer_output V x i b u hb hB' hA' hW'
    · simp only [hStart,hm,and_false,if_false]
      apply source_range_good_output initN initStartState widthScratch (by decide) W x i b t ws hl hRows hr hStart
        malformedFallbackBits
      intro u us hData hLen hL hR hFrame
      have hM : value (column initM us)=bankNumbers ws initM := congrArg value (hFrame _ (by decide))
      have hZ : value (column initZero us)=0 := (congrArg value (hFrame _ (by decide))).trans hz
      have hBad : ¬value (column initZero us)<value (column initM us) := by rwa [hM,hZ]
      obtain ⟨⟨as,hB,hA,hW⟩,_⟩ :=
        malformed_range_writes_fallback initM initZero widthScratch (by decide) (retreatSourceWriter K)
          x i b u us hL hData (by rwa [hLen]) hBad
      rw [hLen] at hB
      obtain ⟨bs,hB',hA',hW'⟩ := deterministic_binary_output_to_virtual V x
        (bankAt V.machine.initial i b u) as malformedFallbackBits hB hA hW
      exact retreat_source_writer_output V x i b u hb hB' hA' hW'
  · simp only [hStart,false_and,if_false]
    exact malformed_range_writes_fallback initN initStartState widthScratch (by decide) W x i b t ws hl hRows hr hStart

end P13.Diagnostics.Indexed.PhysicalAdapter
