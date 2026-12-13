import P13.DiagonalActualBatch
import P13.DiagonalCollectedName
import P13.DiagonalMinimalImage

/-! The common collected name in the full batches has minimum rank.
The witness is an actual strict graft in a shortest typed parse. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] {G : BinaryCFG N A}
variable {X Z : N} {p : Parse G X}

namespace DiagonalSites
variable {a : PosWord A} {pre post : List A} {R U : ℕ} (g : DiagonalSites p a pre R U)

theorem actual_batch_rank (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) (hSub : SubOne G.lang s)
    (best : p.typedShortest (extendTyping s)) (idem : s a*s a=s a)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hUR : 3*U≤R) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) {d : ℕ} (hw : g.width≤d)
    (hMin : ∀ i j : Fin g.frames.length, i<j → d≤g.q j-g.q i)
    (hGet : ∃ i j : Fin g.frames.length, i<j ∧ g.q j-g.q i=d)
    (many : (Fintype.card S).factorial+2≤g.frames.length) :
    let m := (Fintype.card S).factorial
    ∃ z : PosWord A, z.val=(g.z.val*a.val^(d-g.width))^m ∧
      z.val.length<m*d*a.val.length ∧ s a*s z=s z ∧ s z∈K.carrier := by
  let m := (Fintype.card S).factorial
  have hm : 0<m := Nat.factorial_pos _
  have hd : 0<d := g.hWidth.trans_le hw
  let i0 : Fin g.frames.length := ⟨0, by omega⟩
  obtain ⟨hL,hRight⟩ := g.padding (i:=i0) s idem
  obtain ⟨z,hWordZ,hLen,hId,hAbsL,hAbsR⟩ :=
    diagonal_collected_name s a g.z d g.width hw g.hShort hL hRight
  change z.val=(g.z.val*a.val^(d-g.width))^m at hWordZ
  have hBatch : 0<g.frames.length/(m+2) := Nat.div_pos many (by omega)
  obtain ⟨v,hStart,hStop,c,hShort,hType⟩ :=
    g.actual_batch s hSub idem hWord hUR outer hZ short hw hm hMin hGet hBatch
  obtain ⟨_,hEnd,_,hSpan,_⟩ :=
    full_batch_positions g.atPos hm (fun i hi => g.atPos_spacing hi hMin) hBatch
  have hJ : 0*m+0+m+1<g.frames.length := by omega
  have hHi : batchHi g.atPos m d 0≤3*U := by
    have hJ' : 0*(m+2)+m+1<g.frames.length := by simpa using hJ
    have hw := (g.hFit ⟨0*(m+2)+m+1,hJ'⟩).2
    change batchHi g.atPos m d 0≤g.atPos (0*(m+2)+m+1) at hEnd
    rw [DiagonalSites.atPos,dif_pos hJ'] at hEnd
    omega
  let l := pre.length+v.start*a.val.length
  let r := pre.length+v.stop*a.val.length
  have hlr : l≤r := Nat.add_le_add_left (Nat.mul_le_mul_right _ v.aligned) _
  have hFits : v.stop≤R := (hStop.le.trans hHi).trans hUR
  have hr : r≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right a.val.length hFits) _).trans (Nat.le_add_right _ _)
  have hWidth : 0<v.stop-v.start := by
    change (m+1)*d≤batchHi g.atPos m d 0-batchLo g.atPos m d 0 at hSpan
    rw [←hStart,←hStop] at hSpan
    exact (Nat.mul_pos (by omega) hd).trans_le hSpan
  have hPrev : (ParseChange.unchanged p l r).factor=powerWord a.val.toList (v.stop-v.start) := by
    have hsum : v.start+(v.stop-v.start)=v.stop := Nat.add_sub_of_le v.aligned
    have h := unchanged_aligned_power p pre a.val.toList post R v.start (v.stop-v.start)
        hWord (by rwa [hsum])
    rw [hsum] at h
    exact h
  have hOld : extendTyping s (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)=(s a : WithOne S) := by
    rw [hPrev,powerWord_ofList,FreeMonoid.ofList_toList,map_pow,extendTyping_pos]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hWidth.ne'
    rw [hj,pow_succ]
    exact absorbed_pow_left (by rw [←WithOne.coe_mul,idem]) j
  have hNew : extendTyping s (FreeMonoid.ofList c.factor)=(s z : WithOne S) := by
    rw [hType,←hWordZ,extendTyping_pos]
  have hLen' : c.factor.length<r-l := by
    dsimp only [l,r]
    rw [Nat.add_sub_add_left,←Nat.sub_mul]
    exact hShort
  exact ⟨z,hWordZ,hLen,hAbsL,collected_type_of_strict_graft K s onto hF best short c hlr hr
    idem hId hAbsL hAbsR hOld hNew hLen'⟩

end DiagonalSites
end P13.OneHole
