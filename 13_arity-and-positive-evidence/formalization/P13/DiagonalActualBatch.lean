import P13.DiagonalSourceReplay
import P13.VirtualBatchPlan

/-! A full batch of selected actual source sites: the collected
code, its strict literal shortening, and the minimum-ideal
consequence of the typed minimum. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] {G : BinaryCFG N A}
variable {X Z : N} {p : Parse G X}

namespace DiagonalSites
variable {a : PosWord A} {pre post : List A} {R U : ℕ} (g : DiagonalSites p a pre R U)

omit [Fintype S] in
theorem actual_batch (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (idem : s a*s a=s a) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hUR : 3*U≤R) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) {d m j : ℕ} (hw : g.width≤d) (hm : 0<m)
    (hMin : ∀ i j : Fin g.frames.length, i<j → d≤g.q j-g.q i)
    (hGet : ∃ i j : Fin g.frames.length, i<j ∧ g.q j-g.q i=d)
    (hJ : j<g.frames.length/(m+2)) :
    let q := g.atPos
    let code := (g.z.val*a.val^(d-g.width))^m
    ∃ v : VirtualBatch p a pre d m code,
      v.start=batchLo q m d j ∧ v.stop=batchHi q m d j ∧
      ∃ c : ParseChange p (pre.length+v.start*a.val.length) (pre.length+v.stop*a.val.length),
        c.factor.length<(v.stop-v.start)*a.val.length ∧
        extendTyping s (FreeMonoid.ofList c.factor)=extendTyping s code := by
  let q := g.atPos
  let first := j*(m+2)+1
  let n := m-1
  let w := g.z.val*a.val^(d-g.width)
  let code := w^m
  have hN : 0<g.frames.length := by
    have hh := Nat.div_pos_iff.mp (show 0<g.frames.length/(m+2) from (Nat.zero_le _).trans_lt hJ)
    omega
  have hNE : g.frames≠[] := List.length_pos_iff.mp hN
  let atFrame := g.atFrame hNE
  have hGap (k : ℕ) (hk : k+1<g.frames.length) : q k+d≤q (k+1) := g.atPos_spacing hk hMin
  obtain ⟨hLo,hHi,hFirst,hSpan,hInside⟩ := full_batch_positions q hm hGap hJ
  have hStart : d≤q first := by dsimp only [first]; omega
  have hEnd : j*(m+2)+m+1<g.frames.length := by
    have h := (Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hJ)).trans
      (Nat.div_mul_le_self g.frames.length (m+2))
    rw [Nat.succ_mul] at h
    omega
  have hAt (k : ℕ) (hk : k≤n) : first+k<g.frames.length := by
    dsimp only [first,n] at hk ⊢
    omega
  have hFrames (k : ℕ) (hk : k≤n) :
      (atFrame (first+k)).lo=pre.length+q (first+k)*a.val.length ∧
      (atFrame (first+k)).hi=pre.length+(q (first+k)+g.width)*a.val.length ∧
      paddedReplacement (atFrame (first+k)).frame g.alt=g.z.val.toList ∧
      q (first+k)+d≤R := by
    let i : Fin g.frames.length := ⟨first+k,hAt k hk⟩
    have hF : atFrame (first+k)=g.frames[i.val] := dif_pos (hAt k hk)
    have hQ : q (first+k)=g.q i := dif_pos (hAt k hk)
    rw [hF,hQ]
    refine ⟨g.hLeft i,g.hRight i,g.hWord i,?_⟩
    have h1 := (hInside (1+k) (by omega) (by dsimp only [n] at hk; omega)).2
    have h2 := hHi
    let i' : Fin g.frames.length := ⟨j*(m+2)+m+1,hEnd⟩
    have hh : q (j*(m+2)+m+1)=g.q i' := dif_pos hEnd
    rw [hh] at h2
    change g.q i+d≤R
    rw [←hQ]
    have he : j*(m+2)+(1+k)=first+k := by dsimp only [first]; omega
    rw [he] at h1
    have hU := (g.hFit i').2
    omega
  have hCon (k : ℕ) (hk : k<n) : q (first+k)+d≤q (first+(k+1)) := by
    simpa only [Nat.add_assoc] using hGap (first+k) (by have := hAt (k+1) (by omega); omega)
  have hComm (D : ℕ) (hD : D=d ∨ D∈batchDistances q first n) :
      WordDist G.lang (w*a.val^D) (a.val^D*w) := by
    rcases hD with he | hD
    · obtain ⟨i,j,hij,h⟩ := hGet
      rw [he,←h]
      exact g.padded_distance_commutes s hSub idem hWord hUR outer hZ short (d-g.width) i j hij
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hD
      obtain ⟨v,hv,he⟩ := List.mem_range'.mp hk
      simp only [Nat.one_mul] at he
      subst k
      let i : Fin g.frames.length := ⟨first+v,hAt v hv.le⟩
      let j : Fin g.frames.length := ⟨first+v+1,by have := hAt (v+1) (by omega); omega⟩
      have hx : q (first+v)=g.q i := dif_pos i.isLt
      have hy : q (first+v+1)=g.q j := dif_pos j.isLt
      rw [hx,hy]
      exact g.padded_distance_commutes s hSub idem hWord hUR outer hZ short (d-g.width) i j
        (Nat.lt_succ_self _)
  obtain ⟨c,hc⟩ := literal_batch_replay a g.z.val hWord atFrame q g.alt hw hStart hFrames hCon
  obtain ⟨bc⟩ := batch_code a g.z.val hWord atFrame q g.alt hw hStart hFrames hCon hComm
  let l := q first-d
  let r := q (first+n)+d
  have hn : n+1=m := by dsimp only [n]; omega
  have hEnd' : first+n=j*(m+2)+m := by dsimp only [first,n]; omega
  have hSpan' : l≤r := by
    have h1 : d≤q first := hStart
    have h2 := accumulated_spacing q hGap (i:=first) n (hAt n le_rfl)
    dsimp only [l,r]
    omega
  let v : VirtualBatch p a pre d (n+1) (w^(n+1)) :=
    ⟨l,r,hSpan',bc⟩
  let castBatch {u v : ℕ} (hh : u=v) : VirtualBatch p a pre d u (w^u) → VirtualBatch p a pre d v (w^v) :=
    fun x => cast (congrArg (fun k => VirtualBatch p a pre d k (w^k)) hh) x
  have cast_coords {u v : ℕ} (hh : u=v) (x : VirtualBatch p a pre d u (w^u)) :
      (castBatch hh x).start=x.start ∧ (castBatch hh x).stop=x.stop := by
    cases hh
    exact ⟨rfl,rfl⟩
  let v' : VirtualBatch p a pre d m code := castBatch hn v
  have hv : v'.start=l ∧ v'.stop=r := cast_coords hn v
  refine ⟨v',hv.1,hv.2.trans (by unfold r batchHi; rw [hEnd']),?_⟩
  have hCasta : pre.length+l*a.val.length=pre.length+v'.start*a.val.length :=
    congrArg (fun k => pre.length+k*a.val.length) hv.1.symm
  have hCastb : pre.length+r*a.val.length=pre.length+v'.stop*a.val.length :=
    congrArg (fun k => pre.length+k*a.val.length) hv.2.symm
  have cast_factor {a a' b b' : ℕ} (ha : a=a') (hb : b=b') (c : ParseChange p a b) :
      (ha ▸ hb ▸ c : ParseChange p a' b').factor=c.factor := by cases ha; cases hb; rfl
  let change' : ParseChange p (pre.length+v'.start*a.val.length) (pre.length+v'.stop*a.val.length) :=
    hCasta ▸ hCastb ▸ c
  have hLit : change'.factor=c.factor := cast_factor hCasta hCastb c
  refine ⟨change',?_,?_⟩
  · have hShort := collected_batch_strict a.val g.z.val hw g.hShort (batchDistances q first n)
    have hLen : (batchDistances q first n).length=n := by simp [batchDistances]
    rw [hLen] at hShort
    have hSpan : d+((batchDistances q first n).map (·-d)).sum+(n+1)*d=r-l := by
      have h := batch_length_identity q first d n hCon
      dsimp only [r,l]
      rw [Nat.add_mul,Nat.one_mul]
      omega
    rw [hSpan,←hc] at hShort
    rw [hLit,hv.1,hv.2]
    exact hShort
  · let atFirst : Fin g.frames.length := ⟨first,by simpa only [Nat.add_zero] using hAt 0 (Nat.zero_le _)⟩
    have hPad := g.padding (i:=atFirst) s idem
    have hAbs : extendTyping s a.val*extendTyping s w=extendTyping s w := by
      change extendTyping s a.val*extendTyping s (g.z.val*a.val^(d-g.width))=_
      rw [map_mul,←mul_assoc,extendTyping_pos,extendTyping_pos,←WithOne.coe_mul,hPad.1]
    rw [hLit,hc,collected_batch_type (extendTyping s) _ _ _ _ hAbs]
    simp only [batchDistances,List.length_map,List.length_range',w,code,map_pow]
    rw [hn]

end DiagonalSites
end P13.OneHole
