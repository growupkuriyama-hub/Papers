import P13.DiagonalSourceReplay
import P13.VirtualBatchPlan
import P13.Stage5OrderedBatch

/-! A full batch of selected actual source sites: the collected
code, its strict literal shortening, and the minimum-ideal
consequence of the typed minimum. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] {G : BinaryCFG N A}
variable {X Z : N} {p : Parse G X}

namespace DiagonalSites
variable {a : PosWord A} {pre post : List A} {R U : ℕ} (g : DiagonalSites p a pre R U)

set_option maxHeartbeats 1400000 in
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
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let m := n+1
  change 0<m at hm
  change j<g.frames.length/(m+2) at hJ
  let q := g.atPos
  let first := j*(m+2)+1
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
    unfold first; have : n+1=m := rfl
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
    have h1 := (hInside (1+k) (by omega) (by unfold m; omega)).2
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
  have commute (x y : Fin g.frames.length) (h : x<y) :
      WordDist G.lang (w*a.val^(g.q y-g.q x)) (a.val^(g.q y-g.q x)*w) :=
    g.padded_distance_commutes s hSub idem hWord hUR outer hZ short (d-g.width) x y h
  have hBase : WordDist G.lang (w*a.val^d) (a.val^d*w) := by
    obtain ⟨x,y,hxy,he⟩ := hGet
    exact he ▸ commute x y hxy
  have hComm (k : ℕ) (hk : k<n) :
      let D := q (first+(k+1))-q (first+k)
      WordDist G.lang (w*a.val^D) (a.val^D*w) := by
    let x : Fin g.frames.length := ⟨first+k,hAt k hk.le⟩
    let y : Fin g.frames.length := ⟨first+(k+1),hAt _ hk⟩
    have hx : q (first+k)=g.q x := dif_pos x.isLt
    have hy : q (first+(k+1))=g.q y := dif_pos y.isLt
    dsimp only
    rw [hx,hy]
    exact commute x y (show x.val<y.val by dsimp [x,y]; omega)
  let atFirst : Fin g.frames.length := ⟨first,by simpa only [Nat.add_zero] using hAt 0 (Nat.zero_le _)⟩
  have hPad := g.padding (i:=atFirst) s idem
  have hAbs : extendTyping s a.val*extendTyping s w=extendTyping s w := by
    unfold w
    rw [map_mul,←mul_assoc,extendTyping_pos,extendTyping_pos,←WithOne.coe_mul,hPad.1]
  let l := q first-d
  let r (k : ℕ) := q (first+k)+d
  let ds := batchDistances q first n
  let u := d+(ds.map (·-d)).sum
  have hCommAll : ∀ k, k=d ∨ k∈ds →
      WordDist G.lang (w*a.val^k) (a.val^k*w) := by
    intro k hk
    rcases hk with rfl|hk
    · exact hBase
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
      obtain ⟨v,hv,hEq⟩ := List.mem_range'.mp hi
      simp only [Nat.one_mul] at hEq
      rw [hEq]
      simpa only [Nat.add_assoc] using hComm v hv
  obtain ⟨c,_hOrdered,dist,hType,hSpan',_hSave,len⟩ :=
    Stage5.ordered_batch_change a g.z.val hWord atFrame q g.alt hw hStart hFrames hCon
      g.hShort (extendTyping s) hAbs hCommAll
  have ty : extendTyping s (FreeMonoid.ofList c.factor)=extendTyping s code := by
    simpa only [code,m,map_pow] using hType
  have span : r n=l+u+(n+1)*d := by
    change r n-l=u+(n+1)*d at hSpan'
    have hlr : l≤r n := by
      have hPre := batch_length_identity q first d n hCon
      change q first+n*d+(ds.map (·-d)).sum=q (first+n) at hPre
      dsimp only [r,l]
      omega
    omega
  let v : VirtualBatch p a pre d m code :=
    ⟨l,r n,by omega,⟨u,⟨c,a.val^u*code,dist⟩,rfl,by unfold m; omega⟩⟩
  refine ⟨v,rfl,?_,c,len,ty⟩
  change q (first+n)+d=q (j*(m+2)+m)+d
  rw [show first+n=j*(m+2)+m by unfold first m; omega]

end DiagonalSites
end P13.OneHole
