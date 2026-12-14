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
  have shortW : w.length<d*a.val.length := by
    unfold w
    rw [FreeMonoid.length_mul,word_length_pow]
    rw [show d*a.val.length=g.width*a.val.length+(d-g.width)*a.val.length by
      rw [←Nat.add_mul,Nat.add_sub_of_le hw]]
    exact Nat.add_lt_add_right g.hShort _
  let atFirst : Fin g.frames.length := ⟨first,by simpa only [Nat.add_zero] using hAt 0 (Nat.zero_le _)⟩
  have hPad := g.padding (i:=atFirst) s idem
  have hAbs : extendTyping s a.val*extendTyping s w=extendTyping s w := by
    unfold w
    rw [map_mul,←mul_assoc,extendTyping_pos,extendTyping_pos,←WithOne.coe_mul,hPad.1]
  let l := q first-d
  let r (k : ℕ) := q (first+k)+d
  -- One literal witness, with its independent type, shortening and semantic form.
  have run (k : ℕ) (hk : k≤n) :
      ∃ u : ℕ, ∃ c : ParseChange p (pre.length+l*a.val.length) (pre.length+r k*a.val.length),
        d≤u ∧ r k=l+u+(k+1)*d ∧
        (FreeMonoid.ofList c.factor).length<(r k-l)*a.val.length ∧
        extendTyping s (FreeMonoid.ofList c.factor)=extendTyping s (w^(k+1)) ∧
        WordDist G.lang (FreeMonoid.ofList c.factor) (a.val^u*w^(k+1)) := by
    induction k with
    | zero =>
      obtain ⟨hL,hR,hZ',hFit⟩ := hFrames 0 hk
      obtain ⟨site,hS⟩ := guard_end_with_old_copies a g.z.val hWord (atFrame (first+0))
        g.alt hZ' hw hFit hL hR
      have he : l+d=q (first+0) := Nat.sub_add_cancel hStart
      have lo : pre.length+l*a.val.length≤(atFrame (first+0)).lo := by
        rw [hL]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      have hi : (atFrame (first+0)).lo≤pre.length+r 0*a.val.length := by
        rw [hL]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
      let old := ParseChange.unchanged p (pre.length+l*a.val.length) (atFrame (first+0)).lo
      have ho : old.factor=powerWord a.val.toList d := by
        have h := unchanged_aligned_power p pre a.val.toList post R l d hWord (by rw [he]; omega)
        rw [he] at h
        unfold old
        rw [hL]
        exact h
      refine ⟨d,old.append site lo hi,le_rfl,by rw [Nat.one_mul,he],?_⟩
      simp only [ParseChange.factor_append,FreeMonoid.ofList_append,ho,powerWord_ofList,
        FreeMonoid.ofList_toList,hS,pow_one]
      change (a.val^d*w).length<_ ∧ extendTyping s (a.val^d*w)=_ ∧ WordDist _ _ _
      refine ⟨?_,?_,.refl _⟩
      · rw [FreeMonoid.length_mul,word_length_pow,show r 0-l=d+d by unfold r; omega,Nat.add_mul]
        exact Nat.add_lt_add_left shortW _
      · rw [map_mul,map_pow,absorbed_pow_left hAbs, Nat.zero_add,pow_one]
    | succ k ih =>
      obtain ⟨u,c,hu,span,len,ty,dist⟩ := ih (by omega)
      obtain ⟨hL,hR,hZ',hFit⟩ := hFrames (k+1) hk
      have gap := hCon k hk
      have le := Nat.add_le_add_left (Nat.mul_le_mul_right a.val.length
        (show l≤r k by omega)) pre.length
      obtain ⟨e,he⟩ := extend_between_guards a g.z.val hWord (atFrame (first+(k+1)))
        g.alt hZ' hw gap hFit hL hR le c
      let D := q (first+(k+1))-q (first+k)
      have hD : d≤D := by unfold D; omega
      have step : r (k+1)=r k+(D-d)+d := by unfold r D; omega
      refine ⟨u+(D-d),e,by omega,by rw [step,Nat.succ_mul]; omega,?_⟩
      rw [he]
      change (FreeMonoid.ofList c.factor*a.val^(D-d)*w).length<_ ∧
        extendTyping s (FreeMonoid.ofList c.factor*a.val^(D-d)*w)=_ ∧ WordDist _ _ _
      refine ⟨?_,?_,((dist.append_right _).append_right _).trans
        (collect_shift a.val w hu hD hBase (hComm k hk))⟩
      · rw [FreeMonoid.length_mul,FreeMonoid.length_mul,word_length_pow,
          show r (k+1)-l=r k-l+(D-d)+d by omega,Nat.add_mul (r k-l+(D-d)) d a.val.length,
          Nat.add_mul (r k-l) (D-d) a.val.length]
        exact Nat.add_lt_add (Nat.add_lt_add_right len _) shortW
      · rw [map_mul,map_mul,ty,map_pow (extendTyping s) a.val,mul_assoc,
          absorbed_pow_left hAbs, pow_succ w (k+1),map_mul _ (w^(k+1)) w]
  obtain ⟨u,c,_,span,len,ty,dist⟩ := run n le_rfl
  let v : VirtualBatch p a pre d m code :=
    ⟨l,r n,by omega,⟨u,⟨c,a.val^u*code,dist⟩,rfl,by unfold m; omega⟩⟩
  refine ⟨v,rfl,?_,c,len,ty⟩
  change q (first+n)+d=q (j*(m+2)+m)+d
  rw [show first+n=j*(m+2)+m by unfold first m; omega]

end DiagonalSites
end P13.OneHole
