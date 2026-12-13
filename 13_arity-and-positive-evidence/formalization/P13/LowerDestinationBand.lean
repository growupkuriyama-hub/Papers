import P13.LowerPaddedCoordinates
import P13.LowerBandCuts

/-! Recover the entire original varying source band in another
occurrence of its literal factor. The first and last incomplete
tokens are reconstructed from opposite tags after synchronization. -/
namespace P13.Lower
open P11.FixedTyping.LowerMarkerSync
open P11.FixedTyping.LowerEncodedMarkers (segment_lookup)
open FreeMonoid

variable {A : Type*}

set_option maxHeartbeats 700000

theorem recover_destination_band {a b xi P Q L R p x y z q t : Word A}
    {xs ys w : List Source} (he : a.length=b.length) (hne : a≠b) (hd : 0<a.length)
    (hPad : P.length+Q.length<xi.length*a.length) (hw : w≠[])
    (hX : 3 ≤ xs.length) (hY : 3 ≤ ys.length)
    (hFirst : xs[0]'(by omega)≠ys[0]'(by omega))
    (hLast : xs[xs.length-1]'(by omega)≠ys[ys.length-1]'(by omega))
    (hU : L*encode a b xi xs*R=p*x*z) (hV : L*encode a b xi ys*R=p*y*z)
    (hW : P*encode a b xi w*Q=q*x*t) :
    ∃ l r, w=l++xs++r ∧ q.length+L.length=p.length+(P*encode a b xi l).length := by
  let d := a.length
  let r := 2*xi.length+12
  let k := width a xi
  let u := L.length+k+d
  let front := (r+5)*d
  change P.length+Q.length<xi.length*d at hPad
  have eK : k=(r+8+xi.length)*d := rfl
  have hf := common_prefix_stops he hne (show 0<xs.length by omega)
    (show 0<ys.length by omega) hFirst hU hV
  have hb := common_suffix_stops he hne (show 0<xs.length by omega)
    (show 0<ys.length by omega) hLast hU hV
  change p.length<L.length+front at hf
  change z.length<R.length+3*d at hb
  have hLen := congrArg FreeMonoid.length hU
  simp only [length_mul,encode_length he] at hLen
  change L.length+xs.length*k+R.length=p.length+x.length+z.length at hLen
  have hWL := congrArg FreeMonoid.length hW
  simp only [length_mul,encode_length he] at hWL
  change P.length+w.length*k+Q.length=q.length+x.length+t.length at hWL
  have hFront : P.length+front<k := by rw [eK]; simp only [front,Nat.add_mul] at *; omega
  have hBack : Q.length+3*d<k := by rw [eK]; simp only [Nat.add_mul] at *; omega
  have hPu : p.length ≤ u := by
    have heF : front ≤ k := by rw [eK]; simp only [front,Nat.add_mul]; omega
    dsimp only [u]
    omega
  have hUend : u+r*d+d ≤ p.length+x.length := by
    have hK3 : 3*k ≤ xs.length*k := Nat.mul_le_mul_right _ hX
    rw [show 3*k=k+k+k by omega] at hK3
    have hK : r*d+5*d ≤ k := by rw [eK]; simp only [Nat.add_mul]; omega
    dsimp only [u]
    omega
  let δ := u-p.length
  have hδ : p.length+δ=u := Nat.add_sub_of_le hPu
  have reads_equal (i : ℕ) (hi : i<x.length) :
      read a b xi L R xs (p.length+i)=read a b xi P Q w (q.length+i) := by
    unfold read
    rw [hU,hW,segment_lookup p x z hi,segment_lookup q x t hi]
  obtain ⟨hm,hg⟩ := marked_code (P:=L) (Q:=R) (xi:=xi) he (w:=xs) (j:=1) (by omega)
  have hCoord : L.length+a.length+1*width a xi=u := by
    simp only [u,k,d,Nat.one_mul]
    omega
  rw [hCoord] at hm hg
  have hM : RepeatsAt (read a b xi L R xs) a u (r*d) := hm
  have hG : BlockAt (read a b xi L R xs) b (u+r*d) := hg
  have hMR : RepeatsAt (read a b xi P Q w) a (q.length+δ) (r*d) := by
    intro i hi
    have h := reads_equal (δ+i) (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc,hδ] at h
    exact h.symm.trans (hM i hi)
  have hGR : BlockAt (read a b xi P Q w) b (q.length+δ+r*d) := by
    intro i hi
    have h : i<d := by change i<a.length; rwa [he]
    have hEq := reads_equal (δ+r*d+i) (by omega)
    simp only [←Nat.add_assoc,hδ] at hEq
    exact hEq.symm.trans (hG i hi)
  obtain ⟨j,hj,hJE⟩ := recognizing_boundary he hne hd hPad hw hMR hGR
  change q.length+δ=P.length+d+j*k at hJE
  have hMark : q.length+L.length+(k+d)=p.length+P.length+(j*k+d) := by
    dsimp only [u] at hδ
    omega
  obtain ⟨i,_,hFit,hShift⟩ := destination_band (front:=front) (back:=3*d) (e:=x.length) (span:=xs.length) (n:=w.length)
    hf.le hFront (by omega) hBack (by omega) hMark
  let l := w.take i
  let m := (w.drop i).take xs.length
  let tail := w.drop (i+xs.length)
  have hL : l.length=i := by simp only [l,List.length_take,min_eq_left (show i ≤ w.length by omega)]
  have hMlen : m.length=xs.length := by
    simp only [m,List.length_take,List.length_drop,min_eq_left (show xs.length ≤ w.length-i by omega)]
  have hSplit : w=l++m++tail := by
    dsimp only [l,m,tail]
    rw [List.append_assoc,←List.drop_drop, List.take_append_drop,List.take_append_drop]
  let left := P*encode a b xi l
  let right := encode a b xi tail*Q
  have hLenLeft : left.length=P.length+i*k := by
    simp only [left,length_mul,encode_length he,hL,k]
  have hW' : left*encode a b xi m*right=q*x*t := by
    rw [←hW]
    conv_rhs => rw [hSplit]
    simp only [left,right,encode_append,mul_assoc]
  have hShift' : q.length+L.length=p.length+left.length := by rwa [hLenLeft]
  have hM' : xs=m := by
    apply clipped_band_injective he hne hd hMlen (by omega : 2 ≤ xs.length)
      (lo:=p.length-L.length) (hi:=xs.length*k-3*d) (by change p.length-L.length ≤ front; omega) le_rfl
    intro a' hlo hhi
    have ha : a'<(encode a b xi xs).length := by rw [encode_length he]; exact hhi.trans_le (Nat.sub_le _ _)
    have ha' : a'<(encode a b xi m).length := by rwa [encode_length he,hMlen,←encode_length he]
    have hCut : p.length ≤ L.length+a' := by omega
    let v := L.length+a'-p.length
    have hv : v<x.length := by omega
    have hx1 := segment_lookup L (encode a b xi xs) R ha
    have hx2 := segment_lookup left (encode a b xi m) right ha'
    have hx := segment_lookup p x z hv
    have hy := segment_lookup q x t hv
    have h1 : p.length+v=L.length+a' := Nat.add_sub_of_le hCut
    have h2 : q.length+v=left.length+a' := by dsimp only [v]; omega
    rw [hU] at hx1
    rw [hW'] at hx2
    rw [h1] at hx
    rw [h2] at hy
    exact hx1.symm.trans (hx.trans (hy.symm.trans hx2))
  exact ⟨l,tail,hM'.symm ▸ hSplit,hShift'⟩

end P13.Lower
