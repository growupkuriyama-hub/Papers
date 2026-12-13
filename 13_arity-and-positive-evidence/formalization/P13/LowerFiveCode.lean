import P13.LowerPaddedOverlap
import P11.LowerEncodedMarkers

/-! Paper 13's actual five distinct source symbols and physical
code (two equal-width tags and the prescribed guarded marker). -/
namespace P13.Lower
open P11.FixedTyping P11.FixedTyping.LowerCodeWords P11.FixedTyping.LowerMarkerSync
open P11.FixedTyping.LowerEncodedMarkers (segment_lookup pow_lookup)
open FreeMonoid

set_option maxHeartbeats 700000

inductive Source where
  | leaf | full | closeFull | reduced | closeReduced
  deriving DecidableEq, Repr

variable {A : Type*}

def tag (a b : Word A) : Source → Word A
  | .leaf => a*a*a
  | .full => a*a*b
  | .closeFull => a*b*a
  | .reduced => a*b*b
  | .closeReduced => b*a*a

def payload (a xi : Word A) (x : Source) : Word A :=
  if x=.reduced then xi^a.length else a^xi.length

def code (a b xi : Word A) (x : Source) : Word A :=
  marker a b (2*xi.length+12)*tag a b x*payload a xi x*tag a b x

def width (a xi : Word A) := (2*xi.length+12+8+xi.length)*a.length

def encode (a b xi : Word A) (w : List Source) : Word A := (w.map (code a b xi)).prod

theorem tag_length {a b : Word A} (h : a.length=b.length) (x : Source) :
    (tag a b x).length=3*a.length := by
  cases x <;> simp only [tag,FreeMonoid.length_mul,←h] <;> omega

theorem payload_length (a xi : Word A) (x : Source) :
    (payload a xi x).length=xi.length*a.length := by
  unfold payload
  split <;> simp only [len_pow,Nat.mul_comm]

theorem code_length {a b xi : Word A} (h : a.length=b.length) (x : Source) :
    (code a b xi x).length=width a xi := by
  simp only [code,width,FreeMonoid.length_mul,marker_length h,tag_length h,payload_length,Nat.add_mul]
  omega

theorem encode_append (a b xi : Word A) (u v : List Source) :
    encode a b xi (u++v)=encode a b xi u*encode a b xi v := by
  simp only [encode,List.map_append,List.prod_append]

theorem encode_length {a b xi : Word A} (h : a.length=b.length) (w : List Source) :
    (encode a b xi w).length=w.length*width a xi := by
  induction w with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [encode,List.map_cons,List.prod_cons,FreeMonoid.length_mul,code_length h,List.length_cons,Nat.succ_mul]
    change width a xi+(encode a b xi xs).length=_
    rw [ih,Nat.add_comm]

theorem encode_split {a b xi : Word A} {w : List Source} {j : ℕ} (hj : j<w.length) :
    encode a b xi w=encode a b xi (w.take j)*code a b xi w[j]*encode a b xi (w.drop (j+1)) := by
  have he : w=w.take j++w[j]::w.drop (j+1) := by
    rw [←List.drop_eq_getElem_cons hj,List.take_append_drop]
  calc
    _ = encode a b xi (w.take j++w[j]::w.drop (j+1)) := congrArg (encode a b xi) he
    _ = _ := by rw [encode_append]; simp only [encode,List.map_cons,List.prod_cons,mul_assoc]

def read (a b xi P Q : Word A) (w : List Source) (i : ℕ) : Option A :=
  (P*encode a b xi w*Q).toList[i]?

theorem marked_code {a b xi P Q : Word A} (h : a.length=b.length) {w : List Source}
    {j : ℕ} (hj : j<w.length) :
    let q := P.length+a.length+j*width a xi
    let D := (2*xi.length+12)*a.length
    RepeatsAt (read a b xi P Q w) a q D ∧ BlockAt (read a b xi P Q w) b (q+D) := by
  let p := P*encode a b xi (w.take j)
  let r := 2*xi.length+12
  let tail := tag a b w[j]*payload a xi w[j]*tag a b w[j]*encode a b xi (w.drop (j+1))*Q
  have hp : p.length=P.length+j*width a xi := by
    simp only [p,FreeMonoid.length_mul,encode_length h,List.length_take,min_eq_left hj.le]
  have heWord : P*encode a b xi w*Q=p*b*a^r*b*tail := by
    rw [encode_split hj]
    simp only [p,tail,code,marker,r,mul_assoc]
  have hFit : (p*b).length=P.length+a.length+j*width a xi := by
    rw [FreeMonoid.length_mul,hp,←h]
    omega
  refine ⟨?_,?_⟩
  · intro i hi
    unfold read
    rw [heWord]
    have he : P.length+a.length+j*width a xi=(p*b).length := hFit.symm
    rw [he,mul_assoc ((p*b)*a^r) b,mul_assoc (p*b) (a^r)]
    have hA : i<(a^r).length := by rw [len_pow,Nat.mul_comm]; exact hi
    have hu := segment_lookup (p*b) (a^r) (b*tail) hA
    rw [pow_lookup a r hi] at hu
    simpa only [mul_assoc] using hu
  · intro i hi
    have he : (p*b*a^r).length=P.length+a.length+j*width a xi+r*a.length := by
      rw [FreeMonoid.length_mul,hFit,len_pow,Nat.mul_comm a.length r]
    unfold read
    rw [heWord,←he,mul_assoc (p*b*a^r) b]
    simpa only [mul_assoc] using segment_lookup (p*b*a^r) b tail hi

theorem recognizing_boundary {a b xi P Q : Word A} (h : a.length=b.length) (hne : a≠b)
    (hd : 0<a.length) (hPad : P.length+Q.length<xi.length*a.length)
    {w : List Source} (hw : w≠[]) {p : ℕ}
    (hr : RepeatsAt (read a b xi P Q w) a p ((2*xi.length+12)*a.length))
    (hb : BlockAt (read a b xi P Q w) b (p+(2*xi.length+12)*a.length)) :
    ∃ j<w.length, p=P.length+a.length+j*width a xi := by
  let s := P.length+a.length
  let r := 2*xi.length+12
  let D := r*a.length
  let k := width a xi
  let E := (xi.length+7)*a.length+Q.length
  have hn := List.length_pos_iff.mpr hw
  have hl : s+a.length ≤ D := by
    simp only [s,D,r,Nat.add_mul,Nat.mul_assoc]
    omega
  have hE : E+a.length ≤ D := by
    simp only [E,D,r,Nat.add_mul,Nat.mul_assoc]
    omega
  have hK : D ≤ k := by simp only [k,D,r,width,Nat.add_mul,Nat.mul_assoc]; omega
  have hGap : k+2*a.length ≤ 2*D := by
    simp only [k,D,r,width,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  have hLast : p+D ≤ (P*encode a b xi w*Q).length := by
    have hd' : 0<b.length := h ▸ hd
    have hh := hb 0 hd'
    have hB := List.getElem?_eq_getElem (l:=b.toList) hd'
    by_cases hc : p+D ≤ (P*encode a b xi w*Q).length
    · exact hc
    · have hL : (P*encode a b xi w*Q).toList.length ≤ p+D :=
        (Nat.lt_of_not_ge hc).le
      unfold read at hh
      rw [Nat.add_zero,List.getElem?_eq_none hL,hB] at hh
      cases hh
  have hTotal : (P*encode a b xi w*Q).length=s+(w.length-1)*k+D+E := by
    rw [FreeMonoid.length_mul,FreeMonoid.length_mul,encode_length h]
    change P.length+w.length*k+Q.length=_
    have he : w.length*k=(w.length-1)*k+k := by
      have hW : w.length-1+1=w.length := Nat.sub_add_cancel hn
      conv_lhs => rw [←hW]
      rw [Nat.add_mul,Nat.one_mul]
    rw [he]
    simp only [s,D,r,k,width,E,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [hTotal] at hLast
  obtain ⟨j,hj,t,hp,ht,hq,hqt⟩ := padded_full_block_overlap hn hd hl hE hK hGap hLast
  obtain ⟨hR,hB⟩ := marked_code (P:=P) (Q:=Q) (xi:=xi) h hj
  exact ⟨j,hj,marker_starts_agree_of_overlap h hne hr hR hb hB hp hq ht hqt⟩

end P13.Lower
