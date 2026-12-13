import P13.LowerFiveCode

/-! The only marked symbol is the reduced opening. The closing
reduced symbol has the same value as the other unmarked tokens. -/
namespace P13.Lower
open P11.FixedTyping P11.FixedTyping.LowerCodeWords P11.FixedTyping.LowerMarkerSync
open P11.FixedTyping.LowerEncodedMarkers (segment_lookup pow_lookup)
open FreeMonoid

variable {A M : Type*} [Monoid M]

private theorem idempotent_pow {e : M} (he : e*e=e) {n : ℕ} (hn : 0<n) : e^n=e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => exact pow_one _
  | succ m ih => rw [pow_succ,ih (Nat.succ_pos _),he]

theorem code_value (s : Word A →* M) {a b xi : Word A} {e k : M}
    (ha : s a=e) (hb : s b=e) (hx : s xi=k)
    (he : e*e=e) (hk : k*k=k) (hek : e*k=k) (hke : k*e=k)
    (hd : 0<a.length) (ht : 0<xi.length) (x : Source) :
    s (code a b xi x)=if x=.reduced then k else e := by
  have hp : 0<2*xi.length+12 := by omega
  cases x <;> simp [code,marker,tag,payload,ha,hb,hx,
    idempotent_pow he hp,idempotent_pow he ht,idempotent_pow hk hd,he,hek,hke]

theorem encode_value (s : Word A →* M) {a b xi : Word A} {e k : M}
    (hcode : ∀ x, s (code a b xi x)=if x=.reduced then k else e)
    (he : e*e=e) (hk : k*k=k) (hek : e*k=k) (hke : k*e=k)
    (w : List Source) :
    s (encode a b xi w)=if w=[] then 1 else if .reduced∈w then k else e := by
  induction w with
  | nil => simp [encode]
  | cons x xs ih =>
    have hc : encode a b xi (x::xs)=code a b xi x*encode a b xi xs := rfl
    rw [hc,map_mul,hcode,ih]
    by_cases hX : x=.reduced
    · subst x
      by_cases hN : xs=[] <;> by_cases hM : .reduced∈xs <;> simp_all [hk,hek,hke]
    · have hY : .reduced≠x := fun h => hX h.symm
      by_cases hN : xs=[] <;> by_cases hM : .reduced∈xs <;> simp_all [he,hk,hek,hke]

/-- The physical statement of 6.2: an occurrence of the word
a^r*b in the padded encoding starts at a displayed run. -/
theorem boundary_word {a b xi P Q u v : Word A} {w : List Source}
    (he : a.length=b.length) (hne : a≠b) (hd : 0<a.length)
    (hPad : P.length+Q.length<xi.length*a.length) (hw : w≠[])
    (hWord : P*encode a b xi w*Q=u*a^(2*xi.length+12)*b*v) :
    ∃ j<w.length, u.length=P.length+a.length+j*width a xi := by
  let r := 2*xi.length+12
  apply recognizing_boundary he hne hd hPad hw
  · intro i hi
    unfold read
    rw [hWord,mul_assoc (u*a^r) b,mul_assoc u (a^r)]
    have hI : i<(a^r).length := by rw [len_pow,Nat.mul_comm]; exact hi
    have h := segment_lookup u (a^r) (b*v) hI
    rw [pow_lookup a r hi] at h
    simpa only [mul_assoc] using h
  · intro i hi
    unfold read
    rw [hWord,mul_assoc (u*a^r) b]
    have h := segment_lookup (u*a^r) b v hi
    rw [FreeMonoid.length_mul,len_pow,Nat.mul_comm a.length r] at h
    simpa only [mul_assoc] using h

end P13.Lower
