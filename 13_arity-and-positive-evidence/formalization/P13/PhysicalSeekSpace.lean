import P13.PhysicalSourceRead

/-! The binary input reader stays within its delimited address
register at every phase, not merely at the return configuration.
At the right marker the control may only rewind, scan, or wait
with a completed observation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Counter

abbrev SeekPC := Fin (2+(5+4))

def safePC (p : SeekPC) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr s => match finSumFinEquiv.symm s with
    | .inl j => decide (j=scanPC)
    | .inr _ => true

def insideOp : Op (2+(5+4)) → Bool
  | .next p _ _ .right => safePC p
  | _ => true

def delimiterOp : Op (2+(5+4)) → Bool
  | .next _ _ _ .right => false
  | .next p a _ .stay => (a==marker) && safePC p
  | .next _ a _ .left => a==marker
  | _ => true

private theorem inside_finite :
    ∀ (p : SeekPC) (x : Fin 4) (a b : Bool),
      insideOp (absoluteSeek.action p (tagSymbol x) (a,b) 0)=true := by decide

private theorem delimiter_finite :
    ∀ (p : SeekPC) (x : Fin 4),
      (safePC p && !delimiterOp (absoluteSeek.action p (tagSymbol x) marker 0))=false := by decide

theorem absolute_inside (p : SeekPC) (x : InputSymbol) (d : Symbol) (a : Fin 1) :
    insideOp (absoluteSeek.action p x d a)=true := by
  have ha : a=0 := Subsingleton.elim _ _
  subst a
  rw [←tagSymbol_roundtrip x]
  exact inside_finite p _ d.1 d.2

theorem absolute_delimiter (p : SeekPC) (x : InputSymbol) (a : Fin 1) (hp : safePC p=true) :
    delimiterOp (absoluteSeek.action p x marker a)=true := by
  have ha : a=0 := Subsingleton.elim _ _
  subst a
  have h := delimiter_finite p (symbolPC x)
  rw [tagSymbol_roundtrip,hp,Bool.true_and] at h
  cases hs : delimiterOp (absoluteSeek.action p x marker 0) <;> simp_all

def SeekBound (R : ℕ) {n : ℕ} : Config (2+(5+4)) n → Prop
  | some (some (p,_,j,t)) => j≤R ∧ t R=marker ∧ (j=R → safePC p=true)
  | _ => True

theorem seekBound_head (R : ℕ) {n : ℕ} (p : Config (2+(5+4)) n) (h : SeekBound R p) :
    head p≤R := by
  rcases p with _|(_|⟨_,_,_,_⟩)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact h.1

theorem absolute_preserves {n R : ℕ} (input : Fin n→Bool) (p : Config (2+(5+4)) n)
    (a : Fin 1) (h : SeekBound R p) : SeekBound R (TwoTrack.step absoluteSeek input p a) := by
  rcases p with _|(_|⟨p,i,j,t⟩)
  · trivial
  · trivial
  obtain ⟨hle,hmark,hpc⟩ := h
  have hIn := absolute_inside p (readInput input i) (t j) a
  simp only [TwoTrack.step]
  split
  · trivial
  · trivial
  · rename_i u d di dj hOp
    split
    · rename_i i' j' hi hj
      change j'≤R ∧ put t j d R=marker ∧ (j'=R → safePC u=true)
      by_cases hEq : j=R
      · have hD := absolute_delimiter p (readInput input i) a (hpc hEq)
        have ht : t j=marker := hEq ▸ hmark
        rw [←ht,hOp] at hD
        cases dj with
        | right => simp [delimiterOp] at hD
        | stay =>
          simp only [moveNat,Option.some.injEq] at hj
          subst j'
          simp only [delimiterOp,Bool.and_eq_true,beq_iff_eq] at hD
          exact ⟨hle,by simp [put,hEq,hD.1],fun _ => hD.2⟩
        | left =>
          simp only [delimiterOp,beq_iff_eq] at hD
          by_cases hz : j=0
          · simp [moveNat,hz] at hj
          · simp only [moveNat,hz,if_false,Option.some.injEq] at hj
            exact ⟨by omega,by simp [put,hEq,hD],by omega⟩
      · have hWrite : put t j d R=marker := by simp [put,Ne.symm hEq,hmark]
        cases dj with
        | right =>
          simp only [moveNat,Option.some.injEq] at hj
          exact ⟨by omega,hWrite,fun _ => by simpa [hOp,insideOp] using hIn⟩
        | stay =>
          simp only [moveNat,Option.some.injEq] at hj
          exact ⟨by omega,hWrite,by omega⟩
        | left =>
          by_cases hz : j=0
          · simp [moveNat,hz] at hj
          · simp only [moveNat,hz,if_false,Option.some.injEq] at hj
            exact ⟨by omega,hWrite,by omega⟩
    · trivial

theorem absolute_bounded_trace {n R : ℕ} (input : Fin n→Bool) (p : Config (2+(5+4)) n)
    (h : SeekBound R p) (as : List (Fin 1)) : BoundedTrace absoluteSeek input R p as := by
  induction as generalizing p with
  | nil => exact .nil (seekBound_head R p h)
  | cons a as ih => exact .cons (seekBound_head R p h) (ih _ (absolute_preserves input p a h))

private theorem within_prefix {q c n k : ℕ} {M : Program q c} {x : Fin n→Bool}
    {p : UnboundedState q n} {a b : List (Fin c)}
    (h : Within M x k p (a++b)) : Within M x k p a := by
  induction a generalizing p with
  | nil => cases h with
    | nil hb => exact .nil hb
    | cons hb _ => exact .nil hb
  | cons a w ih => cases h with
    | cons hp h => exact .cons hp (ih h)

private theorem unit_word (a : List (Fin 1)) : a=List.replicate a.length 0 := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    have hb : b=0 := Subsingleton.elim _ _
    rw [hb,List.length_cons,List.replicate_succ,←ih]

theorem absolute_binary_bounded {n b R : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (t : ℕ→Symbol)
    (hb : b+1≤R) (ht : t R=marker) (as : List (Fin 1)) :
    Within (compile absoluteSeek) x (2*R+1) (encode (mapConfig leftPC (rewindConfig 0 i (b+1) t))) as := by
  let p : Config (2+(5+4)) n := mapConfig leftPC (rewindConfig 0 i (b+1) t)
  have hp : SeekBound R p := ⟨hb,ht,fun _ => by decide⟩
  have H := (absolute_bounded_trace x p hp as).expand
  have he : expand as=as++List.replicate (3*as.length) 0 := by
    have z := unit_word (expand as)
    rw [expand_length,show 4*as.length=as.length+3*as.length by omega,List.replicate_add,←unit_word as] at z
    exact z
  exact within_prefix (he ▸ H)

end P13.Diagnostics.Indexed.PhysicalAdapter
