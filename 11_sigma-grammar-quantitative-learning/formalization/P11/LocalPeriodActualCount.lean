import P11.LocalPeriodRecordRigidity

/-! The compact record count on actual accepted permutations,
using both balanced parse cuts and literal rather than nominal
exchange. -/

namespace P11.FixedTyping.Interchange.Literal.GrammarCut

open P11.FixedTyping.LocalPeriod FreeMonoid BinaryCFG

variable {N A M : Type*} [Fintype N] [Monoid M] {G : BinaryCFG N A}
variable {a z : FreeMonoid A} {s : FreeMonoid A →* M}

structure AcceptedCut {m : ℕ} (G : BinaryCFG N A)
    (word : Fin m → List A) (l r : List A) (xs : List (Fin m)) (t : ℕ) where
  X : N
  Y : N
  u : ℕ
  v : ℕ
  data : Data G X word l r xs Y u v
  init : X∈G.initial
  lower : t≤data.cut.body.mid.length
  upper : data.cut.body.mid.length≤2*t

namespace AcceptedCut

variable {m t : ℕ} {word : Fin m → List A} {l r : List A} {xs : List (Fin m)}

omit [Fintype N] in
theorem exists_of_accept (h : ofList (l++render word xs++r)∈G.lang)
    (hWord : ∀ i, 0<(word i).length) (ht : 0<t) (hm : xs.length=3*t) :
    Nonempty (AcceptedCut G word l r xs t) := by
  obtain ⟨X,hX,p,hp⟩ := h
  have hLiteral := congrArg toList hp
  simp only [toList_ofList] at hLiteral
  obtain ⟨Y,u,v,d,hl,hu⟩ := exists_three_way_cut l r xs p hLiteral (fun i _ => hWord i) ht hm
  exact ⟨⟨X,Y,u,v,d,hX,hl,hu⟩⟩

def stamp (k : AcceptedCut G word l r xs t) {E C : ℕ}
    (hl : l.length≤E) (hr : r.length<E) (hf : ∀ i, (word i).length≤C) :
    N×BoundedCutTag m E C×BoundedCutTag m E C :=
  (k.Y,boundTag k.data.cut.leftTag (leftTag_fits k.data.cut hl hf),
    boundTag k.data.cut.rightTag (rightTag_fits k.data.cut hr hf))

def three (k : AcceptedCut G word l r xs t) : List (Fin m)×List (Fin m)×List (Fin m) :=
  (k.data.cut.body.pre++piece k.data.cut.body.left,k.data.cut.body.mid,
    piece k.data.cut.body.right++k.data.cut.body.post)

omit [Fintype N] in
theorem three_splits (k : AcceptedCut G word l r xs t) :
    xs=k.three.1++k.three.2.1++k.three.2.2 := by
  simpa only [three,List.append_assoc] using k.data.cut.body.decompose

end AcceptedCut

/-- Every permutation is accepted, so a balanced, compactly tagged
cut exists for each one. Literal exchange proves rigidity of equal
records and the number of candidate records is polynomial in the
two length caps, not in the original word length. -/
theorem actual_compact_count
    (subst : ∀ {x y : FreeMonoid A}, x≠1 → y≠1 → s x=s y →
      CommonContext G.lang x y → WordDist G.lang x y)
    (he : s a*s a=s a) (ha : a≠1) (hp : ∀ i > 0, a^i ≠ 1)
    {R D m t E C : ℕ} (hD : 0<D) (ht : 0<t)
    (hSmall : ∀ i, 0 < i → i < R → ¬ WordDist G.lang a (a^(1+i)))
    (word : Fin m → List A) (d : Fin m → ℕ) (xs : List (Fin m))
    (hN : xs.Nodup) (hm : xs.length=3*t)
    (hSums : DistinctSums (xs.map (fun i => d i+D)))
    (hV : (xs.map (fun i => d i+D)).sum<R)
    (hCollapse : WordDist G.lang (z*z) (a^D*z))
    (hCode : ∀ i∈xs, D≤d i ∧ WordDist G.lang (ofList (word i)) (a^(d i)*z) ∧
      WordDist G.lang (z*a^(d i)) (a^(d i)*z))
    (hPos : ∀ i, 0<(word i).length) (hLen : ∀ i, (word i).length≤C)
    (l r : List A) (hl : l.length≤E) (hr : r.length<E)
    (hAccept : ∀ ys, ys.Perm xs → ofList (l++render word ys++r)∈G.lang) :
    xs.length.choose t ≤ (Fintype.card N*(E+m*C+1)^2)*(xs.length+1) := by
  classical
  let k (ys : List (Fin m)) (hy : ys.Perm xs) : AcceptedCut G word l r ys t :=
    Classical.choice (AcceptedCut.exists_of_accept (hAccept ys hy) hPos ht (hy.length_eq.trans hm))
  let stamp (ys : List (Fin m)) : N×BoundedCutTag m E C×BoundedCutTag m E C :=
    if hy : ys.Perm xs then (k ys hy).stamp hl hr hLen else
      ((k xs (List.Perm.refl xs)).Y,none,none)
  let cut (ys : List (Fin m)) : List (Fin m)×List (Fin m)×List (Fin m) :=
    if hy : ys.Perm xs then (k ys hy).three else ([],[],[])
  apply compact_counting_reduction xs hN stamp cut t
  · intro ys hy
    have sCut : cut ys=(k ys hy).three := dif_pos hy
    rw [sCut]
    exact ⟨(k ys hy).three_splits,(k ys hy).lower,by
      change t≤xs.length-(k ys hy).data.cut.body.mid.length
      have hh := (k ys hy).upper
      omega⟩
  · intro ys zs hy hz hSame
    have hCut₁ : cut ys=(k ys hy).three := dif_pos hy
    have hCut₂ : cut zs=(k zs hz).three := dif_pos hz
    rw [hCut₁,hCut₂]
    change (if hy : ys.Perm xs then (k ys hy).stamp hl hr hLen else _) =
      (if hz : zs.Perm xs then (k zs hz).stamp hl hr hLen else _) at hSame
    rw [dif_pos hy,dif_pos hz] at hSame
    generalize hk₁ : k ys hy = u at hSame ⊢
    generalize hk₂ : k zs hz = v at hSame ⊢
    clear hk₁ hk₂
    rcases u with ⟨X,Y,i,j,c,hX,hlo,hhi⟩
    rcases v with ⟨X',Y',i',j',e,hX',hlo',hhi'⟩
    have hLabel : Y=Y' := congrArg Prod.fst hSame
    subst Y'
    have hLeft := congrArg (fun h => unboundTag h.2.1) hSame
    have hRight := congrArg (fun h => unboundTag h.2.2) hSame
    simp only [AcceptedCut.stamp,unboundTag_boundTag] at hLeft hRight
    change c.cut.body.mid.Perm e.cut.body.mid
    have hLen₁ := hy.length_eq
    exact compact_inside_perm subst he ha hp hD hSmall word d hN hy hz hSums hV
      hCollapse hCode c e hX (by omega) hLeft hRight

end P11.FixedTyping.Interchange.Literal.GrammarCut
