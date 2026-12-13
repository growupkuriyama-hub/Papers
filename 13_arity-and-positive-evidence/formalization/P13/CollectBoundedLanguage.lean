import P13.CollectQuotient

/-! A single ordered product of stars bounds the whole regular
codomain, not merely each individual output. -/
namespace P13.Collect

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

inductive Fits : List (Word A) → Word A → Prop
  | nil : Fits [] 1
  | cons (b : Word A) (j : ℕ) {bases : List (Word A)} {tail : Word A} :
      Fits bases tail → Fits (b::bases) (b^j*tail)

theorem Fits.empty (bases : List (Word A)) : Fits bases 1 := by
  induction bases with
  | nil => exact .nil
  | cons b bases ih => simpa only [pow_zero,one_mul] using Fits.cons b 0 ih

theorem Fits.append {bs ds : List (Word A)} {x y : Word A}
    (h : Fits bs x) (h' : Fits ds y) : Fits (bs++ds) (x*y) := by
  induction h with
  | nil => simpa only [List.nil_append,one_mul] using h'
  | cons b j _ ih =>
    simpa only [List.cons_append,mul_assoc] using Fits.cons b j ih

theorem fits_one {u : Word A} {bs : List (Word A)} (h : u∈bs) (j : ℕ) :
    Fits bs (u^j) := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simpa only [mul_one] using Fits.cons u j (Fits.empty bs)
    · simpa only [pow_zero,one_mul] using Fits.cons b 0 (ih h)

private theorem factors_fit {bases : List (Word A)} (n : ℕ)
    (p : List (Scan.Piece A)) (hn : p.length≤n)
    (h : ∀ u∈p, u.1∈bases) :
    Fits (List.replicate n bases).flatten (Scan.product p) := by
  induction n generalizing p with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)]
    exact Fits.nil
  | succ n ih =>
    cases p with
    | nil => exact Fits.empty _
    | cons u p =>
      have hl : p.length≤n := Nat.le_of_succ_le_succ hn
      have hp := ih p hl (fun v hv => h v (List.mem_cons_of_mem _ hv))
      have hu := fits_one (h u List.mem_cons_self) u.2
      exact hu.append hp

theorem all_bounded_shape_fit [Finite A] (c k : ℕ) :
    ∃ bases : List (Word A), ∀ w : Word A, BoundedShape c k w → Fits bases w := by
  classical
  letI : Fintype (ShortWord A c) := Fintype.ofFinite _
  let short := ((Finset.univ : Finset (ShortWord A c)).toList).map Subtype.val
  refine ⟨(List.replicate k short).flatten,fun w h => ?_⟩
  obtain ⟨ps,hnum,hbase,rfl⟩ := h
  exact factors_fit k ps hnum fun u hu =>
    List.mem_map.mpr ⟨⟨u.1,hbase u hu⟩,by simp,rfl⟩

private theorem prefix_as_pieces {c : ℕ} (k : ℕ) (f : Fin k → Frame A c) (e : Fin k → ℕ) :
    ∃ ps : List (Scan.Piece A), ps.length=3*k ∧ (∀ p∈ps,p.1.length≤c) ∧
      Scan.product ps=(List.ofFn fun i => (f i).spell (e i)).prod := by
  induction k with
  | zero => exact ⟨[],rfl,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨ps,hlen,hsize,hp⟩ := ih (fun i => f i.succ) (fun i => e i.succ)
    let b := f 0
    refine ⟨(b.1.val,1)::(b.2.1.val,e 0)::(b.2.2.val,1)::ps,?_,?_,?_⟩
    · simp only [List.length_cons,hlen]
      omega
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | h
      · exact b.1.property
      · exact b.2.1.property
      · exact b.2.2.property
      · exact hsize p h
    · simpa only [Scan.product,List.map_cons,List.prod_cons,pow_one,List.ofFn_succ,
        Frame.spell,mul_assoc,b] using congrArg
          (fun x => (f 0).1.val*((f 0).2.1.val^(e 0)*((f 0).2.2.val*x))) hp

theorem one_power_bounded {c k : ℕ} {w : Word A} (h : OnePowerShape c k w) :
    BoundedShape c (3*k+1) w := by
  obtain ⟨⟨f,r⟩,e,rfl⟩ := h
  obtain ⟨ps,hlen,hsize,hp⟩ := prefix_as_pieces k f e
  refine ⟨ps++[(r.val,1)],by simp [hlen],?_,?_⟩
  · intro p hm
    rcases List.mem_append.mp hm with h | h
    · exact hsize p h
    · rw [List.mem_singleton.mp h]
      exact r.property
  · have hs : Scan.product (ps++[(r.val,1)]) = Scan.product ps*r.val := by
      simp [Scan.product,List.prod_append]
    rw [hs,hp]
    rfl

theorem one_power_fixed_product [Finite A] (c k : ℕ) :
    ∃ R : RegularExpression A, ∃ bases : List (Word A),
      (∀ w : Word A, w.toList ∈ R.matches' ↔ OnePowerShape c k w) ∧
      ∀ w : Word A, w.toList ∈ R.matches' → Fits bases w := by
  obtain ⟨R,hR⟩ := one_power_regular (A:=A) c k
  obtain ⟨bs,hB⟩ := all_bounded_shape_fit (A:=A) c (3*k+1)
  exact ⟨R,bs,hR,fun w hw => hB w (one_power_bounded ((hR w).mp hw))⟩

end P13.Collect
