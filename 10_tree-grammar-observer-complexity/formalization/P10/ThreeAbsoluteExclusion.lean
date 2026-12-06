import P10.ThreeLowerCatalog

namespace P10.ThreeLower

theorem rooted_eval_cases (m : A → A → A) (r : Rooted2 (semigroupSignature A)) :
    (∀ x y, r.eval (namedBinaryObserver m) x y =
      m (r.leftContext.value (namedBinaryObserver m) x) (r.rightContext.value (namedBinaryObserver m) y)) ∨
    (∀ x y, r.eval (namedBinaryObserver m) x y =
      m (r.rightContext.value (namedBinaryObserver m) y) (r.leftContext.value (namedBinaryObserver m) x)) := by
  rcases r with ⟨f,i,j,hd,side,l,r⟩
  cases f with
  | some f => exact Fin.elim0 i
  | none =>
    have hi : ∀ k : Fin 2, k=0 ∨ k=1 := by decide
    change Fin 2 at i j
    rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
    · exact False.elim (hd rfl)
    · left
      intro x y
      rfl
    · right
      intro x y
      rfl
    · exact False.elim (hd rfl)

theorem noAbsolute_from_closed (m : A → A → A) (M : Set (A → A))
    (h0 : id ∈ M)
    (hL : ∀ p f, f ∈ M → (fun x => m p (f x)) ∈ M)
    (hR : ∀ p f, f ∈ M → (fun x => m (f x) p) ∈ M)
    (hn : ∀ l r u, l ∈ M → r ∈ M → u ∈ M → ∀ R : A → Prop,
      ¬ RelativeConjunction (fun x y => u (m (l x) (r y))) (fun _ => True) R) :
    ¬ HasAbsolute m := by
  rintro ⟨d,R,h⟩
  let c := d.split.1
  let b := d.split.2
  let a := namedBinaryObserver m
  let l := b.leftContext.value a
  let r := b.rightContext.value a
  let u := c.value a
  have hl : l ∈ M := context_maps_mem_closed m M h0 hL hR b.leftContext
  have hr : r ∈ M := context_maps_mem_closed m M h0 hL hR b.rightContext
  have hu : u ∈ M := context_maps_mem_closed m M h0 hL hR c
  rcases rooted_eval_cases m b with he | he
  · have hh : d.eval a = fun x y => u (m (l x) (r y)) := by
      funext x y
      exact (d.eval_split a x y).trans (congrArg u (he x y))
    exact hn l r u hl hr hu R (hh ▸ h)
  · have hh (x y : A) : d.eval a x y = u (m (r y) (l x)) :=
      (d.eval_split a x y).trans (congrArg u (he x y))
    apply hn r l u hr hl hu R
    exact ⟨h.nonempty,h.subset,h.proper,fun _ _ _ _ => trivial,
      fun x y _ _ => by rw [← hh y x,(h.iff_both y x trivial trivial),and_comm]⟩

def decodeMap (n : Nat) (x : A) : A := toA (n/3^x.val)
def encodeMap (f : A → A) : Nat := (f 0).val+3*(f 1).val+9*(f 2).val

theorem decode_encode_map (f : A → A) : decodeMap (encodeMap f)=f := by
  have ht : ∀ (a b c : A) (x : A), decodeMap (a.val+3*b.val+9*c.val) x = (![a,b,c] : A → A) x := by
    decide
  funext x
  rw [encodeMap,ht]
  have hx : ∀ x : A, x=0 ∨ x=1 ∨ x=2 := by decide
  rcases hx x with rfl | rfl | rfl <;> rfl

def setCode (s : Finset A) : Nat :=
  (if (0 : A) ∈ s then 1 else 0) +
  (if (1 : A) ∈ s then 2 else 0) +
  (if (2 : A) ∈ s then 4 else 0)

theorem mask_setCode (s : Finset A) : mask (setCode s)=s :=
  (by decide : ∀ s : Finset A, mask (setCode s)=s) s

theorem fastConjunction_complete (f : A → A → A) (P R : Nat)
    (h : RelativeConjunction f (fun x => x ∈ mask P) (fun x => x ∈ mask R)) :
    fastConjunction f P R=true := by
  simp only [fastConjunction,Bool.and_eq_true,List.any_eq_true,List.all_eq_true]
  obtain ⟨p,hp⟩ := h.nonempty
  obtain ⟨q,hq,hn⟩ := h.proper
  refine ⟨⟨⟨⟨p,mem_elements p,mem_mask.mp hp⟩,?_⟩,⟨q,mem_elements q,mem_mask.mp hq,?_⟩⟩,?_⟩
  · intro x _
    by_cases hr : R.testBit x.val=true
    · simp [hr,mem_mask.mp (h.subset x (mem_mask.mpr hr))]
    · simp [hr]
  · simpa [mem_mask] using hn
  · intro x _ y _
    by_cases hxy : P.testBit x.val=true ∧ P.testBit y.val=true
    · rw [if_pos hxy]
      have hx := mem_mask.mpr hxy.1
      have hy := mem_mask.mpr hxy.2
      have hh := h.iff_both x y hx hy
      have he := mem_mask.mp (h.closed x y hx hy)
      simp only [mem_mask] at hh
      have heq : R.testBit (f x y).val = (R.testBit x.val && R.testBit y.val) := by
        cases e₁ : R.testBit (f x y).val <;> cases e₂ : R.testBit x.val <;>
          cases e₃ : R.testBit y.val <;> simp_all
      simp [he,heq]
    · exact if_neg hxy

def absoluteExclusion (m : A → A → A) (maps : List Nat) : Bool :=
  maps.contains (encodeMap id) &&
  maps.all (fun n => elements.all fun p =>
    maps.contains (encodeMap (fun x => m p (decodeMap n x))) &&
    maps.contains (encodeMap (fun x => m (decodeMap n x) p))) &&
  maps.all (fun l => maps.all (fun r => maps.all (fun u =>
    ([1,2,3,4,5,6] : List Nat).all (fun bits =>
      !fastConjunction (fun x y => decodeMap u (m (decodeMap l x) (decodeMap r y))) 7 bits))))

theorem absoluteExclusion_sound (m : A → A → A) (maps : List Nat)
    (h : absoluteExclusion m maps = true) : ¬ HasAbsolute m := by
  classical
  let M : Set (A → A) := { f | ∃ n ∈ maps, decodeMap n=f }
  simp only [absoluteExclusion,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  apply noAbsolute_from_closed m M
  · exact ⟨_,h.1.1,decode_encode_map id⟩
  · rintro p f ⟨n,hn,rfl⟩
    exact ⟨_,(h.1.2 n hn p (mem_elements p)).1,decode_encode_map _⟩
  · rintro p f ⟨n,hn,rfl⟩
    exact ⟨_,(h.1.2 n hn p (mem_elements p)).2,decode_encode_map _⟩
  · rintro l r u ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩ R hR
    let s := (Finset.univ : Finset A).filter R
    have heR : (fun x => x ∈ mask (setCode s)) = R := by
      rw [mask_setCode]
      simp [s]
    have heP : (fun x => x ∈ mask 7) = (fun _ => True) := by
      have h : mask 7 = (Finset.univ : Finset A) := by decide
      simp [h]
    have hb : setCode s ∈ ([1,2,3,4,5,6] : List Nat) := by
      have hb : ∀ (s : Finset A), s.Nonempty → (∃ p : A, p ∉ s) → setCode s ∈ ([1,2,3,4,5,6] : List Nat) := by
        decide
      obtain ⟨x,hx⟩ := hR.nonempty
      obtain ⟨y,_,hy⟩ := hR.proper
      exact hb s ⟨x,by simpa [s]⟩ ⟨y,by simpa [s]⟩
    have hh := h.2 i hi j hj k hk (setCode s) hb
    have hg := fastConjunction_complete (fun x y => decodeMap k (m (decodeMap i x) (decodeMap j y)))
      7 (setCode s) (heR.symm ▸ heP.symm ▸ hR)
    simp [hg] at hh

end P10.ThreeLower
