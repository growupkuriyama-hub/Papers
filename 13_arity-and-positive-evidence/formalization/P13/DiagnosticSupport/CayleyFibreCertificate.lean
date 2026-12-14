import P13.DiagnosticSupport.CayleyShortPaths
import P13.DiagnosticSupport.FibreRoot
import P11.ExecutableWordObserver

/-! The short-certificate proof for the multiplication-table input. In
addition to the edge words we allow one vertex word for each old state.
Including the latter removes any consistency requirement on chosen
shortest prefixes. Each tested word is still at most twice the number
of old states. -/
namespace P11.FixedTyping.Cayley

open FreeMonoid DirectWordRec
variable {A S : Type*} [Semigroup S]

def step (f : A → S) (p : WithOne S) (a : A) : WithOne S := p * (f a : WithOne S)

theorem run_eq (f : A → S) (p : WithOne S) (x : List A) :
    run (step f) p x = p * tableTyping f (ofList x) := by
  induction x generalizing p with
  | nil => change p = p * 1; rw [mul_one]
  | cons a x ih =>
    rw [run_cons, ih]
    change (p * (f a : WithOne S)) * tableTyping f (ofList x) =
      p * tableTyping f (of a * ofList x)
    rw [map_mul, show tableTyping f (of a) = (f a : WithOne S) from FreeMonoid.lift_eval_of _ _, mul_assoc]

theorem step_old (f : A → S) (p : WithOne S) (a : A) :
    ∃ q : S, step f p a = (q : WithOne S) := by
  induction p using WithOne.recOneCoe with
  | one => exact ⟨f a, one_mul _⟩
  | coe p => exact ⟨p * f a, (WithOne.coe_mul _ _).symm⟩

/-- Chosen prefixes and suffixes recorded by any finite path algorithm. -/
structure Names (f : A → S) (e : S) (N : ℕ) where
  pref : WithOne S → List A
  suff : S → List A
  pref_empty : pref 1 = []
  pref_ok : ∀ p, run (step f) 1 (pref p) = p
  pref_len : ∀ p, (pref p).length ≤ N
  suff_end : suff e = []
  suff_ok : ∀ p : S, (∃ x, run (step f) p x = (e : WithOne S)) →
    run (step f) p (suff p) = (e : WithOne S)
  suff_len : ∀ p : S, (∃ x, run (step f) p x = (e : WithOne S)) →
    (suff p).length + 1 ≤ N

def listCommutes (x y : List A) : Prop := x ++ y = y ++ x

theorem listCommutes_iff (x y : List A) :
    listCommutes x y ↔ ofList x * ofList y = ofList y * ofList x := Iff.rfl

variable {f : A → S} {e : S} {N : ℕ}

/-- Which words must be tried for a given idempotent. Every edge target
is an old state. Old vertices' tests supply the consistent phase. -/
inductive TestWord (M : Names f e N) : List A → Prop
  | vertex (p : S) (h : ∃ x, run (step f) p x = (e : WithOne S)) :
      TestWord M (M.pref p ++ M.suff p)
  | edge (p : WithOne S) (a : A) (q : S)
      (edge : step f p a = (q : WithOne S))
      (h : ∃ x, run (step f) q x = (e : WithOne S)) :
      TestWord M (M.pref p ++ a :: M.suff q)

theorem TestWord.type {M : Names f e N} {x : List A} (h : TestWord M x) :
    run (step f) 1 x = (e : WithOne S) := by
  cases h with
  | vertex p h => rw [run_append, M.pref_ok, M.suff_ok p h]
  | edge p a q edge h => rw [run_append, M.pref_ok, run_cons, edge, M.suff_ok q h]

theorem TestWord.length {M : Names f e N} {x : List A} (h : TestWord M x) :
    x.length ≤ 2 * N := by
  cases h with
  | vertex p hp =>
    have h₁ := M.pref_len p
    have h₂ := M.suff_len p hp
    simp only [List.length_append]
    omega
  | edge p a q _ hq =>
    have h₁ := M.pref_len p
    have h₂ := M.suff_len q hq
    simp only [List.length_append, List.length_cons]
    omega

private theorem no_empty_of_type {x : List A} (h : run (step f) 1 x = (e : WithOne S)) :
    ofList x ≠ 1 := by
  intro h1
  rw [run_eq, h1, map_one, one_mul] at h
  exact WithOne.one_ne_coe h

/-- The finite test is exact. The nontrivial direction transports a phase
along every accepting path before using commutation of powers. -/
theorem tests_iff_commutes (M : Names f e N) :
    (∀ x, TestWord M x → listCommutes x (M.pref e)) ↔
    ∀ x y, run (step f) 1 x = (e : WithOne S) →
      run (step f) 1 y = (e : WithOne S) → listCommutes x y := by
  refine ⟨?_, fun h x hx => h x (M.pref e) hx.type (M.pref_ok e)⟩
  intro h
  let w := ofList (M.pref (e : WithOne S))
  obtain ⟨r, _, hr⟩ := exists_centralizer_root w (no_empty_of_type (M.pref_ok e))
  have hphase (p : WithOne S) (v : List A) (hp : run (step f) p v = (e : WithOne S))
      (x : FreeMonoid A) (hx : SamePhase r x (ofList (M.pref p))) :
      SamePhase r (x * ofList v) w := by
    induction v generalizing p x with
    | nil =>
      change p = (e : WithOne S) at hp
      subst p
      simpa only [ofList_nil, mul_one] using hx
    | cons a v ih =>
      obtain ⟨q,hq⟩ := step_old f p a
      rw [run_cons, hq] at hp
      have hq' := (show ∃ x, run (step f) q x = (e : WithOne S) from ⟨v,hp⟩)
      have hE := h _ (TestWord.edge p a q hq hq')
      have hV := h _ (TestWord.vertex q hq')
      have hePow : ∃ n : ℕ, ofList (M.pref p) * of a * ofList (M.suff q) = r^n :=
        (hr _).mp (by
          have hL := (listCommutes_iff _ _).mp hE
          simpa only [ofList_append, ofList_cons, ← mul_assoc] using hL)
      have hvPow : ∃ n : ℕ, ofList (M.pref q) * ofList (M.suff q) = r^n :=
        (hr _).mp ((listCommutes_iff _ _).mp hV)
      have hnext : SamePhase r (ofList (M.pref p) * of a) (ofList (M.pref q)) :=
        SamePhase.of_completed_powers hePow hvPow
      have hh := ih (q : WithOne S) hp (x * of a) ((hx.append (of a)).trans hnext)
      simpa only [ofList_cons, mul_assoc] using hh
  have powers (v : List A) (hv : run (step f) 1 v = (e : WithOne S)) :
      ∃ n : ℕ, ofList v = r^n := by
    have hx : SamePhase r 1 (ofList (M.pref 1)) := by
      rw [M.pref_empty, ofList_nil]
      exact SamePhase.refl r 1
    have hh := hphase 1 v hv 1 hx
    rw [one_mul] at hh
    exact (hr _).mp (hh.commutes (show Commute r w from (hr r).mpr ⟨1, (pow_one r).symm⟩)
      (Commute.refl w)).eq
  intro x y hx hy
  obtain ⟨m,hm⟩ := powers x hx
  obtain ⟨n,hn⟩ := powers y hy
  exact (listCommutes_iff _ _).mpr (by rw [hm, hn, ← pow_add, ← pow_add, Nat.add_comm m n])

section Finite

variable [Fintype S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

theorem exists_prefix (f : A → S) (p : WithOne S)
    (hp : ∃ x, run (step f) 1 x = p) :
    ∃ x, run (step f) 1 x = p ∧ x.length ≤ Fintype.card S := by
  obtain ⟨w,hw,h⟩ := exists_simple (step f) hp
  have hh := simple_length_le (step f) 1 w h
  change w.length + 1 ≤ Fintype.card (Option S) at hh
  rw [Fintype.card_option] at hh
  exact ⟨w,hw,by omega⟩

theorem exists_suffix (f : A → S) {p e : S}
    (hp : ∃ x, run (step f) p x = (e : WithOne S)) :
    ∃ x, run (step f) p x = (e : WithOne S) ∧ x.length + 1 ≤ Fintype.card S := by
  classical
  letI : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
  obtain ⟨w,hw,h⟩ := exists_simple (step f) hp
  let T : Finset (WithOne S) := (Finset.univ : Finset S).map ⟨fun p : S => (p : WithOne S),
    fun _ _ h => Option.some.inj h⟩
  have hT (q : WithOne S) : q ∈ T ↔ ∃ p : S, q = (p : WithOne S) := by
    constructor
    · intro hh
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hh
      exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact Finset.mem_map.mpr ⟨p,Finset.mem_univ p,rfl⟩
  have hc : T.card = Fintype.card S := by simp [T]
  exact ⟨w,hw,hc ▸ simple_length_le_subset (step f) p w h T
    (trace_subset (step f) (T : Set (WithOne S)) (fun q _ a => (hT _).mpr (step_old f q a))
      p ((hT _).mpr ⟨p,rfl⟩) w)⟩

omit [Fintype S] in
theorem run_onto (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (p : WithOne S) :
    ∃ x, run (step (fun a => s (letter a))) 1 x = p := by
  induction p using WithOne.recOneCoe with
  | one => exact ⟨[], rfl⟩
  | coe p =>
    obtain ⟨x,hx⟩ := onto p
    exact ⟨x.val.toList, by rw [run_eq, one_mul, ofList_toList, tableTyping_eq_extend,
      extendTyping_pos, hx]⟩

noncomputable def chosenNames (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (e : S) :
    Names (fun a => s (letter a)) e (Fintype.card S) := by
  classical
  let f := fun a => s (letter a)
  let u (p : WithOne S) := exists_prefix f p (run_onto s onto p)
  let v (p : S) (hp : ∃ x, run (step f) p x = (e : WithOne S)) := exists_suffix f hp
  change Names f e (Fintype.card S)
  refine ⟨fun p => if p = 1 then [] else (u p).choose,
    fun p => if p = e then [] else if h : ∃ x, run (step f) p x = (e : WithOne S)
      then (v p h).choose else [], by simp, ?_, ?_, by simp, ?_, ?_⟩
  · intro p; dsimp only; split
    · simp_all
    · exact (u p).choose_spec.1
  · intro p; dsimp only; split
    · simp
    · exact (u p).choose_spec.2
  · intro p hp
    by_cases he : p = e
    · subst p; simp
    · simpa only [if_neg he, dif_pos hp] using (v p hp).choose_spec.1
  · intro p hp
    by_cases he : p = e
    · subst p
      have hc : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨e⟩
      simpa only [if_pos rfl, List.length_nil, Nat.zero_add] using hc
    · simpa only [if_neg he, dif_pos hp] using (v p hp).choose_spec.2

/-- Exact short certificate for failure of a particular fibre, even for
non-idempotents. The two positive words share the prescribed type. -/
theorem short_noncommuting_pair (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (e : S) (hc : ¬ CommFibre s e) :
    ∃ (x y : PosWord A), s x = e ∧ s y = e ∧
      x.val.length ≤ 2 * Fintype.card S ∧ y.val.length ≤ 2 * Fintype.card S ∧
      x.val * y.val ≠ y.val * x.val := by
  classical
  let f := fun a => s (letter a)
  let M := chosenNames s onto e
  have toType {x : List A} (h : run (step f) 1 x = (e : WithOne S)) :
      s (⟨ofList x, no_empty_of_type h⟩ : PosWord A) = e := by
    let y : PosWord A := ⟨ofList x, no_empty_of_type h⟩
    have h' : extendTyping s y.val = (e : WithOne S) := by
      simpa only [run_eq, one_mul, f, tableTyping_eq_extend, y] using h
    rw [extendTyping_pos] at h'
    exact Option.some.inj h'
  have fromType {x : PosWord A} (h : s x = e) :
      run (step f) 1 x.val.toList = (e : WithOne S) := by
    rw [run_eq, one_mul, ofList_toList, show f = (fun a => s (letter a)) from rfl,
      tableTyping_eq_extend, extendTyping_pos, h]
  have hbad : ¬ ∀ x, TestWord M x → listCommutes x (M.pref e) := by
    intro h
    apply hc
    intro x y hx hy
    have hh := (tests_iff_commutes M).mp h _ _ (fromType hx) (fromType hy)
    simpa only [ofList_toList] using (listCommutes_iff _ _).mp hh
  push_neg at hbad
  obtain ⟨x,hx,hc⟩ := hbad
  exact ⟨⟨ofList x,no_empty_of_type hx.type⟩,
    ⟨ofList (M.pref e),no_empty_of_type (M.pref_ok e)⟩, toType hx.type, toType (M.pref_ok e),
    hx.length, (M.pref_len e).trans (by omega), fun he => hc ((listCommutes_iff _ _).mpr he)⟩

theorem short_failure_certificate (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (h : ¬ FibreCondition K s) :
    ∃ (e : S) (x y : PosWord A), e * e = e ∧ e ∉ K.carrier ∧ s x = e ∧ s y = e ∧
      x.val.length ≤ 2 * Fintype.card S ∧ y.val.length ≤ 2 * Fintype.card S ∧
      x.val * y.val ≠ y.val * x.val := by
  classical
  unfold FibreCondition at h
  push_neg at h
  obtain ⟨e,he,hK,h⟩ := h
  obtain ⟨x,y,hx,hy,hl,hm,hc⟩ := short_noncommuting_pair s onto e h
  exact ⟨e,x,y,he,hK,hx,hy,hl,hm,hc⟩

end Finite
end P11.FixedTyping.Cayley
