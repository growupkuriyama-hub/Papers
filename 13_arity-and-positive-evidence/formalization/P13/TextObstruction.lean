import P13.Arity
import P11.Evidence
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Max

/-! Section 2.4. Existence of a semantic lock after Definition 2.5,
and its application to the family following Theorem 2.6. -/
namespace P13
open P11

/-- For any learner identifying a nonempty language over encodable data,
some finite sequence of positive data fixes the language of every extension.
The hypothesis itself may change. No effectiveness or cost bound is assumed. -/
theorem semantic_lock_exists {T H : Type} [Encodable T] {L : Set T}
    (hL : L.Nonempty) {f : List T → H} {lang : H → Set T}
    (learns : TxtExOn f lang L) : ∃ u, SemanticLock f lang L u := by
  classical
  by_contra noLock
  obtain ⟨t,ht⟩ := text_exists hL
  -- Each stage appends the next text item and then a misleading extension.
  -- The stage ends at the paper's φₖψₖ, even if ψₖ is empty.
  let Prefix := {s : List T // ∀ x∈s, x∈L}
  have more (n : ℕ) (s : Prefix) : ∃ r : Prefix,
      (∃ v, r.val=s.val++t n::v) ∧ lang (f r.val)≠L := by
    let u := s.val++[t n]
    have hu : ∀ x∈u, x∈L := by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact s.property x h
      · exact (ht x).mpr ⟨n,(List.mem_singleton.mp h).symm⟩
    by_contra stuck
    have good (v : List T) (hv : ∀ x∈v, x∈L) : lang (f (u++v)) = L := by
      by_contra bad
      have mem : ∀ x∈u++v, x∈L := by
        intro x hx
        exact (List.mem_append.mp hx).elim (hu x) (hv x)
      exact stuck ⟨⟨u++v,mem⟩,⟨v,by simp [u]⟩,bad⟩
    exact noLock ⟨u,hu,by simpa using good [] (by simp),good⟩
  let next := fun n s => Classical.choose (more n s)
  have step := fun n s => Classical.choose_spec (more n s)
  let p : ℕ → Prefix := Nat.rec (motive:=fun _ => Prefix) ⟨[],by simp⟩ next
  have edge (n : ℕ) : ∃ v, (p (n+1)).val=(p n).val++t n::v := (step n (p n)).1
  have size (n : ℕ) : n≤(p n).val.length := by
    induction n with
    | zero => omega
    | succ n ih =>
      obtain ⟨v,hv⟩ := edge n
      rw [hv,List.length_append,List.length_cons]
      omega
  have grows {m n : ℕ} (h : m≤n) : ∃ v, (p n).val=(p m).val++v := by
    induction n,h using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ n _ ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨w,hw⟩ := edge n
      exact ⟨v++t n::w,by rw [hw,hv,List.append_assoc]⟩
  let z : ℕ → T := fun i => (p (i+1)).val[i]'(size (i+1))
  have agrees (n i : ℕ) (hi : i<(p n).val.length) : z i=(p n).val[i] := by
    let m := max n (i+1)
    obtain ⟨a,ha⟩ := grows (le_max_left n (i+1))
    obtain ⟨b,hb⟩ := grows (le_max_right n (i+1))
    have h1 : i<(p m).val.length := lt_of_lt_of_le (Nat.lt_succ_self i) ((le_max_right _ _).trans (size m))
    have get {l k : List T} (e : (p m).val=l++k) (h : i<l.length) :
        (p m).val[i]=l[i] := by simp [e,List.getElem_append_left h]
    exact (get hb (size (i+1))).symm.trans (get ha hi)
  have prefix_eq (n : ℕ) : textPrefix z (p n).val.length=(p n).val := by
    apply List.ext_getElem
    · simp [textPrefix]
    intro i hi hj
    simp only [textPrefix,List.getElem_ofFn]
    exact agrees _ _ hj
  have hz : IsText L z := by
    intro x
    constructor
    · intro hx
      obtain ⟨n,rfl⟩ := (ht x).mp hx
      obtain ⟨v,hv⟩ := edge n
      have hm : t n ∈ textPrefix z (p (n+1)).val.length := by
        have hm' : t n∈(p (n+1)).val := by rw [hv]; simp
        exact (prefix_eq (n+1)).symm ▸ hm'
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
      exact ⟨i.val,hi⟩
    · rintro ⟨n,rfl⟩
      exact (p (n+1)).property _ (List.getElem_mem _)
  obtain ⟨g,hg,N,hN⟩ := learns z hz
  have he := hN (p (N+1)).val.length ((Nat.le_succ N).trans (size _))
  have he' := (congrArg f (prefix_eq (N+1))).symm.trans he
  exact (step N (p N)).2 ((congrArg lang he').trans hg)

end P13

namespace P13.Examples.ThreeBlocks
open P11

/-- Gold's obstruction with the same prefix and text conventions as in the paper. -/
theorem finite_obstruction {T H : Type} [Encodable T] {L : Set T} (hL : L.Infinite)
    (f : List T → H) (lang : H → Set T)
    (finite : ∀ F : Set T, F ⊆ L → F.Finite → F.Nonempty → TxtExOn f lang F) :
    ¬ TxtExOn f lang L := by
  classical
  intro learns
  obtain ⟨s,hs⟩ := P13.semantic_lock_exists hL.nonempty learns
  -- Add one datum so the finite sublanguage is nonempty even for an empty lock.
  obtain ⟨a,ha⟩ := hL.nonempty
  let F := {x | x∈s++[a]}
  have hu : F ⊆ L := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hs.1 x h
    · rw [List.mem_singleton.mp h]
      exact ha
  have hf : F.Finite := by
    have he : F=((s++[a]).toFinset : Set T) := by ext x; simp [F, or_comm]
    rw [he]
    exact Finset.finite_toSet _
  have hp : F.Nonempty := ⟨a,List.mem_append_right _ (by simp)⟩
  have hdiff : (L \ F).Nonempty := by
    refine Classical.byContradiction fun h => hL (hf.subset ?_)
    intro x hx
    exact Classical.byContradiction fun hx' => h ⟨x,hx,hx'⟩
  obtain ⟨x,hx,_,hout⟩ := semantic_lock_exclusion hu hdiff hp hs (finite F hu hf hp)
  exact hout (List.mem_append_left _ hx)

end P13.Examples.ThreeBlocks
