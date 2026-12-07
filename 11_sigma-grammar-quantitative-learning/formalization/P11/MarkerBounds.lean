import P11.MarkerOverlay

namespace P11.GroundTrees.MarkerDecoder

open MarkerSearch

/-- Enumerate operation arity at most b, with every parameter rank at most k.
    The empty profile is included, even if b or k is zero. -/
def profiles (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | b+1 => [] :: ((List.range (k+1)).flatMap fun j => (profiles k b).map (List.cons j))

theorem mem_profiles (k b : Nat) (ks : List Nat) :
    ks ∈ profiles k b ↔ ks.length ≤ b ∧ ∀ j ∈ ks, j ≤ k := by
  induction b generalizing ks with
  | zero => cases ks <;> simp [profiles]
  | succ b ih =>
    cases ks with
    | nil => simp [profiles]
    | cons j ks =>
      simp only [profiles,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,
        List.mem_map,List.cons.injEq,List.mem_range,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨a,ha,as,has,rfl,rfl⟩
        obtain ⟨hn,hv⟩ := (ih _).mp has
        exact ⟨hn,fun i hi => hi.elim (fun e => by omega) (hv i)⟩
      · rintro ⟨hn,hv⟩
        have ha := hv j (Or.inl rfl)
        exact ⟨j,by omega,ks,(ih _).mpr ⟨hn,fun i hi => hv i (Or.inr hi)⟩,rfl,rfl⟩

theorem profiles_count (k b : Nat) : (profiles k b).length ≤ (k+2)^b := by
  induction b with
  | zero => simp [profiles]
  | succ b ih =>
    simp only [profiles,List.length_cons,List.length_flatMap,List.map_map,
      Function.comp_def,List.length_map,List.map_const',List.sum_replicate_nat,List.length_range]
    have hp : 0 < (k+2)^b := Nat.pow_pos (by omega)
    have hm := Nat.mul_le_mul_left (k+1) ih
    have he : (k+2)^(b+1) = (k+1) * (k+2)^b + (k+2)^b := by
      rw [pow_succ]
      change (k+2)^b * ((k+1)+1) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ((k+2)^b) (k+1)]
    rw [he]
    omega

private theorem nodeCount_pos (t : Tree) : 0 < nodeCount t := by
  cases t; simp [nodeCount]

theorem recovered_at_bounds_count (ranks : Nat → Option Nat) (ks : List Nat)
    (rank b k : Nat) (t : Tree) (h : ks ∈ profiles k b) :
    (recoveredTemplates ranks ks rank t).length ≤
      Nat.factorial (b*(k+1)) * (nodeCount t)^(b*(k+1)) := by
  obtain ⟨hl,hk⟩ := (mem_profiles _ _ _).mp h
  have hm := (markers_count_le ks 0 k hk).trans (Nat.mul_le_mul_right (k+1) hl)
  exact (recoveredTemplates_count _ _ _ _).trans
    (Nat.mul_le_mul (Nat.factorial_le hm) (Nat.pow_le_pow_right (nodeCount_pos t) hm))

def recoveredAtBounds (ranks : Nat → Option Nat) (rank k b : Nat) (t : Tree) :
    List (List Nat × Template) :=
  (profiles k b).flatMap fun ks => (recoveredTemplates ranks ks rank t).map (Prod.mk ks)

theorem recoveredAtBounds_iff (ranks : Nat → Option Nat) (rank k b : Nat) (t : Tree)
    (ks : List Nat) (r : Template) :
    (ks,r) ∈ recoveredAtBounds ranks rank k b t ↔
      ks ∈ profiles k b ∧ r ∈ recoveredTemplates ranks ks rank t := by
  simp only [recoveredAtBounds,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨_,h,_,hh,rfl,rfl⟩ => ⟨h,hh⟩,fun ⟨h,hh⟩ => ⟨ks,h,r,hh,rfl,rfl⟩⟩

private theorem list_bound {A B : Type} (xs : List A) (f : A → List B) (q : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ q) : (xs.flatMap f).length ≤ xs.length * q := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hb := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Explicit uniform polynomial bound on the number of returned
    template decompositions, not a full update-time bound. -/
theorem recoveredAtBounds_count (ranks : Nat → Option Nat) (rank k b : Nat) (t : Tree) :
    (recoveredAtBounds ranks rank k b t).length ≤
      (k+2)^b * (Nat.factorial (b*(k+1)) * (nodeCount t)^(b*(k+1))) := by
  unfold recoveredAtBounds
  apply (list_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ (profiles_count k b))
  intro ks hk
  rw [List.length_map]
  exact recovered_at_bounds_count _ _ _ _ _ _ hk

end P11.GroundTrees.MarkerDecoder
