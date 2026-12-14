import P13.DiagnosticSupport.WordWork
import P11.Saturation

/-! Executable list saturation with a verified charge for every list
scan and comparison. Duplicate candidates are allowed, but the
current cell list is always drawn from the original finite pool. -/

namespace P11.WordWork.Chart

open P11.Saturation
variable {C : Type*} [DecidableEq C]

abbrev Rule (C : Type*) := C × List C

def asClause (r : Rule C) : Clause C := (r.1,r.2.toFinset)
def clauses (rs : List (Rule C)) : Finset (Clause C) := (rs.map asClause).toFinset

variable (cmp : C → C → Work Bool)

def fires (s : List C) (c : C) (r : Rule C) : Work Bool :=
  both (cmp r.1 c) (all (fun x => mem cmp x s) r.2)

def advance (pool : List C) (rs : List (Rule C)) (s : List C) : Work (List C) :=
  filter (fun c => either (mem cmp c s) (any (fires cmp s c) rs)) pool

def iterate (pool : List C) (rs : List (Rule C)) : ℕ → List C → Work (List C)
  | 0,s => Work.ret s
  | n+1,s => (advance cmp pool rs s).thenDo (iterate pool rs n)

def solve (pool : List C) (rs : List (Rule C)) (finals : List C) : Work Bool :=
  (iterate cmp pool rs pool.length []).thenDo
    (fun s => any (fun x => mem cmp x s) finals)

omit [DecidableEq C] in
private theorem advance_mem (hcmp : ∀ x y, (cmp x y).value=true ↔ x=y)
    (pool : List C) (rs : List (Rule C)) (s : List C) (c : C) :
    c ∈ (advance cmp pool rs s).value ↔
      c ∈ pool ∧ (c ∈ s ∨ ∃ r ∈ rs, (∀ x ∈ r.2, x ∈ s) ∧ r.1=c) := by
  simp only [advance,filter_value,List.mem_filter,either,Bool.or_eq_true,mem_spec cmp hcmp,
    any_spec,fires,both,Bool.and_eq_true,hcmp,all_spec]
  tauto

omit [DecidableEq C] in
theorem advance_subset (pool : List C) (rs : List (Rule C)) (s : List C) :
    (advance cmp pool rs s).value ⊆ pool := by
  intro x hx
  exact (List.mem_filter.mp (by simpa only [advance,filter_value] using hx)).1

private theorem advance_toFinset (hcmp : ∀ x y, (cmp x y).value=true ↔ x=y)
    (pool : List C) (rs : List (Rule C)) (s : List C) (hs : s ⊆ pool)
    (hpool : ∀ r ∈ rs, r.1 ∈ pool) :
    (advance cmp pool rs s).value.toFinset = next (clauses rs) s.toFinset := by
  ext c
  rw [List.mem_toFinset,advance_mem cmp hcmp,mem_next]
  simp only [clauses,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_, h | ⟨r,hr,hsub,rfl⟩⟩
    · exact Or.inl h
    · refine Or.inr ⟨asClause r,⟨r,hr,rfl⟩, ?_,rfl⟩
      simpa only [asClause,Finset.subset_iff,List.mem_toFinset] using hsub
  · rintro (h | ⟨_,⟨r,hr,rfl⟩,hsub,hc⟩)
    · exact ⟨hs h,Or.inl h⟩
    · change r.1=c at hc
      subst c
      exact ⟨hpool r hr,Or.inr ⟨r,hr,by
        simpa only [asClause,Finset.subset_iff,List.mem_toFinset] using hsub,rfl⟩⟩

private def fullLoop (R : Finset (Clause C)) : ℕ → Finset C → Finset C
  | 0,s => s
  | n+1,s => fullLoop R n (next R s)

private theorem fullLoop_fixed {R : Finset (Clause C)} {s : Finset C} (hs : next R s=s)
    (n : ℕ) : fullLoop R n s=s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [fullLoop,hs] using ih

private theorem fullLoop_eq_closeFrom (R : Finset (Clause C)) (n : ℕ) (s : Finset C) :
    fullLoop R n s=closeFrom R n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [fullLoop,closeFrom]
    split
    · rename_i he
      rw [he]
      exact fullLoop_fixed he n
    · exact ih _

private theorem iterate_toFinset (hcmp : ∀ x y, (cmp x y).value=true ↔ x=y)
    (pool : List C) (rs : List (Rule C)) (n : ℕ) (s : List C)
    (hs : s ⊆ pool) (hpool : ∀ r ∈ rs, r.1 ∈ pool) :
    (iterate cmp pool rs n s).value.toFinset = closeFrom (clauses rs) n s.toFinset := by
  rw [← fullLoop_eq_closeFrom]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [iterate,Work.thenDo,fullLoop]
    rw [ih _ (advance_subset cmp pool rs s),advance_toFinset cmp hcmp pool rs s hs hpool]

theorem solve_spec (hcmp : ∀ x y, (cmp x y).value=true ↔ x=y)
    (pool : List C) (rs : List (Rule C)) (finals : List C)
    (hpool : ∀ r ∈ rs, r.1 ∈ pool) :
    (solve cmp pool rs finals).value=true ↔ ∃ x ∈ finals, Derivable (clauses rs) x := by
  have hhead : ∀ r ∈ clauses rs, r.1 ∈ pool.toFinset := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact List.mem_toFinset.mpr (hpool r hr)
  have hs : ([] : List C) ⊆ pool := by simp
  have hiter := iterate_toFinset cmp hcmp pool rs pool.length [] hs hpool
  have hfix := close_fixed (clauses rs) hhead pool.length (Finset.empty_subset pool.toFinset)
    (by simpa using List.toFinset_card_le pool)
  simp only [solve,Work.thenDo,any_spec,mem_spec cmp hcmp,← List.mem_toFinset,hiter]
  exact exists_congr (fun x => and_congr_right fun _ =>
    ⟨close_sound (clauses rs) pool.length ∅ (by simp) x,
      fixed_complete (clauses rs) hfix⟩)

def memCap (n k : ℕ) := 1+n*(k+1)
def ruleCap (n k p : ℕ) := k+(1+p*(memCap n k+1))+1
def scanCap (n k p r : ℕ) := 1+n*(memCap n k+(1+r*(ruleCap n k p+1))+2)
def solveCap (n k p r f : ℕ) :=
  (1+n*(scanCap n k p r+1))+(1+f*(memCap n k+1))+1

omit [DecidableEq C] in
private theorem advance_steps (pool : List C) (rs : List (Rule C)) (s : List C)
    (n k p r : ℕ) (hn : pool.length≤n) (hs : s.length≤n)
    (hr : rs.length≤r) (hp : ∀ q ∈ rs, q.2.length≤p)
    (heads : ∀ q ∈ rs, q.1 ∈ pool) (prem : ∀ q ∈ rs, q.2 ⊆ pool)
    (hcmp : ∀ x ∈ pool, ∀ y, (cmp x y).steps≤k) :
    (advance cmp pool rs s).steps≤scanCap n k p r := by
  have hm (x : C) (hx : x ∈ pool) : (mem cmp x s).steps≤memCap n k :=
    (any_steps (cmp x) s k (fun y _ => hcmp x hx y)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  have hf (c : C) (q : Rule C) (hq : q ∈ rs) : (fires cmp s c q).steps≤ruleCap n k p := by
    have h₁ := hcmp q.1 (heads q hq) c
    have h₂ := (all_steps (fun x => mem cmp x s) q.2 _ (fun x hx => hm x (prem q hq hx))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hp q hq)) _)
    exact Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _
  have ha (c : C) : (any (fires cmp s c) rs).steps≤1+r*(ruleCap n k p+1) :=
    (any_steps _ rs _ (hf c)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _)
  have hfilter := filter_steps (fun c => either (mem cmp c s) (any (fires cmp s c) rs))
    pool (memCap n k+(1+r*(ruleCap n k p+1))+1)
    (fun c hc => Nat.add_le_add_right (Nat.add_le_add (hm c hc) (ha c)) _)
  exact hfilter.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

omit [DecidableEq C] in
private theorem iterate_steps_length (pool : List C) (rs : List (Rule C)) (f : ℕ) (s : List C)
    (n k p r : ℕ) (hn : pool.length≤n) (hs : s.length≤n)
    (hr : rs.length≤r) (hp : ∀ q ∈ rs, q.2.length≤p)
    (heads : ∀ q ∈ rs, q.1 ∈ pool) (prem : ∀ q ∈ rs, q.2 ⊆ pool)
    (hcmp : ∀ x ∈ pool, ∀ y, (cmp x y).steps≤k) :
    (iterate cmp pool rs f s).steps≤1+f*(scanCap n k p r+1) ∧
      (iterate cmp pool rs f s).value.length≤n := by
  induction f generalizing s with
  | zero => simpa [iterate,Work.ret]
  | succ f ih =>
    let a := advance cmp pool rs s
    have ha₀ : (advance cmp pool rs s).value.length≤pool.length := by
      simp only [advance,filter_value]
      exact List.length_filter_le _ _
    have ha : a.value.length≤n := ha₀.trans hn
    obtain ⟨hwork,hlen⟩ := ih a.value ha
    have hcost : a.steps ≤ scanCap n k p r :=
      advance_steps cmp pool rs s n k p r hn hs hr hp heads prem hcmp
    refine ⟨?_,hlen⟩
    simp only [iterate,Work.thenDo,Nat.add_mul,Nat.one_mul]
    change a.steps+(iterate cmp pool rs f a.value).steps+1 ≤ _
    omega

omit [DecidableEq C] in
theorem solve_steps (pool : List C) (rs : List (Rule C)) (finals : List C)
    (n k p r f : ℕ) (hn : pool.length≤n) (hf : finals.length≤f)
    (hr : rs.length≤r) (hp : ∀ q ∈ rs, q.2.length≤p)
    (heads : ∀ q ∈ rs, q.1 ∈ pool) (prem : ∀ q ∈ rs, q.2 ⊆ pool)
    (hend : finals ⊆ pool) (hcmp : ∀ x ∈ pool, ∀ y, (cmp x y).steps≤k) :
    (solve cmp pool rs finals).steps≤solveCap n k p r f := by
  obtain ⟨hwork,hlen⟩ := iterate_steps_length cmp pool rs pool.length [] n k p r hn
    (by simp) hr hp heads prem hcmp
  have hwork' := hwork.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
  have hlast := any_steps (fun x => mem cmp x (iterate cmp pool rs pool.length []).value)
    finals (memCap n k) (fun x hx =>
      (any_steps _ _ _ (fun y _ => hcmp x (hend hx) y)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _))
  exact Nat.add_le_add_right (Nat.add_le_add hwork'
    (hlast.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hf) _))) _

end P11.WordWork.Chart
