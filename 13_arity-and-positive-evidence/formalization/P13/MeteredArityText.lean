import P13.MeteredFixedOperators
import P13.OperatorTexts

/-! A measured prefix update for the same first-repeat rule used in
Lemma 7.6, instantiated with the metered ordinary/reduced queries.
The sample lists are retained as suffixes, so their total cost is
bounded by the input prefix cost. -/
namespace P13.OperatorTexts.Metered

open P11.FixedTyping P11.WordWork P11.TextLearner
open P13.MCFG.TupleLearning.Candidates

variable {A : Type*} [DecidableEq A]

local instance arityTextWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

structure Prefix (A : Type*) where
  seen : List (Word A)
  code : List (Word A)
  repeated : Bool

def erase (q : Prefix A) : State (Word A) :=
  ⟨q.seen.toFinset,q.code.toFinset,q.repeated⟩

def update (test : List (Word A)→Word A→Work Bool) (q : Prefix A) (x : Word A) :
    Work (Prefix A) :=
  let old := mem wordCmp x q.seen
  let ans := test q.code x
  let reset := !q.repeated && old.value
  let z := x::q.seen
  ⟨⟨z,if !ans.value || reset then z else q.code,q.repeated || reset⟩,
    old.steps+ans.steps+5⟩

theorem update_correct (test : List (Word A)→Word A→Work Bool)
    (F : Machine (Word A)) (hF : ∀ ds x,(test ds x).value=F.accepts ds.toFinset x)
    (q : Prefix A) (x : Word A) :
    erase (update test q x).value=F.step (erase q) x := by
  have hb : (mem wordCmp x q.seen).value=decide (x∈q.seen.toFinset) := Bool.eq_iff_iff.mpr (by
    rw [mem_spec wordCmp wordCmp_exact,decide_eq_true_eq,List.mem_toFinset])
  simp only [update,erase,Machine.step,Machine.firstRepeat,hb,hF,List.toFinset_cons]
  split <;> simp [List.toFinset_cons]

theorem update_steps (test : List (Word A)→Word A→Work Bool) (q : Prefix A) (x : Word A) :
    (update test q x).steps≤(test q.code x).steps+6+mass q.seen*(x.length+2) := by
  have h := any_steps (wordCmp x) q.seen (x.length+1) (fun y _ => eqWord_steps _ _)
  have hn := Nat.mul_le_mul_right (x.length+2) (mass_length q.seen)
  change (any (wordCmp x) q.seen).steps≤1+q.seen.length*(x.length+2) at h
  change (any (wordCmp x) q.seen).steps+(test q.code x).steps+5≤_
  omega

theorem update_suffix (test : List (Word A)→Word A→Work Bool) (q : Prefix A) (x : Word A)
    (h : q.code <:+ q.seen) : (update test q x).value.code <:+ (update test q x).value.seen := by
  unfold update
  dsimp only
  split
  · exact List.suffix_refl _
  · exact h.trans (List.suffix_cons x _)

omit [DecidableEq A] in
theorem mass_mono_suffix {a b : List (Word A)} (h : a <:+ b) : mass a≤mass b := by
  obtain ⟨u,rfl⟩ := h
  simp only [mass,List.map_append,List.sum_append]
  exact Nat.le_add_left ..

def run (test : List (Word A)→Word A→Work Bool) (ds : List (Word A)) : Prefix A :=
  ds.foldl (fun q x => (update test q x).value) ⟨[],[],false⟩

theorem run_suffix (test : List (Word A)→Word A→Work Bool) (ds : List (Word A)) :
    (run test ds).code <:+ (run test ds).seen := by
  induction ds using List.reverseRecOn with
  | nil => exact List.suffix_refl _
  | append_singleton ds x ih =>
    simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] using update_suffix test (run test ds) x ih

theorem run_seen (test : List (Word A)→Word A→Work Bool) (ds : List (Word A)) :
    (run test ds).seen=ds.reverse := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds x ih =>
    simp [run,List.foldl_append,update,←ih]

theorem run_correct (test : List (Word A)→Word A→Work Bool)
    (F : Machine (Word A)) (hF : ∀ ds x,(test ds x).value=F.accepts ds.toFinset x) (ds : List (Word A)) :
    erase (run test ds)=F.run ds := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds x ih =>
    have hu : run test (ds++[x])=(update test (run test ds) x).value := by simp [run,List.foldl_append]
    rw [hu,update_correct test F hF,ih,F.run_append_one]

theorem prefix_mass_bound (test : List (Word A)→Word A→Work Bool) (ds : List (Word A)) :
    mass (run test ds).code≤mass ds := by
  have h := mass_mono_suffix (run_suffix test ds)
  simpa [run_seen,mass,List.map_reverse,List.sum_reverse] using h

theorem prefix_update_budget (test : List (Word A)→Word A→Work Bool)
    (bound : ℕ→ℕ→ℕ) (hB : ∀ ds x,(test ds x).steps≤bound (mass ds) x.length)
    (hMono : ∀ {a b n : ℕ},a≤b → bound a n≤bound b n) (ds : List (Word A)) (x : Word A) :
    (update test (run test ds) x).steps≤bound (mass ds) x.length+6+mass ds*(x.length+2) := by
  have h := update_steps test (run test ds) x
  have hL : mass (run test ds).seen=mass ds := by rw [run_seen]; simp [mass]
  rw [hL] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right
    ((hB _ _).trans (hMono (prefix_mass_bound test ds))) _) _)

end P13.OperatorTexts.Metered
