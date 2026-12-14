import P13.WordRuntime.MeteredSpanBounds
import P11.ExecutableWordObserver

/-! End-to-end polynomial cost in the explicit list-work model.
The executable update agrees with the already proved first-repeat
learner after forgetting list order, repetitions, and the meter. -/
namespace P11.WordWork.Update

open P11.WordWork.Factors P11.WordWork.Span
open P11.FixedTyping P11.FixedTyping.DirectWordRec FreeMonoid

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]

private theorem numericSolve (B : ℕ) (h : 1≤B) :
    Chart.solveCap (B^5) (6*B) 2 (4*B^9) B≤1000*B^30 := by
  have mono {i : ℕ} (hi : i≤30) : B^i≤B^30 := Nat.pow_le_pow_right h hi
  have h₀ : 1≤B^30 := by simpa using mono (show 0≤30 by decide)
  have h₁ : B≤B^30 := by simpa using mono (show 1≤30 by decide)
  simp only [Chart.solveCap,Chart.scanCap,Chart.memCap,Chart.ruleCap]
  nlinarith only [h₀,h₁,mono (show 5≤30 by decide),mono (show 6≤30 by decide),
    mono (show 7≤30 by decide),mono (show 10≤30 by decide),mono (show 15≤30 by decide),
    mono (show 16≤30 by decide),mono (show 19≤30 by decide),mono (show 20≤30 by decide),
    mono (show 24≤30 by decide),mono (show 25≤30 by decide)]

theorem query_steps (f : A → S) (ds : List (List A)) (w : List A) (B : ℕ)
    (hB : budget ds+w.length+1≤B) : (query f ds w).steps≤1500*B^30 := by
  let G := (compile f ds).value
  let U := pool G w
  let R := combined G w
  let F := finals G w
  have hb₀ : 1≤budget ds := by simp [budget]
  have hb : 1≤B := by omega
  have hs : budget ds≤B := by omega
  have hw : w.length+1≤B := by omega
  obtain ⟨hc,hn,hi,he,hl,hu,hp⟩ := compile_bounds f ds
  obtain ⟨hU,hUc,hR,hRc,hF,hFc⟩ := prepare_bounds G w B hw
    (hn.trans (Nat.pow_le_pow_left hs _)) (hi.trans hs) (he.trans (Nat.pow_le_pow_left hs _))
    (hl.trans (Nat.pow_le_pow_left hs _)) (hu.trans (Nat.pow_le_pow_left hs _))
    (hp.trans (Nat.pow_le_pow_left hs _))
  have hheads : ∀ r ∈ R.value, r.1 ∈ U.value := fun r hr =>
    (pool_mem G w r.1).mpr (compiled_closed f ds w r hr).1
  have hprem : ∀ r ∈ R.value, r.2 ⊆ U.value := fun r hr x hx =>
    (pool_mem G w x).mpr ((compiled_closed f ds w r hr).2 x hx)
  have hfinal : F.value ⊆ U.value := fun x hx => (pool_mem G w x).mpr (compiled_finals f ds w x hx)
  have hsize (x y : Cell w) (hx : x ∈ U.value) : (cellEq x y).steps≤6*B := by
    obtain ⟨l,r,hr⟩ := compile_names.mp ((pool_mem G w x).mp hx)
    have h := datum_le_budget hr
    simp only [List.length_append] at h
    have hcmp := eqWord_steps x.1 y.1
    simp only [cellEq,both,eqAtom]
    omega
  have hrc : ∀ r ∈ R.value, r.2.length≤2 := by
    intro r hr
    have hh := (combined_mem G w r).mp hr
    cases hh <;> simp
  have hh := (Chart.solve_steps cellEq U.value R.value F.value (B^5) (6*B) 2 (4*B^9) B
    hU hF hR hrc hheads hprem hfinal (fun x hx y => hsize x y hx)).trans (numericSolve B hb)
  have hcp := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 8))
  have mono {i : ℕ} (hi : i≤30) : B^i≤B^30 := Nat.pow_le_pow_right hb hi
  have h₀ : 1≤B^30 := by simpa using mono (show 0≤30 by decide)
  have h₁ : B≤B^30 := by simpa using mono (show 1≤30 by decide)
  change (compile f ds).steps+(U.steps+R.steps+F.steps+
    (Chart.solve cellEq U.value R.value F.value).steps+3)+1≤1500*B^30
  nlinarith only [hcp,hUc,hRc,hFc,hh,h₀,h₁,mono (show 5≤30 by decide),mono (show 8≤30 by decide),
    mono (show 10≤30 by decide)]

structure State (A : Type*) where
  seen : List (List A)
  code : List (List A)
  repeated : Bool

def initial : State A := ⟨[],[],false⟩

def tick (f : A → S) (q : State A) (x : List A) : Work (State A) :=
  let seen := x::q.seen
  let prior := mem eqWord x q.seen
  let good := query f q.code x
  let repeated := !q.repeated && prior.value
  let code := if !good.value || repeated then seen else q.code
  ⟨⟨seen,code,q.repeated || repeated⟩,prior.steps+good.steps+9⟩

theorem tick_suffix (f : A → S) (q : State A) (x : List A) (h : q.code <:+ q.seen) :
    (tick f q x).value.code <:+ (tick f q x).value.seen := by
  simp only [tick]
  split
  · exact List.suffix_refl _
  · exact h.trans (List.suffix_cons x _)

omit [DecidableEq A] in
private theorem suffix_budget {xs ys : List (List A)} (h : xs <:+ ys) :
    budget xs≤budget ys := by
  obtain ⟨pre,rfl⟩ := h
  simp [budget,List.map_append,List.sum_append]

/-- Whole-update polynomial in the manuscript's prefix cost, with a
constant-size RAM charge for fixed observer operations, index tests,
and control. Equality of words is charged per tested symbol. -/
theorem tick_steps (f : A → S) (q : State A) (x : List A) (h : q.code <:+ q.seen) :
    (tick f q x).steps≤1600*(budget (x::q.seen))^30 := by
  let B := budget (x::q.seen)
  have hB : B=budget q.seen+x.length+1 := by simp [B,budget]; omega
  have hq : budget q.code+x.length+1≤B := by rw [hB]; have := suffix_budget h; omega
  have hd : x.length+1≤B := by omega
  have hL : q.seen.length≤B := (length_le_budget q.seen).trans (by omega)
  have hb : 1≤B := by omega
  have hcmp := (any_steps (eqWord x) q.seen B (fun y _ => (eqWord_steps x y).trans hd)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _)
  have hgood := query_steps f q.code x B hq
  have h₀ : 1≤B^30 := by simpa using Nat.pow_le_pow_left hb 30
  have h₁ : B≤B^30 := by simpa using Nat.pow_le_pow_right hb (show 1≤30 by decide)
  have h₂ : B^2≤B^30 := Nat.pow_le_pow_right hb (by decide)
  change (any (eqWord x) q.seen).steps+(query f q.code x).steps+9≤1600*B^30
  nlinarith only [hcmp,hgood,h₀,h₁,h₂]

/-- Materialize the explicit output grammar as well as updating
the stored code. The emitted table is not left behind an uncharged
decoding operation. -/
def tickWithGrammar (f : A → S) (q : State A) (x : List A) :
    Work (State A × SpelledRules A) :=
  (tick f q x).thenDo (fun r =>
    (compile f r.code).thenDo (fun G => Work.ret (r,G)))

theorem tickWithGrammar_steps (f : A → S) (q : State A) (x : List A) (h : q.code <:+ q.seen) :
    (tickWithGrammar f q x).steps≤1800*(budget (x::q.seen))^30 := by
  let B := budget (x::q.seen)
  let r := (tick f q x).value
  have hb : 1≤B := by simp [B,budget]
  have hcode : budget r.code≤B := suffix_budget (tick_suffix f q x h)
  have hcompile := (compile_bounds f r.code).1
  have hc : (compile f r.code).steps≤100*B^8 :=
    hcompile.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcode _))
  have ht := tick_steps f q x h
  change (tick f q x).steps≤1600*B^30 at ht
  have he : B^8≤B^30 := Nat.pow_le_pow_right hb (by decide)
  have h₀ : 1≤B^30 := by simpa using Nat.pow_le_pow_left hb 30
  change (tick f q x).steps+((compile f r.code).steps+1+1)+1≤1800*B^30
  omega

section Correctness
variable [Fintype A]
local instance updateWordEq : DecidableEq (FreeMonoid A) := wordListDecEq
local instance updateTypeEq : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def sample (ds : List (List A)) : Finset (FreeMonoid A) := (ds.map ofList).toFinset

omit [Fintype A] in
theorem sample_mem (x : List A) (ds : List (List A)) :
    ofList x ∈ sample ds ↔ x ∈ ds := by
  simp [sample,ofList.injective.eq_iff]

omit [Fintype A] in
theorem sample_cons (x : List A) (ds : List (List A)) :
    sample (x::ds) = insert (ofList x) (sample ds) := by simp [sample]

omit [Fintype A] in
private theorem sample_data (ds : List (List A)) :
    data ds.toFinset = (sample ds : Set (FreeMonoid A)) := by
  ext w
  let x := w.toList
  have he : ofList x = w := ofList_toList _
  rw [← he]
  change x ∈ ds.toFinset ↔ ofList x ∈ sample ds
  rw [List.mem_toFinset,sample_mem]

def erase (q : State A) : P11.TextLearner.State (FreeMonoid A) :=
  ⟨sample q.seen,sample q.code,q.repeated⟩

private theorem letter_accepts (f : A → S) (D : Finset (FreeMonoid A)) (x : FreeMonoid A) :
    (machineFromLetterTypes f).accepts D x = accepts (tableTyping f) D x := rfl

set_option maxHeartbeats 1200000 in
/-- Each step is the paper's first-repeat learner, not just a
different learner that happens to learn the same class. -/
theorem tick_correct (f : A → S) (q : State A) (x : List A) :
    erase (tick f q x).value = (machineFromLetterTypes f).step (erase q) (ofList x) := by
  have he : (query f q.code x).value = accepts (tableTyping f) (sample q.code) (ofList x) := by
    apply Bool.eq_iff_iff.mpr
    rw [query_spec,accepts_spec,sample_data]
  have hm : (mem eqWord x q.seen).value = decide (ofList x ∈ sample q.seen) := by
    apply Bool.eq_iff_iff.mpr
    rw [mem_spec eqWord eqWord_spec,decide_eq_true_eq,sample_mem]
  simp only [tick,erase,P11.TextLearner.Machine.step,P11.TextLearner.Machine.firstRepeat]
  rw [he,hm,letter_accepts]
  simp only [sample_cons]
  split <;> simp only [sample_cons]


def run (f : A → S) (σ : List (List A)) : State A :=
  σ.foldl (fun q x => (tick f q x).value) initial

omit [Fintype A] in
theorem run_suffix (f : A → S) (σ : List (List A)) : (run f σ).code <:+ (run f σ).seen := by
  induction σ using List.reverseRecOn with
  | nil => exact List.suffix_refl _
  | append_singleton σ x ih =>
    simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] using
      tick_suffix f (run f σ) x ih

omit [Fintype A] in
theorem run_seen (f : A → S) (σ : List (List A)) : (run f σ).seen = σ.reverse := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ x ih =>
    simp [run,List.foldl_append,tick,List.reverse_append,← ih]

theorem run_correct (f : A → S) (σ : List (List A)) :
    erase (run f σ) = (machineFromLetterTypes f).run (σ.map ofList) := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ x ih =>
    have h : run f (σ++[x]) = (tick f (run f σ) x).value := by
      simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [h,tick_correct,ih,List.map_append,List.map_cons,List.map_nil,
      P11.TextLearner.Machine.run_append_one]

omit [Fintype A] in
theorem prefix_steps (f : A → S) (σ : List (List A)) (x : List A) :
    (tick f (run f σ) x).steps≤1600*(2+(σ.map (fun w => w.length+1)).sum+(x.length+1))^30 := by
  have h := tick_steps f (run f σ) x (run_suffix f σ)
  have he : budget (x::(run f σ).seen)=1+(σ.map (fun w => w.length+1)).sum+(x.length+1) := by
    simp only [budget,run_seen,List.map_cons,List.sum_cons,List.map_reverse,List.sum_reverse]
    omega
  rw [he] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- The compiled output has exactly the reconstructed language of
the reference learner at the next prefix. -/
theorem tickWithGrammar_lang (f : A → S) (q : State A) (x : List A) :
    (tickWithGrammar f q x).value.2.raw.lang =
      (machineFromLetterTypes f).lang ((machineFromLetterTypes f).step (erase q) (ofList x)).code := by
  let r := (tick f q x).value
  change (compile f r.code).value.raw.lang = _
  rw [compile_lang,sample_data,← tick_correct]
  rfl

omit [Fintype A] in
theorem prefix_steps_with_grammar (f : A → S) (σ : List (List A)) (x : List A) :
    (tickWithGrammar f (run f σ) x).steps≤1800*(2+(σ.map (fun w => w.length+1)).sum+(x.length+1))^30 := by
  have h := tickWithGrammar_steps f (run f σ) x (run_suffix f σ)
  have he : budget (x::(run f σ).seen)=1+(σ.map (fun w => w.length+1)).sum+(x.length+1) := by
    simp only [budget,run_seen,List.map_cons,List.sum_cons,List.map_reverse,List.sum_reverse]
    omega
  rw [he] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end Correctness

end P11.WordWork.Update
