import P13.LogspaceRuntime.CountingRoundMachine
import P13.LogspaceRuntime.WorkTapeCounting

/-! A single execution machine for the inductive-counting verifier.
A branch accepts only after it verifies every layer and the last
exact-total survey omits the target. The read-only graph is external
to the writable indexed registers. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

open P11.Complexity.IndexedMachine

variable {Q A : Type*} [DecidableEq Q] [Fintype Q]

abbrev LayerReg := ℕ × ℕ × ℕ -- rounds left, depth, certified total
abbrev LayerCall (Q : Type*) := (ℕ × ℕ) × RoundFrame Q
abbrev LayerFrame (Q : Type*) := Frame LayerReg (LayerCall Q)

def layerEntry (n : ℕ) : LayerReg → Choice A → Plan LayerReg (LayerCall Q) ℕ
  | (0,_,c), _ => .answer c
  | (_+1,k,c), _ => .invoke ((k,c),.inl (n,0))

def layerResume : LayerReg → ℕ → Option LayerReg
  | (0,_,_), _ => none
  | (k+1,t,_), c => some (k,t+1,c)

omit [Fintype Q] in
def layerCode (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (n : ℕ)
    (edge : Q → Q → Bool) : Code (LayerFrame Q) (Choice A) ℕ :=
  driver (paramCode (fun p : ℕ × ℕ => roundCode d vertex s n p.1 p.2 edge))
    (layerEntry n) layerResume

private theorem layer_iter_exact (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (n : ℕ)
    (edge : Q → Q → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    (hn : (down vertex n).Nodup) (ha : ∀ q, q ∈ down vertex n)
    (r k ans : ℕ) :
    Iter (paramCode (fun p : ℕ × ℕ => roundCode d vertex s n p.1 p.2 edge))
      (layerEntry n) layerResume (r,k,(layer d s k).card) ans ↔
      ans=(layer d s (k+r)).card := by
  induction r generalizing k ans with
  | zero =>
    constructor
    · intro h
      cases h with
      | answer h => simpa [layerEntry,eq_comm] using h
      | again h => simp [layerEntry] at h
      | invoke h => simp [layerEntry] at h
    · intro h
      subst ans
      exact Iter.answer (a:=.inl false) rfl
  | succ r ih =>
    constructor
    · intro h
      cases h with
      | answer h => simp [layerEntry] at h
      | again h => simp [layerEntry] at h
      | @invoke _ _ i c t _ hi hw hr ht =>
        simp [layerEntry] at hi
        subst i
        simp [layerResume] at hr
        subst t
        rw [param_run_iff,round_run_iff] at hw
        have hc : c = (layer d s (k+1)).card :=
          Counts.exact d s edge he _ hn ha (.step (Counts.complete d s edge he _ hn ha k) hw)
        rw [hc] at ht
        have hh := (ih (k+1) ans).mp ht
        simpa only [Nat.add_right_comm k 1 r,Nat.add_assoc] using hh
    · intro h
      have hc : NextCount d s edge k (layer d s k).card (down vertex n) (down vertex n)
          (layer d s (k+1)).card := by
        have hh := Counts.complete d s edge he _ hn ha (k+1)
        cases hh with
        | step prev cur =>
          rw [Counts.exact d s edge he _ hn ha prev] at cur
          exact cur
      refine Iter.invoke (a:=.inl false) rfl
        ((param_run_iff _ _ _ _).mpr ((round_run_iff _ _ _ _ _ _ _ _).mpr hc)) rfl
        ((ih (k+1) ans).mpr ?_)
      simpa only [Nat.add_right_comm k 1 r,Nat.add_assoc] using h

theorem layer_run_exact (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (n : ℕ)
    (edge : Q → Q → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    (hn : (down vertex n).Nodup) (ha : ∀ q, q ∈ down vertex n) (k c : ℕ) :
    Run (layerCode d vertex s n edge) (.inl (k,0,1)) c ↔ c=(layer d s k).card := by
  rw [layerCode,driver_iff,Counts.exact d s edge he _ hn ha Counts.start]
  simpa only [Nat.zero_add] using layer_iter_exact d vertex s n edge he hn ha k 0 c

omit [Fintype Q] in
/-- The final total is stored unchanged and compared at the end of
the final survey. Skip choices cannot fake an accepted total. -/
def finalCode (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth : ℕ) :
    Code (ℕ × Frame ScanReg (WalkReg Q)) (Choice A) Unit :=
  paramCode (fun c => filterCode (scanCode d vertex s depth (fun x => decide (x=z)))
    (fun p => if p.1=c ∧ p.2=false then some () else none))

omit [Fintype Q] in
theorem final_run_iff (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth n c : ℕ) :
    Run (finalCode d vertex s z depth) (c,.inl (n,0,false)) () ↔
      Survey d s depth (fun x => decide (x=z)) (down vertex n) c false := by
  change Run (paramCode (fun c => filterCode (scanCode d vertex s depth (fun x => decide (x=z)))
      (fun p => if p.1=c ∧ p.2=false then some () else none))) (c,.inl (n,0,false)) () ↔ _
  rw [param_run_iff,filter_run_iff]
  constructor
  · rintro ⟨⟨v,b⟩,hv,h⟩
    by_cases he : v=c ∧ b=false
    · obtain ⟨rfl,rfl⟩ := he
      exact (survey_run_iff _ _ _ _ _ _ _ _).mp hv
    · simp [he] at h
  · intro h
    exact ⟨(c,false),(survey_run_iff _ _ _ _ _ _ _ _).mpr h,by simp⟩

omit [Fintype Q] in
def nonreachCode (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q)
    (n depth : ℕ) (edge : Q → Q → Bool) :
    Code (LayerFrame Q ⊕ (ℕ × Frame ScanReg (WalkReg Q))) (Choice A) Unit :=
  thenCode (layerCode d vertex s n edge) (fun c => (c,.inl (n,0,false)))
    (finalCode d vertex s z depth)

theorem nonreach_run_iff (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (n depth : ℕ)
    (edge : Q → Q → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y)
    (hn : (down vertex n).Nodup) (ha : ∀ q, q ∈ down vertex n) :
    Run (nonreachCode d vertex s z n depth edge) (.inl (.inl (depth,0,1))) () ↔
      ¬ Walk d z depth s := by
  rw [nonreachCode,then_run_iff]
  constructor
  · rintro ⟨c,hc,hs⟩
    obtain rfl := (layer_run_exact d vertex s n edge he hn ha _ _).mp hc
    exact (survey_nonmember_iff d s z depth _ hn ha).mp
      ((final_run_iff d vertex s z depth n _).mp hs)
  · intro h
    refine ⟨(layer d s depth).card,(layer_run_exact d vertex s n edge he hn ha _ _).mpr rfl,?_⟩
    exact (final_run_iff d vertex s z depth n _).mpr
      ((survey_nonmember_iff d s z depth _ hn ha).mpr h)

end P11.FixedTyping.LabelledGraph.Stream.Machine
