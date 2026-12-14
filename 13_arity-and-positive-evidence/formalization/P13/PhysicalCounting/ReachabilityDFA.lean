import P13.PhysicalCounting.FleischerJackTotalRawWriter

/-! DFA nonemptiness starts from the elementary reachability reduction.
A letter names the requested next vertex. Failed requests enter the
nonaccepting sink. The empty word handles equal source and target. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter Relation

def live {n : ℕ} (v : Fin n) : Fin (n+1) := ⟨v.val, by omega⟩
def sink (n : ℕ) : Fin (n+1) := ⟨n, by omega⟩

theorem live_injective {n : ℕ} : Function.Injective (@live n) :=
  fun _ _ h => Fin.ext (congrArg (fun z : Fin (n+1) => z.val) h)

@[simp] theorem sink_ne_live {n : ℕ} (v : Fin n) : sink n≠live v := by
  intro h
  have h' := congrArg Fin.val h
  change n=v.val at h'
  omega

def step {n : ℕ} (edge : Fin n→Fin n→Bool) (p : Fin (n+1)) (a : Fin n) : Fin (n+1) :=
  if h : p.val<n then if edge ⟨p.val,h⟩ a then live a else sink n else sink n

@[simp] theorem step_sink {n : ℕ} (edge : Fin n→Fin n→Bool) (a : Fin n) :
    step edge (sink n) a=sink n := by simp [step,sink]

@[simp] theorem step_live {n : ℕ} (edge : Fin n→Fin n→Bool) (p a : Fin n) :
    step edge (live p) a=(if edge p a then live a else sink n) := by
  simp [step,live,p.isLt,Fin.eta]

@[simp] theorem read_sink {n : ℕ} (edge : Fin n→Fin n→Bool) (w : List (Fin n)) :
    P11.FixedTyping.LabelledGraph.read (step edge) (sink n) w=sink n := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change P11.FixedTyping.LabelledGraph.read (step edge) (step edge (sink n) a) w=sink n
    rw [step_sink,ih]

theorem read_implies_path {n : ℕ} (edge : Fin n→Fin n→Bool) (p q : Fin n)
    (w : List (Fin n)) (h : P11.FixedTyping.LabelledGraph.read (step edge) (live p) w=live q) :
    ReflTransGen (fun x y => edge x y=true) p q := by
  induction w generalizing p with
  | nil =>
    have e : p=q := live_injective h
    subst q
    exact .refl
  | cons a w ih =>
    change P11.FixedTyping.LabelledGraph.read (step edge) (step edge (live p) a) w=live q at h
    cases he : edge p a
    · simp only [step_live,he,Bool.false_eq_true,if_false,read_sink] at h
      exact (sink_ne_live q h).elim
    · simp only [step_live,he,if_true] at h
      exact (show ReflTransGen (fun x y => edge x y=true) p a from .single he).trans (ih a h)

theorem path_has_read {n : ℕ} (edge : Fin n→Fin n→Bool) {p q : Fin n}
    (h : ReflTransGen (fun x y => edge x y=true) p q) :
    ∃ w, P11.FixedTyping.LabelledGraph.read (step edge) (live p) w=live q := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | @tail b c _ hStep ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w++[c],?_⟩
    rw [read_append,hw]
    simp [P11.FixedTyping.LabelledGraph.read,hStep]

def final {n : ℕ} (target : Fin n) (p : Fin (n+1)) : Bool := decide (p=live target)

theorem accepts_iff_reach {n : ℕ} (edge : Fin n→Fin n→Bool) (start target : Fin n) :
    FleischerJack.accepted (step edge) (live start) (final target) ↔
      ReflTransGen (fun p q => edge p q=true) start target := by
  constructor
  · rintro ⟨w,hw⟩
    exact read_implies_path edge start target w (of_decide_eq_true hw)
  · intro h
    obtain ⟨w,hw⟩ := path_has_read edge h
    exact ⟨w,decide_eq_true hw⟩

/-- The second-stage physical writer actually emits the canonical
transformation table for this DFA. No first-stage writer is claimed. -/
theorem canonical_graph_output_exact {n : ℕ} (edge : Fin n→Fin n→Bool)
    (start target : Fin n) :
    let F := DiagnosticColumns.tableFooterOf (by unfold fjStates; omega : 0<fjStates (n+1))
      (FleischerJack.table (step edge) (live start) (final target))
    RawWriterWitness totalizedDfaWriter
        (encodeDfaSource (step edge) (live start) (final target)) (encodeTableFooter F) ∧
      (Reach (unboundedStep standardDiagnosticMachine (listInput (encodeTableFooter F)))
        (unboundedStart standardDiagnosticMachine) none ↔
        ¬ReflTransGen (fun p q => edge p q=true) start target) := by
  have hn : 0<n := Nat.zero_lt_of_lt start.isLt
  exact ⟨totalized_when_canonical _ _ _ hn,
    (standard_diagnostic_fj_nonempty_alphabet _ _ _ hn).trans
      (not_congr (accepts_iff_reach edge start target))⟩

end P13.Diagnostics.ReachabilityDFA
