import P13.PhysicalCounting.CountingConcreteLayout
import P13.PhysicalDiagnosticCapacity

/-! A single concrete prepared program for raw transformation tables. Its
code and column allocation do not depend on their dimensions. The inputs
to this theorem are the numerical values a blank initializer must set. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def initialColumn (n m w : ℕ) (k : Fin size) : ℕ :=
  let b := n^2-1
  let V := vertexWidth n m b
  match k.val with
  | 45 | 66 => 1
  | 46 => 2
  | 47 => b
  | 49 => w
  | 50 => m
  | 51 => m*w
  | 53 => n
  | 54 => b+1
  | 60 | 67 => V
  | 62 => (firstIndex n m b).val
  | 70 => V-1
  | 71 => (lastIndex n m b).val
  | _ => 0

def initialValues (n m w : ℕ) (ws : List (Row size)) : Prop :=
  ∀ k,value (column k ws)=initialColumn n m w k

private theorem initial_fixed {n m w : ℕ} (ws : List (Row size)) (h : initialValues n m w ws) :
    walk.fixedBank n m (n^2-1) w ws := by
  intro kv hk
  rw [h]
  simp only [OracleWalkLayout.constants,OracleWalkLayout.seedConstants,walk,edge,List.mem_append,
    List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with ((he|he|he|he|he|he|he|he)|(he|he|he|he|he))|(he|he|he|he|he) <;> subst kv <;> rfl

private theorem layer_card_zero {v : ℕ} (e : Fin v→Fin v→Bool) (s : Fin v) :
    (layer (adjacencyStep e) s 0).card=1 := by
  have he : layer (adjacencyStep e) s 0={s} := by
    ext t
    rw [mem_layer,Finset.mem_singleton,walk_spec]
    constructor
    · rintro ⟨w,h,hLen⟩
      have hNil : w=[] := List.length_eq_zero_iff.mp (by omega)
      subst w
      exact h.symm
    · intro h
      exact ⟨[],h.symm,by simp⟩
  simp [he]

theorem numeric_layer_entry {n m w W : ℕ} (d : Fin n→Fin m→Fin n)
    (ws : List (Row size)) (hLen : ws.length=W) (h : initialValues n m w ws) :
    LayerBank layerLayout w W d (firstIndex n m (n^2-1)) (lastIndex n m (n^2-1)) 0
      (vertexWidth n m (n^2-1)-1) ws := by
  let V := vertexWidth n m (n^2-1)
  have hPos : 0<V := Nat.zero_lt_of_lt (firstIndex n m (n^2-1)).isLt
  refine ⟨hLen,initial_fixed ws h,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  all_goals (try rw [h]; try rfl)
  exact (layer_card_zero _ _).symm

def fixedProgram := program (countingLayerDriver layerLayout)
def fixedMachine := compile fixedProgram

theorem fixed_prepared_test_on {n m w ell N : ℕ} (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (hn : 0<n) (hm : 0<m) (hw : 0<w) (hs : n≤2^w) (hwEll : w≤ell+1)
    (hInput : n*(m*w)<2^ell)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row size))
    (hLen : ws.length=diagnosticRegisterWidth ell) (hVals : initialValues n m w ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws)
    (hr : t (origin+1+size*diagnosticRegisterWidth ell)=marker) :
    let start := encode (mapConfig (pc (0 : Fin 13)) (countingLayerAt layerLayout 0 origin t))
    (∃ as, Within fixedMachine x (2*(origin+1+size*diagnosticRegisterWidth ell)+1) start as ∧
      read (unboundedStep fixedMachine x) start as=none) ↔ TableCondition d := by
  have hW : w<diagnosticRegisterWidth ell := by unfold diagnosticRegisterWidth; omega
  obtain ⟨hV,hT⟩ := diagnostic_numeric_capacity hn hm hw hInput
  have geom := layerGeometry hs hw hW hT hV
  exact compiled_prepared_automaton_test_on layerLayout geom d x hx hn hm origin t ws
    (numeric_layer_entry d ws hLen hVals) hl hRows hr

theorem fixed_prepared_test {n m w ell : ℕ} (d : Fin n→Fin m→Fin n)
    (hn : 0<n) (hm : 0<m) (hw : 0<w) (hs : n≤2^w) (hwEll : w≤ell+1)
    (hInput : n*(m*w)<2^ell)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row size))
    (hLen : ws.length=diagnosticRegisterWidth ell) (hVals : initialValues n m w ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws)
    (hr : t (origin+1+size*diagnosticRegisterWidth ell)=marker) :
    let x := raw hs d
    let start := encode (mapConfig (pc (0 : Fin 13)) (countingLayerAt layerLayout 0 origin t))
    (∃ as, Within fixedMachine x (2*(origin+1+size*diagnosticRegisterWidth ell)+1) start as ∧
      read (unboundedStep fixedMachine x) start as=none) ↔ TableCondition d :=
  fixed_prepared_test_on d (raw hs d) (raw_dense_prefix hs d)
    hn hm hw hs hwEll hInput origin t ws hLen hVals hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
