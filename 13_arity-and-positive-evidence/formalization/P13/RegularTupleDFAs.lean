import P13.RegularTupleRefinement
import Mathlib.Computability.DFA

/-! A finite DFA family actually supplies the recognizer used by the
regular-label compilation. Opposite composition reads input left to
right. All cell recognizers are evaluated on the same serialization. -/
namespace P13.RegularTupleLabels

open P11.FixedTyping P13.TupleContext

variable {A : Type} {Q : Type*}

def dfaAction (D : DFA A Q) : Word A →* (Function.End Q)ᵐᵒᵖ where
  toFun w := MulOpposite.op (fun q => D.evalFrom q w.toList)
  map_one' := rfl
  map_mul' u v := by
    apply MulOpposite.unop_injective
    funext q
    change D.evalFrom q ((u*v).toList)=D.evalFrom (D.evalFrom q u.toList) v.toList
    rw [FreeMonoid.toList_mul]
    exact List.foldl_append

variable {J : Type*} {Qj : J→Type*}

def jointAction (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) :
    Word (A⊕Unit)→* (∀ j, (Function.End (Qj j))ᵐᵒᵖ) where
  toFun w := fun j => dfaAction (Ds j) w
  map_one' := funext (fun j => (dfaAction (Ds j)).map_one)
  map_mul' u v := funext (fun j => (dfaAction (Ds j)).map_mul u v)

def labels (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) {d : ℕ} (x : Tuple A d) : Set J :=
  {j | (serialize x).toList∈(Ds j).accepts}

def RegularPromise (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) (h : ℕ) (L : Set (Word A)) : Prop :=
  ∀ d, 0<d → d≤h → ∀ {x y : Tuple A d}, labels Ds x=labels Ds y →
    (∃ E : TupleContext A d, E.accepts L x ∧ E.accepts L y) →
    distribution L x=distribution L y

theorem dfa_labels_eq (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) {d : ℕ} {x y : Tuple A d}
    (h : type (compiledType (jointAction Ds)) x=type (compiledType (jointAction Ds)) y) :
    labels Ds x=labels Ds y := by
  ext j
  have hP := congrFun (equal_serialized (jointAction Ds) h) j
  have he := congrFun (congrArg MulOpposite.unop hP) (Ds j).start
  change (Ds j).evalFrom (Ds j).start (serialize x).toList=
    (Ds j).evalFrom (Ds j).start (serialize y).toList at he
  change (Ds j).evalFrom (Ds j).start (serialize x).toList∈(Ds j).accept ↔
    (Ds j).evalFrom (Ds j).start (serialize y).toList∈(Ds j).accept
  rw [he]

theorem dfa_promise (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) {h : ℕ} {L : Set (Word A)}
    (hR : RegularPromise Ds h L) : SubUpTo (compiledType (jointAction Ds)) L h := by
  intro d hd hdh x y ht hShare
  exact ⟨ht,hR d hd hdh (dfa_labels_eq Ds ht) hShare⟩

theorem dfa_label_representative (Ds : ∀ j, DFA (A⊕Unit) (Qj j))
    {h d : ℕ} {L : Set (Word A)} (hR : RegularPromise Ds h L)
    (hd : 0<d) (hdh : d≤h) {x y z : Tuple A d}
    (hLabel : labels Ds x=labels Ds y)
    (hType : type (compiledType (jointAction Ds)) x=type (compiledType (jointAction Ds)) z)
    {E : TupleContext A d} (hx : E.accepts L x) (hy : E.accepts L y)
    (hz : distribution L x=distribution L z) :
    labels Ds y=labels Ds z ∧ distribution L y=distribution L z :=
  ⟨hLabel.symm.trans (dfa_labels_eq Ds hType), (hR d hd hdh hLabel ⟨E,hx,hy⟩).symm.trans hz⟩

open P13.Lower P13.Completion P13.MCFG
open P13.MainEvidence P13.MCFG.TupleLearning.NativeLearner

def DfaAdmitted (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) {N : Type}
    (G : CountedMCFG A N) (T f h : ℕ) : Prop :=
  G.grammar.Good ∧ (∀ X, G.grammar.fan X≤f) ∧ G.UsesAllLabels ∧
    0<T ∧ ThicknessLE G.grammar G.start T ∧ RegularPromise Ds h G.lang

theorem dfa_admitted (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) {N : Type}
    {G : CountedMCFG A N} {T f h : ℕ} (hD : DfaAdmitted Ds G T f h) :
    Admitted (compiledType (jointAction Ds)) G T f h :=
  ⟨hD.1,hD.2.1,hD.2.2.1,hD.2.2.2.1,hD.2.2.2.2.1,dfa_promise Ds hD.2.2.2.2.2⟩

theorem regular_cell_operator [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (Qj j)] [∀ j, DecidableEq (Qj j)]
    (Ds : ∀ j, DFA (A⊕Unit) (Qj j)) {f h : ℕ} (hf : 0<f) (hfh : f≤h) (h2 : 2≤h) :
    ∃ op : Operator A, OperatorTexts.Valid op.build op.lang {L | RegularPromise Ds h L} ∧
      ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool),
        DfaAdmitted Ds G T f h → ∃ F : Finset (Word A),
          OperatorTexts.Characteristic op.build op.lang (withEmpty G.lang e) F ∧
          P13.MainEvidence.cost F≤c*(G.g+T+1)^d := by
  classical
  letI (j : J) : Fintype ((Function.End (Qj j))ᵐᵒᵖ) :=
    Fintype.ofEquiv (Qj j→Qj j) MulOpposite.opEquiv
  let M := (jointAction Ds |> serializedType).srange
  letI : Fintype M := Fintype.ofFinite _
  let t := compiledType (jointAction Ds)
  letI : Nonempty M := ⟨t (letter (Classical.choice inferInstance))⟩
  obtain ⟨op,hV,c,d,hB⟩ := positive_operators t hf hfh (compiledType_onto _) (.inl h2)
  refine ⟨op,fun K L hL hK => hV K L (dfa_promise Ds hL) hK,c,d,?_⟩
  intro N _ G T e hD
  exact hB G T e (dfa_admitted Ds hD)


end P13.RegularTupleLabels
