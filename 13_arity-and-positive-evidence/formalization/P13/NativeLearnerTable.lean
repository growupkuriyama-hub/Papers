import P13.NativeLearnerLabels

/-! Compile the finite catalogue into one native MCFG, with a
fresh start and constants for raw data. The finite table is exact. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.MCFG.FanOne
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))

def testedRule (a : Case A f) (h : a.2.2.2.2∈namesTable B s c K a.2.2.2.1) : TaggedRule B f := by
  rcases a with ⟨r,src,dst,p,x,ys⟩
  have hNames := (names_exact B s c K p x ys).mp h
  exact ⟨named B dst x hNames.1,⟨r,fun i => named B (src i) (ys i) (hNames.2.1 i),p.val⟩⟩

set_option maxHeartbeats 2000000 in
def testedTable (M : RowSource A f) (R : ℕ) : Finset (TaggedRule B f) :=
  (catalogue B s c K M R).attach.image
    (fun (a : {a : Case A f // a∈catalogue B s c K M R}) =>
      let e := catalogue_sound B s c K M R a.val a.property
      testedRule B s c K a.val e.2.2)

def dataTable : Finset (TaggedRule B f) :=
  (K.filter (fun w => w≠1)).attach.image
    (fun (w : {w : Word A // w∈K.filter (fun w => w≠1)}) =>
      have hp : w.val≠(1 : Word A) := (Finset.mem_filter.mp w.property).2
      dataLiteral B ⟨w.val,hp⟩)

def startTable (hf : 0<f) : Finset (TaggedRule B f) :=
  ((tuples B 1).filter (fun x => c (x 0).val∈K)).attach.image
    (fun x => startLink B hf x.val ((tuple_exact B _).mp (Finset.mem_filter.mp x.property).1))

def compiledTable (hf : 0<f) (M : RowSource A f) (R : ℕ) : Finset (TaggedRule B f) :=
  testedTable B s c K M R ∪ dataTable B K ∪ startTable B c K hf

def compiledGrammar (hf : 0<f) (M : RowSource A f) (R : ℕ) : Grammar A (Label B f) where
  fan := fan B
  fan_pos := fan_pos B
  rules X := {p | (⟨X,p⟩ : TaggedRule B f)∈compiledTable B s c K hf M R}

def compiled (hf : 0<f) (M : RowSource A f) (R : ℕ) : CountedMCFG A (Label B f) where
  grammar := compiledGrammar B s c K hf M R
  start := start B
  rootFan := rfl
  ruleTable := compiledTable B s c K hf M R
  exactRules _ := Iff.rfl

end P13.MCFG.TupleLearning.NativeLearner
