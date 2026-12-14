import P13.PhysicalCounting.VirtualFullClosure

set_option maxRecDepth 12000
open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P13.Diagnostics.ReachabilityDFA

example : FixedLogspaceComplete RawPositiveTyping := proposition_9_2
example : FixedLogspaceHard RawEmptyDfa :=
  dfa_emptiness_hard_of_nonacceptance_compiler nonacceptance_to_dfa_emptiness
    logspace_recognizer_preimage deterministic_logspace_compose

private def blankRead : Fin 0→Bool := Fin.elim0

private def emptyWriter : BinaryWriter 1 1 :=
  ⟨⟨0,fun _ _ _ _ => .accept⟩,fun _ _ _ _ => none⟩

private def writeOne : BinaryWriter 1 2 :=
  ⟨⟨0,fun _ _ _ a => if a=0 then .reject else .accept⟩,fun _ _ _ _ => some true⟩

private theorem terminal_space {q c : ℕ} (M : Program q c) (bs : List (Fin c)) :
    Within M blankRead 0 none bs ∧ Within M blankRead 0 (some none) bs := by
  induction bs with
  | nil => exact ⟨.nil trivial,.nil trivial⟩
  | cons a as ih => exact ⟨.cons trivial ih.1,.cons trivial ih.2⟩

private theorem first_space (bs : List (Fin 1)) :
    Within emptyWriter.machine blankRead 0 (unboundedStart emptyWriter.machine) bs := by
  cases bs with
  | nil => exact .nil (show (0:ℕ)<1 by decide)
  | cons a as => exact .cons (show (0:ℕ)<1 by decide) (terminal_space emptyWriter.machine as).1

private theorem second_space (bs : List (Fin 2)) :
    Within writeOne.machine blankRead 0 (unboundedStart writeOne.machine) bs := by
  cases bs with
  | nil => exact .nil (show (0:ℕ)<1 by decide)
  | cons a as =>
    refine .cons ?_ ?_
    · exact (show (0:ℕ)<1 by decide)
    · by_cases ha : a=0
      · simpa [writeOne,unboundedStep,unboundedStart,ha] using (terminal_space writeOne.machine as).2
      · simpa [writeOne,unboundedStep,unboundedStart,ha] using (terminal_space writeOne.machine as).1

/-- The original input and the entire virtual input are both empty,
but the real composed binary machine can choose the nondefault
downstream route, whose accepting transition writes one bit. -/
example : SuccessfulOutput (closedComposition emptyWriter writeOne 0 0 0 0) blankRead [true] := by
  have hEmpty : listInput []=blankRead := by funext i; exact i.elim0
  have h := composed_binary_contract emptyWriter writeOne 0 0 0 0 0 blankRead []
    (by simpa only [Nat.zero_mul,Nat.zero_add] using first_space)
    (by simpa only [hEmpty,Nat.zero_mul,Nat.zero_add] using second_space) ⟨[0],rfl,rfl⟩
  exact h.2.2 [true] ⟨[1],rfl,rfl⟩

#check @composed_binary_contract
