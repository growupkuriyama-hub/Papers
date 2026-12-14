import P13.PhysicalCounting.DiagnosticBankPhases

/-! A static sequence of aligned register operations. Numerical side
conditions are checked on the straight-line specification, independently
of the finite-control implementation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

inductive BankInstruction where
  | copy (src dst : Fin 128)
  | inc (dst : Fin 128)
  | dec (dst : Fin 128)
  | mulAdd (a m dst : Fin 128)

def BankInstruction.phase : BankInstruction → BankPhase
  | .copy src dst => copyPhase src dst
  | .inc dst => offsetPhase .add dst
  | .dec dst => offsetPhase .subtract dst
  | .mulAdd a m dst => cleanProduct a m dst

def BankInstruction.effect : BankInstruction → BankNumbers → BankNumbers
  | .copy src dst => copyNumbers src dst
  | .inc dst => fun v => Function.update v dst (v dst+1)
  | .dec dst => fun v => Function.update v dst (v dst-1)
  | .mulAdd a m dst => productNumbers a m dst

def BankInstruction.safe : BankInstruction → ℕ → BankNumbers → Prop
  | .copy _ _ => fun _ _ => True
  | .inc dst => fun W v => v initZero=0 ∧ v dst+1<2^W
  | .dec dst => fun _ v => v initZero=0 ∧ 0<v dst
  | .mulAdd a m dst => fun W v => (initZero≠dst ∧ productScratch≠dst ∧ m≠productScratch ∧ m≠dst) ∧
    v initZero=0 ∧ v dst+v a*v m<2^W

theorem BankInstruction.run (cmd : BankInstruction) : cmd.phase.Realizes cmd.safe cmd.effect := by
  cases cmd with
  | copy src dst => exact copy_phase src dst
  | inc dst => exact increment_phase dst
  | dec dst => exact decrement_phase dst
  | mulAdd a m dst =>
    intro N x i b t ws hl hr ht h
    obtain ⟨⟨hzd,hsd,hms,hmd⟩,hp⟩ := h
    exact clean_product_phase a m dst hzd hsd hms hmd x i b t ws hl hr ht hp

def nullPhase : BankPhase := ⟨1,⟨0,fun p _ s _ => .next p s .stay .stay⟩,fun _ => true⟩

theorem null_phase : nullPhase.Realizes (fun _ _ => True) id := by
  intro N x i b t ws hl hr ht _
  exact ⟨t,ws,[],(0 : Fin 1),hr,rfl,hl,ht,rfl,.done rfl,.nil (by change b≤b+1+128*ws.length; omega)⟩

def bankPlan : List BankInstruction → BankPhase
  | [] => nullPhase
  | a::p => a.phase.thenDo (bankPlan p)

def bankPlanSafe (W : ℕ) : List BankInstruction → BankNumbers → Prop
  | [],_ => True
  | a::p,v => a.safe W v ∧ bankPlanSafe W p (a.effect v)

def bankPlanEffect : List BankInstruction → BankNumbers → BankNumbers
  | [],v => v
  | a::p,v => bankPlanEffect p (a.effect v)

theorem bank_plan_first (p : List BankInstruction) :
    (bankPlan p).Realizes (fun W v => bankPlanSafe W p v) (bankPlanEffect p) := by
  induction p with
  | nil => exact null_phase
  | cons a p ih =>
    change (a.phase.thenDo (bankPlan p)).Realizes (fun W v => a.safe W v ∧ bankPlanSafe W p (a.effect v))
      (bankPlanEffect p ∘ a.effect)
    exact fun {N} => @BankPhase.Realizes.thenDo a.phase (bankPlan p) a.safe (fun W v => bankPlanSafe W p v)
      a.effect (bankPlanEffect p) (BankInstruction.run a) ih N

end P13.Diagnostics.Indexed.PhysicalAdapter
