import P13.PhysicalCounting.DiagnosticBankPlan

/-! Exact numeric initialization of the diagnostic layout. The
eight powers and products used here are transient; the returned
bank contains exactly the fixed verifier's declared values. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

theorem diagnostic_start_ordinal (n m b : ℕ) : (firstIndex n m b).val=1 := rfl
theorem diagnostic_sink_ordinal (n m b : ℕ) : (lastIndex n m b).val=0 := rfl

def prepareBankPlan : List BankInstruction :=
  [.inc 45, .copy 45 46, .inc 46, .copy 46 80, .inc 80,
    .mulAdd 53 53 54, .copy 54 47, .dec 47,
    .mulAdd 54 54 75, .mulAdd 54 75 76, .mulAdd 53 76 77,
    .mulAdd 50 77 78, .mulAdd 50 78 79,
    .copy 46 60, .mulAdd 80 79 60, .copy 60 67, .copy 60 70, .dec 70,
    .copy 45 62, .copy 45 66,
    .copy 44 0, .copy 44 72, .copy 44 73, .copy 44 74, .copy 44 75, .copy 44 76,
    .copy 44 77, .copy 44 78, .copy 44 79, .copy 44 80]

set_option maxHeartbeats 2500000 in
theorem prepare_bank_safe (n m w input scratch W : ℕ) (hn : 0<n) (hm : 0<m)
    (hFit : vertexWidth n m (n^2-1)<2^W) :
    bankPlanSafe W prepareBankPlan (shapeNumbers n m w input scratch) := by
  have vfit : 2+3*(n*n*(n*n*(n*n))*n*m*m)<2^W := by
    rw [diagnostic_vertex_number n m hn,show 3*n^7*m^2=3*(n^7*m^2) by ring] at hFit
    convert hFit using 1; ring
  have hMono (p q : ℕ) (hp : p≤7) (hq : q≤2) : n^p*m^q≤n^7*m^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hn hp) (Nat.pow_le_pow_right hm hq)
  have hv : n^7*m^2<2^W := by
    rw [diagnostic_vertex_number n m hn,show 3*n^7*m^2=3*(n^7*m^2) by ring] at hFit
    omega
  have h3 : 3<2^W := by
    have := Nat.mul_pos (Nat.pow_pos (n:=7) hn) (Nat.pow_pos (n:=2) hm)
    rw [diagnostic_vertex_number n m hn,show 3*n^7*m^2=3*(n^7*m^2) by ring] at hFit
    omega
  have h22 : n*n<2^W := by
    simpa only [pow_two,pow_zero,Nat.mul_one] using (hMono 2 0 (by decide) (by decide)).trans_lt hv
  have h44 : n*n*(n*n)<2^W := by
    convert (hMono 4 0 (by decide) (by decide)).trans_lt hv using 1; ring
  have h66 : n*n*(n*n*(n*n))<2^W := by
    convert (hMono 6 0 (by decide) (by decide)).trans_lt hv using 1; ring
  have h77 : n*(n*n*(n*n*(n*n)))<2^W := by
    convert (hMono 7 0 (by decide) (by decide)).trans_lt hv using 1; ring
  have h78 : m*(n*(n*n*(n*n*(n*n))))<2^W := by
    convert (hMono 7 1 (by decide) (by decide)).trans_lt hv using 1; ring
  have h79 : m*(m*(n*(n*n*(n*n*(n*n)))))<2^W := by
    convert hv using 1; ring
  have h60 : 2+3*(m*(m*(n*(n*n*(n*n*(n*n))))))<2^W := by
    convert vfit using 1; ring
  have hnn := Nat.mul_pos hn hn
  simp (disch := decide) only [prepareBankPlan,bankPlanSafe,BankInstruction.safe,
    BankInstruction.effect,copyNumbers,productNumbers,Function.update_self,Function.update_of_ne,
    shapeNumbers,initZero,productScratch,show (128:ℕ)≠0 by decide,Nat.reduceMod,
    Nat.zero_add,Nat.reduceAdd,zero_lt_one, true_and,and_true]
  exact ⟨by omega,by omega,by omega,⟨by decide,h22⟩,hnn,⟨by decide,h44⟩,⟨by decide,h66⟩,
    ⟨by decide,h77⟩,⟨by decide,h78⟩,⟨by decide,h79⟩,⟨by decide,h60⟩,by omega⟩

private def touchedColumns : BankInstruction → List (Fin 128)
  | .copy _ dst | .inc dst | .dec dst => [dst]
  | .mulAdd _ _ dst => [dst,productScratch]

private theorem untouched_plan (p : List BankInstruction) (v : BankNumbers) (k : Fin 128)
    (hk : k∉p.flatMap touchedColumns) : bankPlanEffect p v k=v k := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    simp only [List.flatMap_cons,List.mem_append,not_or] at hk
    rw [bankPlanEffect,ih (a.effect v) hk.2]
    cases a <;> simp [touchedColumns] at hk <;>
      simp [BankInstruction.effect,copyNumbers,productNumbers,hk]

private def relevant : List (Fin 128) := [0,45,46,47,49,50,51,53,54,60,62,66,67,70,71,72,73,74,75,76,77,78,79,80]

private theorem relevant_writes (k : Fin 128) (hk : k∉relevant) :
    k∉prepareBankPlan.flatMap touchedColumns :=
  (show ∀ k : Fin 128, k∉relevant → k∉prepareBankPlan.flatMap touchedColumns by decide) k hk

set_option maxHeartbeats 2400000 in
theorem prepare_bank_values (n m w input scratch : ℕ) (hn : 0<n) :
    bankPlanEffect prepareBankPlan (shapeNumbers n m w input scratch)=
      DiagnosticColumns.initialColumn n m w := by
  have h54 : n*n=n^2-1+1 := by
    rw [pow_two]
    exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hn hn))).symm
  have h60 : 2+3*(m*(m*(n*(n*n*(n*n*(n*n))))))=vertexWidth n m (n^2-1) := by
    rw [diagnostic_vertex_number n m hn]
    ring
  let v := bankPlanEffect prepareBankPlan (shapeNumbers n m w input scratch)
  let g := DiagnosticColumns.initialColumn n m w
  have hCols : ∀ k∈relevant, v k=g k := by
    simp only [relevant,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    dsimp only [v,g]
    simp (disch := decide) only [prepareBankPlan,bankPlanEffect,BankInstruction.effect,
      copyNumbers,productNumbers,Function.update_self,Function.update_of_ne,shapeNumbers,
      DiagnosticColumns.initialColumn,DiagnosticColumns.size,Nat.reduceMod,Nat.reduceAdd,initZero,
      productScratch,Nat.zero_add,diagnostic_start_ordinal,diagnostic_sink_ordinal,
      true_and,and_true,h60]
    apply And.intro
    · rw [pow_two]
    · exact h54
  change v=g
  funext k
  by_cases hk : k∈relevant
  · exact hCols k hk
  · have notRelevant (j : Fin 128) (hj : j∈relevant) : k.val≠j.val :=
      fun h => hk ((Fin.ext h : k=j).symm ▸ hj)
    have hS : shapeNumbers n m w input scratch k=0 := by
      unfold shapeNumbers
      split <;> first
      | rfl
      | exact (notRelevant 0 (by decide) (by assumption)).elim
      | exact (notRelevant 49 (by decide) (by assumption)).elim
      | exact (notRelevant 50 (by decide) (by assumption)).elim
      | exact (notRelevant 51 (by decide) (by assumption)).elim
      | exact (notRelevant 53 (by decide) (by assumption)).elim
      | exact (notRelevant 72 (by decide) (by assumption)).elim
      | exact (notRelevant 73 (by decide) (by assumption)).elim
      | exact (notRelevant 74 (by decide) (by assumption)).elim
    have hG : g k=0 := by
      unfold g DiagnosticColumns.initialColumn
      split <;> first
      | rfl
      | exact (notRelevant 45 (by decide) (by assumption)).elim
      | exact (notRelevant 66 (by decide) (by assumption)).elim
      | exact (notRelevant 46 (by decide) (by assumption)).elim
      | exact (notRelevant 47 (by decide) (by assumption)).elim
      | exact (notRelevant 49 (by decide) (by assumption)).elim
      | exact (notRelevant 50 (by decide) (by assumption)).elim
      | exact (notRelevant 51 (by decide) (by assumption)).elim
      | exact (notRelevant 53 (by decide) (by assumption)).elim
      | exact (notRelevant 54 (by decide) (by assumption)).elim
      | exact (notRelevant 60 (by decide) (by assumption)).elim
      | exact (notRelevant 67 (by decide) (by assumption)).elim
      | exact (notRelevant 62 (by decide) (by assumption)).elim
      | exact (notRelevant 70 (by decide) (by assumption)).elim
    exact (untouched_plan prepareBankPlan _ k (relevant_writes k hk)).trans (hS.trans hG.symm)

theorem prepared_bank_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (n m w input scratch : ℕ)
    (hn : 0<n) (hm : 0<m) (fit : vertexWidth n m (n^2-1)<2^ws.length)
    (hl : t b=marker) (hr : Rows t (b+1) ws) (ht : t (b+1+128*ws.length)=marker)
    (hv : bankNumbers ws=shapeNumbers n m w input scratch) :
    let P := bankPlan prepareBankPlan
    ∃ (u : ℕ→Symbol) (out : List (Row 128)) (as : List (Fin 1)) (p : Fin P.controls),
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      DiagnosticColumns.initialValues n m w out ∧
      FirstExit P.source x P.exit (bankAt P.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace P.source x (b+1+128*ws.length) (bankAt P.source.initial i b t) as := by
  obtain ⟨u,zs,as,p,hData,hLen,hL,hR,hVal,hE,hT⟩ :=
    bank_plan_first prepareBankPlan x i b t ws hl hr ht
      (by rw [hv]; exact prepare_bank_safe n m w input scratch ws.length hn hm fit)
  rw [hv,prepare_bank_values n m w input scratch hn] at hVal
  exact ⟨u,zs,as,p,hData,hLen,hL,hR,fun k => congrFun hVal k,hE,hT⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
