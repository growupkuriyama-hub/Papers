import P13.PhysicalCounting.FleischerJackJobFields
import P13.PhysicalSelectedGuards

/-! A finite equality-only guard tree chooses a real branch on the
aligned bank. The two reserved labels are inspected individually,
and the last layer is excluded before any advance calls. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open DiagnosticColumns

abbrev fjResetLabel0 : Fin 128 := 111
abbrev fjResetLabel1 : Fin 128 := 112
abbrev fjLastLayerCol : Fin 128 := 113

inductive FjJobRoute where
  | dead
  | reset
  | advance
  deriving DecidableEq

def fjJobGuards : GuardTree 128 FjJobRoute :=
  .node [(fjOutRowCol,initZero,true)] (.leaf .dead)
    (.node [(fjOutLabelCol,fjResetLabel0,true)] (.leaf .reset)
      (.node [(fjOutLabelCol,fjResetLabel1,true)] (.leaf .reset)
        (.node [(fjStateLayerCol,fjLabelLayerCol,true),(fjStateLayerCol,fjLastLayerCol,false)]
          (.leaf .advance) (.leaf .dead))))

def fjRouteJob (n p a : ℕ) : FjJobRoute→FleischerJack.NumericJob
  | .dead => .dead
  | .reset => .reset ((p-1)/n)
  | .advance => .advance ((p-1)/n) (a/n) (((p-1)%n)+1)

def FjJobGuardValues (ws : List (Row 128)) (n m p a : ℕ) : Prop :=
  bankNumbers ws initZero=0 ∧ bankNumbers ws fjOutRowCol=p ∧ bankNumbers ws fjOutLabelCol=a ∧
  bankNumbers ws fjResetLabel0=m*n ∧ bankNumbers ws fjResetLabel1=m*n+1 ∧
  bankNumbers ws fjStateLayerCol=(p-1)%n ∧ bankNumbers ws fjLabelLayerCol=a%n ∧
  bankNumbers ws fjLastLayerCol=n-1

theorem fj_job_route_exact (ws : List (Row 128)) (n m p a : ℕ)
    (hn : 0<n) (ha : a<m*n+2) (hRep : FjJobGuardValues ws n m p a) :
    fjRouteJob n p a (fjJobGuards.select ws)=FleischerJack.numericJob n m p a := by
  rcases hRep with ⟨hz,hp,hA,hR0,hR1,hK,hKA,hLast⟩
  have hk : (p-1)%n<n := Nat.mod_lt _ hn
  have hLast' : (p-1)%n≠n-1 ↔ (p-1)%n+1<n := by omega
  have hh : ∀ k, value (column k ws)=bankNumbers ws k := fun _ => rfl
  simp only [fjJobGuards,GuardTree.select,List.all_cons,List.all_nil,Bool.and_true,
    registerTest,hh,hz,hp,hA,hR0,hR1,hK,hKA,hLast,beq_true,beq_false]
  by_cases h0 : p=0
  · simp [h0,fjRouteJob,FleischerJack.numericJob]
  · simp only [h0,decide_false,Bool.false_eq_true,if_false,FleischerJack.numericJob]
    by_cases h0a : a=m*n
    · simp [h0a,fjRouteJob]
    · simp only [h0a,decide_false,Bool.false_eq_true,if_false]
      by_cases h1a : a=m*n+1
      · have hGe : m*n≤a := by omega
        simp [h1a,hGe,fjRouteJob]
      · have hlt : ¬m*n≤a := by omega
        by_cases he : (p-1)%n=a%n
        · by_cases hl : (p-1)%n+1<n
          · have hl' : a%n+1<n := by omega
            have hNe : a%n≠n-1 := by omega
            simp [h1a,hlt,he,hl',hNe,fjRouteJob]
          · have hEq : a%n=n-1 := by omega
            have hl' : ¬a%n+1<n := by omega
            simp [h1a,hlt,he,hl',hEq,show ¬n-1+1<n by omega,fjRouteJob]
        · simp [h1a,hlt,he,fjRouteJob]

theorem fj_job_route_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (n m p a : ℕ)
    (jobs : FjJobRoute→AlignedRoutine) (cost : FjJobRoute→ℕ)
    (post : FleischerJack.NumericJob→(ℕ→Symbol)→Prop)
    (hn : 0<n) (ha : a<m*n+2) (hRep : FjJobGuardValues ws n m p a)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hJob : ∀ u, u b=marker → Rows u (b+1) ws → u (b+1+128*ws.length)=marker →
      ∃ z, AlignedRun (jobs (fjJobGuards.select ws)) x i (b+1) (b+1+128*ws.length)
        (cost (fjJobGuards.select ws)) u z ∧ post (FleischerJack.numericJob n m p a) z) :
    ∃ z, AlignedRun (fjJobGuards.calls initZero jobs) x i (b+1) (b+1+128*ws.length)
      (fjJobGuards.debit ws cost) t z ∧ post (FleischerJack.numericJob n m p a) z := by
  have hExact := fj_job_route_exact ws n m p a hn ha hRep
  obtain ⟨z,hRun,hPost⟩ := fjJobGuards.correct_selected initZero jobs cost x i b t ws
    (fun r => post (fjRouteJob n p a r)) hL hRows hR (by simpa only [hExact] using hJob)
  exact ⟨z,hRun,by simpa only [hExact] using hPost⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
