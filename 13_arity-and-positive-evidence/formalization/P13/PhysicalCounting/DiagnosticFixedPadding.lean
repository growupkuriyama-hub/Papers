import P13.PhysicalCounting.DiagnosticMarkerSweep

/-! Fixed padding calls used by the width initializer. Each call is
a real bounded execution and stops on its first designated exit.
Padding preserves every numeric column, including the length register. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def paddingControls (C : ℕ) : ℕ→ℕ
  | 0 => 1
  | k+1 => (C+2)+paddingControls C k

def paddingProgram (C : ℕ) : (k : ℕ)→Source (paddingControls C k) 1
  | 0 => ⟨(0 : Fin 1),fun p _ b _ => .next p b .stay .stay⟩
  | k+1 => link (appendRowProgram C) (paddingProgram C k) appendRowExit
      (fun _ => (paddingProgram C k).initial)

def paddingExit (C : ℕ) : (k : ℕ)→Fin (paddingControls C k)→Bool
  | 0 => fun _ => true
  | k+1 => secondExit (paddingExit C k)

def bankAt {q n : ℕ} (p : Fin q) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config q n := some (some (p,i,b,t))

theorem fixed_pad_at_right {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b k : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hl : t b=marker) (data : Rows t (b+1) ws)
    (hr : t (b+1+C*ws.length)=marker) :
    let v := ws++List.replicate k (fun _ => false)
    let top := b+1+C*v.length
    let start := bankAt (paddingProgram C k).initial i (b+1+C*ws.length) t
    ∃ (p : Fin (paddingControls C k)) (u : ℕ→Symbol) (as : List (Fin 1)),
      as.length=k*(C+2) ∧
      FirstExit (paddingProgram C k) x (paddingExit C k) start as (bankAt p i top u) ∧
      BoundedTrace (paddingProgram C k) x top start as ∧
      Rows u (b+1) v ∧ u b=marker ∧ u top=marker ∧
      ∀ j,value (column j v)=value (column j ws) := by
  induction k generalizing t ws with
  | zero =>
    simp only [List.replicate_zero,List.append_nil,Nat.zero_mul]
    exact ⟨paddingProgram C 0 |>.initial,t,[],by simp,.done rfl,.nil le_rfl,data,hl,hr,fun _ => trivial⟩
  | succ k ih =>
    let v := ws++[fun (_ : Fin C) => false]
    let q := b+1+C*ws.length
    obtain ⟨u,hE,hB,hRows,hL,hR,hVal⟩ := append_zero_counter_row x i b t ws hl data
    obtain ⟨p,t',as,hT,hE',hB',hRows',hL',hR',hVal'⟩ := ih u v hL hRows hR
    have he : q+C=b+1+C*v.length := by
      simp [q,v,List.length_append,Nat.mul_add,Nat.add_assoc]
    have hV : v++List.replicate k (fun _ => false)=
        ws++List.replicate (k+1) (fun _ => false) := by
      simp [v,List.replicate_succ,List.append_assoc]
    let tail := paddingProgram C k
    let f := fun (_ : Fin (C+2)) => tail.initial
    have hResume : resumeConfig f (appendRowAt (Fin.last (C+1)) i (q+C) u)=
        bankAt tail.initial i (b+1+C*v.length) u := by
      rw [←he]
      rfl
    have hExit := linked_first_exit (appendRowProgram C) tail appendRowExit (paddingExit C k) f x
      (0 : Fin 1) hE (hResume.symm ▸ hE')
    have cap : q+C≤b+1+C*(v++List.replicate k (fun _ => false)).length := by
      rw [he]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      simp only [List.length_append]
      omega
    obtain ⟨hSpace,_⟩ := hE.chain_bounded (appendRowProgram C) tail appendRowExit f x
      (0 : Fin 1) (hB.mono cap) (hResume.symm ▸ hB')
    rw [hV] at hExit hSpace hRows' hR' hVal'
    refine ⟨rightPC p,t',List.replicate (C+1) 0++0::as,?_,hExit,hSpace,hRows',hL',hR',?_⟩
    · rw [List.length_append,List.length_cons,List.length_replicate,hT,Nat.succ_mul]
      omega
    · intro j
      exact (hVal' j).trans (hVal j)

def rightPadding (C k : ℕ) := link (markerSweep true) (paddingProgram C k)
  sweepExit (fun _ => (paddingProgram C k).initial)

def alignedPadding (C k : ℕ) := link (rightPadding C k) (markerSweep false)
  (secondExit (paddingExit C k)) (fun _ => 0)

theorem fixed_pad_aligned {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b k : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hl : t b=marker) (data : Rows t (b+1) ws)
    (hr : t (b+1+C*ws.length)=marker) :
    let v := ws++List.replicate k (fun _ => false)
    let top := b+1+C*v.length
    ∃ (u : ℕ→Symbol) (as : List (Fin 1)),
      as.length=C*ws.length+C*v.length+k*(C+2)+6 ∧
      FirstExit (alignedPadding C k) x (secondExit sweepExit)
        (bankAt (alignedPadding C k).initial i b t) as (mapConfig rightPC (sweepAt 2 i b u)) ∧
      BoundedTrace (alignedPadding C k) x top (bankAt (alignedPadding C k).initial i b t) as ∧
      Rows u (b+1) v ∧ u b=marker ∧ u top=marker ∧
      ∀ j,value (column j v)=value (column j ws) := by
  let v := ws++List.replicate k (fun (_ : Fin C) => false)
  let top := b+1+C*v.length
  let target := paddingProgram C k
  let fp := fun (_ : Fin 3) => target.initial
  let S := rightPadding C k
  let es := secondExit (q:=3) (paddingExit C k)
  let fs := fun (_ : Fin (3+paddingControls C k)) => (0 : Fin 3)
  let as := List.replicate (C*ws.length+2) (0 : Fin 1)
  let cs := List.replicate (C*v.length+2) (0 : Fin 1)
  obtain ⟨hE,hB⟩ := sweep_bank_right x i b (C*ws.length) t hr (rows_no_marker data)
  obtain ⟨p,u,bs,hT,hPE,hPB,hRows,hL,hR,hVal⟩ := fixed_pad_at_right x i b k t ws hl data hr
  obtain ⟨hLE,hLB⟩ := sweep_bank_left x i b (C*v.length) u hL (rows_no_marker hRows)
  have hTop : b+1+C*ws.length≤top := by
    change _≤b+1+C*v.length
    simp only [v,List.length_append]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.le_add_right ..)) _
  have h1 : resumeConfig fp (sweepAt 2 i (b+1+C*ws.length) t)=
      bankAt target.initial i (b+1+C*ws.length) t := rfl
  have h2 : resumeConfig fs (mapConfig rightPC (bankAt p i top u))=sweepAt 0 i top u := rfl
  have hRight := linked_first_exit (markerSweep true) target sweepExit (paddingExit C k) fp x
    (0 : Fin 1) hE (h1.symm ▸ hPE)
  obtain ⟨hRightB,_⟩ := hE.chain_bounded (markerSweep true) target sweepExit fp x
    (0 : Fin 1) (hB.mono hTop) (h1.symm ▸ hPB)
  have hAll := linked_first_exit S (markerSweep false) es sweepExit fs x
    (0 : Fin 1) hRight (h2.symm ▸ hLE)
  obtain ⟨hAllB,_⟩ := hRight.chain_bounded S (markerSweep false) es fs x
    (0 : Fin 1) hRightB (h2.symm ▸ hLB)
  refine ⟨u,(as++0::bs)++0::cs,?_,hAll,hAllB,hRows,hL,hR,hVal⟩
  simp only [as,cs,List.length_append,List.length_cons,List.length_replicate,hT,v]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
