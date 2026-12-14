import P13.DiagnosticSupport.TransitionAdjacencyTable
import P13.DiagnosticSupport.DFSComponentStore
import P13.DiagnosticSupport.WordWork
import Mathlib.Tactic.Ring

/-! End-to-end transition decision in an indexed adjacency/mark RAM model.
The Lean functions used for indexed stores specify their extensional
values. No wall-clock bound on evaluation of function updates is claimed. -/
namespace P11.FixedTyping.LabelledGraph

open GraphDFS Relation WordWork
variable {Q A : Type*} [DecidableEq Q]

def internalLabels (d : Q → A → Q) (c : Q × Q → Q × Q) (p : Q × Q) (L : List A) :
    Work (List A) :=
  WordWork.filter (fun a => ⟨decide (c (pairStep d p a) = c p),4⟩) L

def branchAt (d : Q → A → Q) (c : Q × Q → Q × Q) (marked : Finset (Q × Q))
    (L : List A) (p : Q × Q) : Work Bool :=
  if p.1 ≠ p.2 ∧ p ∈ marked then
    (internalLabels d c p L).thenDo (fun hit => ⟨decide (2 ≤ hit.length),hit.length+4⟩)
  else ⟨false,3⟩

def scanLabels (d : Q → A → Q) (c : Q × Q → Q × Q) (marked : Finset (Q × Q))
    (roots : List (Q × Q)) (L : List A) : Work Bool :=
  WordWork.any (branchAt d c marked L) roots

theorem branchAt_steps (d : Q → A → Q) (c : Q × Q → Q × Q) (marked : Finset (Q × Q))
    (L : List A) (p : Q × Q) : (branchAt d c marked L p).steps ≤ 6*L.length+6 := by
  have hs := filter_steps (fun a => (⟨decide (c (pairStep d p a) = c p),4⟩ : Work Bool))
    L 4 (fun _ _ => le_rfl)
  change (internalLabels d c p L).steps ≤ _ at hs
  have hv : (internalLabels d c p L).value.length ≤ L.length := by
    rw [internalLabels,filter_value]
    exact List.length_filter_le _ _
  by_cases hp : p.1 ≠ p.2 ∧ p ∈ marked
  · simp only [branchAt,if_pos hp,Work.thenDo]
    omega
  · simp only [branchAt,if_neg hp]
    omega

theorem scanLabels_steps (d : Q → A → Q) (c : Q × Q → Q × Q) (marked : Finset (Q × Q))
    (roots : List (Q × Q)) (L : List A) :
    (scanLabels d c marked roots L).steps ≤ 1+roots.length*(6*L.length+7) :=
  any_steps _ _ _ (fun p _ => branchAt_steps d c marked L p)

omit [DecidableEq Q] in
private theorem two_iff_distinct {L : List A} (hn : L.Nodup) :
    2 ≤ L.length ↔ ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
  cases L with
  | nil => simp
  | cons a L =>
    cases L with
    | nil => simp
    | cons b L =>
      refine ⟨fun _ => ⟨a,by simp,b,by simp,?_⟩,fun _ => by simp⟩
      intro he
      exact (List.nodup_cons.mp hn).1 (he.symm ▸ List.mem_cons_self ..)

private theorem branchAt_correct
    (d : Q → A → Q) (c : Q × Q → Q × Q) (T : Finset (Q × Q))
    (L : List A) (hN : L.Nodup) (hL : ∀ a, a ∈ L)
    (p : Q × Q) (mark : Mergeable d p ↔ p.1 ≠ p.2 ∧ p ∈ T)
    (label : ∀ a, c (pairStep d p a) = c p ↔ Reach (pairStep d) (pairStep d p a) p) :
    (branchAt d c T L p).value = true ↔ Mergeable d p ∧ InternalBranch (pairStep d) p := by
  by_cases hp : p.1 ≠ p.2 ∧ p ∈ T
  · rw [branchAt,if_pos hp]
    change decide (2 ≤ (internalLabels d c p L).value.length) = true ↔ _
    rw [decide_eq_true_eq,internalLabels,filter_value,two_iff_distinct (hN.filter _)]
    simp only [List.mem_filter,decide_eq_true_eq,mark.mpr hp,true_and,label]
    constructor
    · rintro ⟨a,⟨_,ha⟩,b,⟨_,hb⟩,hne⟩
      exact ⟨a,b,hne,ha,hb⟩
    · rintro ⟨a,b,hne,ha,hb⟩
      exact ⟨a,⟨hL a,ha⟩,b,⟨hL b,hb⟩,hne⟩
  · simp [branchAt,hp,show ¬ Mergeable d p from fun h => hp (mark.mp h)]

theorem scanLabels_correct
    (d : Q → A → Q) (c : Q × Q → Q × Q) (T : Finset (Q × Q))
    (roots : List (Q × Q)) (hroots : ∀ p, p ∈ roots)
    (L : List A) (hN : L.Nodup) (hL : ∀ a, a ∈ L)
    (mark : ∀ p, Mergeable d p ↔ p.1 ≠ p.2 ∧ p ∈ T)
    (label : ∀ p a, c (pairStep d p a) = c p ↔ Reach (pairStep d) (pairStep d p a) p) :
    (scanLabels d c T roots L).value = true ↔
      ∃ p, Mergeable d p ∧ InternalBranch (pairStep d) p := by
  simp only [scanLabels,any_spec,branchAt_correct d c T L hN hL _ (mark _) (label _)]
  exact ⟨fun ⟨p,_,hp⟩ => ⟨p,hp⟩,fun ⟨p,hp⟩ => ⟨p,hroots p,hp⟩⟩

/-- The costs of consecutive stages. Preparation charges enumerating
pairs, building both rows per letter, the seed list, and initializing
indexed stores. Finishing order is reversed by a single scan. Root ID
writes and final labelled comparisons are charged only once. -/
def linearCharge (n a k₁ k₂ k₃ order labels scan : ℕ) : ℕ :=
  8+8*n+12*n^2+12*(n^2*a)+k₁+k₂+k₃+2*order+2*labels+scan

/-- A run of the entire reference pipeline, including pair adjacency
materialization, SCCs, reverse marks, and the literal label scan. -/
def LinearRun (d : Q → A → Q) (S : List Q) (L : List A) (out : Bool) (k : ℕ) : Prop :=
  let roots := pairRoots S
  let fwd := rows (pairStep d) L
  let rev := reverseRows (directedEntries (pairStep d) roots L)
  ∃ t u T first second trace k₁ k₂ k₃ C,
    Run fwd ∅ roots t first k₁ ∧ Run rev ∅ first.reverse u second k₂ ∧
    Run rev ∅ (diagonalRoots S) T trace k₃ ∧ Blocks fwd second C ∧
    let scan := scanLabels d (assign C) T roots L
    out = scan.value ∧ k = linearCharge S.length L.length k₁ k₂ k₃ first.length (writes C) scan.steps

theorem LinearRun.correct [Fintype Q] (d : Q → A → Q) (S : List Q) (L : List A)
    (hS : ∀ q, q ∈ S) (hN : L.Nodup) (hL : ∀ a, a ∈ L)
    (K : MinimalIdeal (Generated d)) {out : Bool} {k : ℕ} (h : LinearRun d S L out k) :
    out = true ↔ ¬ FibreCondition K (Generated.typing d) := by
  let roots := pairRoots S
  let fwd := rows (pairStep d) L
  let rev := reverseRows (directedEntries (pairStep d) roots L)
  have ar (x y : Q × Q) : Arc rev x y ↔ HasArc (pairStep d) y x :=
    (reverseRows_arc _ _ _).trans (directedEntries_mem _ _ _ (pairRoots_complete S hS) hL _ _)
  have fr (x y : Q × Q) : Arc fwd x y ↔ HasArc (pairStep d) x y := rows_arc _ _ hL _ _
  obtain ⟨t,u,T,first,second,trace,k₁,k₂,k₃,C,h₁,h₂,h₃,B,he,_⟩ := h
  have all (p : Q × Q) : p ∈ second :=
    (h₂.mem_out p).mpr ⟨h₂.seeds p (List.mem_reverse.mpr ((h₁.mem_out p).mpr
      ⟨h₁.seeds p (pairRoots_complete S hS p),Finset.not_mem_empty _⟩)),Finset.not_mem_empty _⟩
  have paths (x y : Q × Q) : Path fwd x y ↔ Reach (pairStep d) x y := by
    rw [reach_iff_arcPath]
    exact ⟨fun h => h.mono (fun x y he => (fr x y).mp he),
      fun h => h.mono (fun x y he => (fr x y).mpr he)⟩
  have label (p : Q × Q) (a : A) :
      assign C (pairStep d p a) = assign C p ↔ Reach (pairStep d) (pairStep d p a) p := by
    rw [B.assign_iff all h₂.nodup]
    refine ⟨fun ha => (paths _ _).mp ha.1,fun ha => ⟨(paths _ _).mpr ha,?_⟩⟩
    exact ReflTransGen.single ((fr _ _).mpr ⟨a,rfl⟩)
  have mark (p : Q × Q) : Mergeable d p ↔ p.1 ≠ p.2 ∧ p ∈ T :=
    reverseMark_spec d rev ar (diagonalRoots S) (diagonalRoots_mem S hS) h₃ p
  have hscan := scanLabels_correct d (assign C) T roots (pairRoots_complete S hS) L hN hL mark label
  rw [he]
  exact hscan.trans (Generated.failure_iff_branch d K).symm

theorem LinearRun.work_bound [Fintype Q] (d : Q → A → Q) (S : List Q) (L : List A)
    (hSN : S.Nodup) (hS : ∀ q, q ∈ S) {out : Bool} {k : ℕ}
    (h : LinearRun d S L out k) :
    k ≤ 100*(Fintype.card Q^2+1)*(L.length+1) := by
  let n := Fintype.card Q
  let a := L.length
  let roots := pairRoots S
  let fwd := rows (pairStep d) L
  let rev := reverseRows (directedEntries (pairStep d) roots L)
  let D := diagonalRoots S
  have hel : S.length = n := by
    rw [← List.toFinset_card_of_nodup hSN, show S.toFinset = Finset.univ by ext q; simp [hS q]]
    exact Finset.card_univ
  have hrl : roots.length = n^2 := (pairRoots_length S).trans (congrArg (·^2) hel)
  have hd : D.length = n := (List.length_map _).trans hel
  have hRevLen : (∑ x : Q × Q, (rev x).length) = n^2*a := by
    rw [reverseRows_lengths, directedEntries_length,hrl]
  have hFwdLen : (∑ x : Q × Q, (fwd x).length) = n^2*a := by
    simp only [fwd,rows,List.length_map,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,n,a,pow_two,nsmul_eq_mul,Nat.cast_id]
  obtain ⟨t,u,T,first,second,trace,k₁,k₂,k₃,C,h₁,h₂,h₃,hC,_,hcost⟩ := h
  have h₃k := reverseMark_cost h₃ a (hd.le) (hRevLen.le)
  let scan := scanLabels d (assign C) T roots L
  have hs := scanLabels_steps d (assign C) T roots L
  rw [hrl] at hs
  have hFl : first.length ≤ n^2 := by
    rw [← List.toFinset_card_of_nodup h₁.nodup,pow_two,← Fintype.card_prod Q Q]
    exact Finset.card_le_univ _
  have hSl : writes C ≤ n^2 := by
    rw [writes_eq,hC.grouping,← List.toFinset_card_of_nodup h₂.nodup,
      pow_two,← Fintype.card_prod Q Q]
    exact Finset.card_le_univ _
  change (scan.steps ≤ 1+n^2*(6*a+7)) at hs
  have hk₁ := h₁.cost_bound
  have hk₂ := h₂.cost_bound
  rw [hrl,hFwdLen,Fintype.card_prod,← pow_two] at hk₁
  rw [List.length_reverse,hRevLen,Fintype.card_prod,← pow_two] at hk₂
  rw [hcost,hel]
  have hn : n ≤ n^2 := by
    cases n with
    | zero => decide
    | succ b =>
      rw [pow_two]
      exact by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (b+1) (Nat.succ_pos b)
  change linearCharge n a k₁ k₂ k₃ first.length (writes C) scan.steps ≤
    100*(n^2+1)*(a+1)
  unfold linearCharge
  have hk' : k₁+k₂ ≤ 2+12*n^2+4*(n^2*a) := by
    change k₁ ≤ 1+2*n^2+2*(n^2*a)+4*n^2 at hk₁
    change k₂ ≤ 1+2*first.length+2*(n^2*a)+4*n^2 at hk₂
    omega
  change k₃ ≤ 1+2*n+(2*a+4)*n^2 at h₃k
  have h₃k' : k₃ ≤ 1+2*n+2*(n^2*a)+4*n^2 := by
    convert h₃k using 1; ring
  have hs' : scan.steps ≤ 1+6*(n^2*a)+7*n^2 := by
    convert hs using 1; ring
  have rhs : 100*(n^2+1)*(a+1) = 100*(n^2*a)+100*n^2+100*a+100 := by ring
  rw [rhs]
  omega

theorem exists_linearRun [Fintype Q] (d : Q → A → Q) (S : List Q) (L : List A)
    (hSN : S.Nodup) (hS : ∀ q, q ∈ S) (hL : ∀ a, a ∈ L) :
    ∃ (out : Bool) (k : ℕ), LinearRun d S L out k ∧
      k ≤ 100*(Fintype.card Q^2+1)*(L.length+1) := by
  let roots := pairRoots S
  let fwd := rows (pairStep d) L
  let rev := reverseRows (directedEntries (pairStep d) roots L)
  let D := diagonalRoots S
  have hRoot := pairRoots_complete S hS
  have ff : ∀ x y, Arc rev x y ↔ Arc fwd y x := fun x y =>
    (reverseRows_arc _ _ _).trans
      ((directedEntries_mem _ _ _ hRoot hL _ _).trans (rows_arc _ _ hL _ _).symm)
  obtain ⟨t,u,first,second,k₁,k₂,C,h₁,h₂,hC,_,_⟩ := two_pass_components ff roots hRoot
  obtain ⟨T,trace,k₃,h₃⟩ := Run.exists_on rev ∅ D
  let scan := scanLabels d (assign C) T roots L
  let k := linearCharge S.length L.length k₁ k₂ k₃ first.length (writes C) scan.steps
  have hr : LinearRun d S L scan.value k :=
    ⟨t,u,T,first,second,trace,k₁,k₂,k₃,C,h₁,h₂,h₃,hC,rfl,rfl⟩
  exact ⟨scan.value,k,hr,LinearRun.work_bound d S L hSN hS hr⟩

/-- The stated bound on nonempty state and alphabet lists, in the
indexed-storage operation model. The preceding theorem also covers
empty inputs with a constant term in the bound. -/
theorem linear_transition_test [Fintype Q] (d : Q → A → Q)
    (S : List Q) (L : List A) (hSN : S.Nodup) (hLN : L.Nodup)
    (hS : ∀ q, q ∈ S) (hL : ∀ a, a ∈ L) (hn : 0 < Fintype.card Q)
    (ha : 0 < L.length) (K : MinimalIdeal (Generated d)) :
    ∃ b k, LinearRun d S L b k ∧ (b = true ↔ ¬ FibreCondition K (Generated.typing d)) ∧
      k ≤ 400*Fintype.card Q^2*L.length := by
  obtain ⟨b,k,h,hk⟩ := exists_linearRun d S L hSN hS hL
  have hpos : 0 < Fintype.card Q^2 := Nat.pow_pos hn
  have hb : Fintype.card Q^2+1 ≤ 2*Fintype.card Q^2 := by omega
  have hA : L.length+1 ≤ 2*L.length := by omega
  refine ⟨b,k,h,LinearRun.correct d S L hS hLN hL K h,hk.trans ?_⟩
  calc
    _ = 100*((Fintype.card Q^2+1)*(L.length+1)) := by ring
    _ ≤ 100*((2*Fintype.card Q^2)*(2*L.length)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hA)
    _ = _ := by ring

end P11.FixedTyping.LabelledGraph
