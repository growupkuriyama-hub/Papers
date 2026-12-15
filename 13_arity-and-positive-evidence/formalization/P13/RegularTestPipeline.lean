import P13.RegularTestMarks
import P13.ThreeBlockObservation
import P13.DiagnosticSupport.TransitionAdjacencyTable
import P13.DiagnosticSupport.DFSComponentStore

/-! Graph construction and decision correctness for Corollary 2.10.
Components are represented extensionally by their indexed root labels. -/
namespace P13.RegularTestGraph

open Relation P11.GraphDFS
open P11.FixedTyping.LabelledGraph
variable {Q A : Type} [DecidableEq Q] [Fintype Q]

noncomputable def componentID {V : Type} [Fintype V] [DecidableEq V]
    (C : List (V × List V)) (v : V) : Nat :=
  (Fintype.equivFin V (assign C v)).val

private theorem componentID_equiv {V : Type} [Fintype V] [DecidableEq V]
    (C : List (V × List V)) (p q : V) :
    componentID C p = componentID C q ↔ assign C p = assign C q := by
  unfold componentID
  exact ⟨fun h => (Fintype.equivFin V).injective (Fin.ext h),
    congrArg (fun v => (Fintype.equivFin V v).val)⟩

/-- Instantiate both DFS passes on explicit rows of a complete transition
table. The charge includes reversing the order and writing component IDs;
the caller charges materializing the rows themselves. -/
theorem labelled_components {V : Type} [Fintype V] [DecidableEq V]
    (d : V → A → V) (S : List V) (L : List A)
    (hS : ∀ s, s ∈ S) (hL : ∀ a, a ∈ L) :
    let fwd := rows d L
    let rev := reverseRows (directedEntries d S L)
    ∃ t u first out k m C,
      Run fwd ∅ S t first k ∧ Run rev ∅ first.reverse u out m ∧
      Blocks fwd out C ∧
      (∀ x y, componentID C x = componentID C y ↔ sameSCC d x y) ∧
      k+m+2*first.length+2*writes C ≤
        2+2*S.length+14*Fintype.card V+
          2*(Fintype.card V*L.length)+2*(S.length*L.length) := by
  dsimp only
  let fwd := rows d L
  let rev := reverseRows (directedEntries d S L)
  have hf x y : Arc fwd x y ↔ labelledArc d x y := rows_arc d L hL x y
  have hr x y : Arc rev x y ↔ Arc fwd y x :=
    (reverseRows_arc _ _ _).trans ((directedEntries_mem d S L hS hL y x).trans (hf y x).symm)
  have hp x y : Path fwd x y ↔ reaches d x y := by
    rw [← path_iff_reaches]
    exact ⟨fun h => h.mono (fun x y e => (hf x y).1 e),
      fun h => h.mono (fun x y e => (hf x y).2 e)⟩
  obtain ⟨t,u,first,out,k,m,C,h₁,h₂,hB,hAll,hCost⟩ := two_pass_components hr S hS
  have hFirst : first.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup h₁.nodup]
    exact Finset.card_le_univ _
  have hLast : writes C ≤ Fintype.card V := by
    rw [writes_eq,hB.grouping,← List.toFinset_card_of_nodup h₂.nodup]
    exact Finset.card_le_univ _
  have hRev : (∑ x : V, (rev x).length) = S.length*L.length := by
    rw [reverseRows_lengths,directedEntries_length]
  have hFwd : (∑ x : V, (fwd x).length) = Fintype.card V*L.length := by
    simp [fwd, rows]
  rw [hRev,hFwd] at hCost
  refine ⟨t,u,first,out,k,m,C,h₁,h₂,hB,?_,by omega⟩
  intro x y
  rw [componentID_equiv,hB.assign_iff hAll h₂.nodup]
  exact and_congr (hp _ _) (hp _ _)

def filteredEntries (step : Q → A → Q) (R : List (Q × Q)) (L : List A)
    (idQ : Q → Nat) : List ((Q × Q) × (Q × Q)) :=
  (directedEntries (pairStep step) R L).filter (fun e => decide (idQ e.1.2 = idQ e.2.2))

omit [Fintype Q] in
theorem filteredRows_arc (step : Q → A → Q) (R : List (Q × Q)) (L : List A)
    (hR : ∀ r, r ∈ R) (hL : ∀ a, a ∈ L) (idQ : Q → Nat)
    (hQ : ∀ p q, idQ p = idQ q ↔ sameSCC step p q) (x y : Q × Q) :
    Arc (reverseRows (filteredEntries step R L idQ)) y x ↔ restrictedArc step x y := by
  rw [reverseRows_arc]
  simp only [filteredEntries, List.mem_filter, decide_eq_true_eq,
    directedEntries_mem (pairStep step) R L hR hL, hQ, restrictedArc]
  rfl

theorem filteredRows_length (step : Q → A → Q) (R : List (Q × Q)) (L : List A)
    (idQ : Q → Nat) :
    (∑ x : Q × Q, (reverseRows (filteredEntries step R L idQ) x).length) ≤ R.length * L.length := by
  rw [reverseRows_lengths, ← directedEntries_length (pairStep step) R L]
  exact List.length_filter_le _ _

/-- Both SCC passes with their order reversal and indexed assignments. -/
def TableTrace {V : Type} [DecidableEq V] (d : V → A → V)
    (S : List V) (L : List A) (C : List (V × List V)) (k : Nat) : Prop :=
  let fwd := rows d L
  let rev := reverseRows (directedEntries d S L)
  ∃ t u first out k₁ k₂,
    Run fwd ∅ S t first k₁ ∧ Run rev ∅ first.reverse u out k₂ ∧
    Blocks fwd out C ∧ k = k₁+k₂+2*first.length+2*writes C

/-- The three mark traversals of the exact materialized adjacency tables. -/
def MarksTrace (d : Q → A → Q) (accept : Q → Bool) (i : Q)
    (S : List Q) (L : List A) (idQ : Q → Nat)
    (T : Finset Q) (M N : Finset (Q × Q)) (k : Nat) : Prop :=
  let R := pairRoots S
  let qf := rows d L
  let pr := reverseRows (directedEntries (pairStep d) R L)
  let pf := reverseRows (filteredEntries d R L idQ)
  let E := R.filter (fun p => accept p.1 && !accept p.2)
  let D := diagonalRoots S
  ∃ trace₁ trace₂ trace₃ k₁ k₂ k₃,
    Run qf ∅ [i] T trace₁ k₁ ∧ Run pr ∅ E M trace₂ k₂ ∧ Run pf ∅ D N trace₃ k₃ ∧
    k = k₁+k₂+k₃

/-- A complete reference run. Construction charges rows and their reverse
scatters once per edge, seed scans once per vertex, and indexed-table
initialization once per vertex. Traversal and scan charges are separate. -/
def constructionCharge (n a : Nat) : Nat :=
  16 + 20*n + 24*n^2 + 20*(n*a) + 24*(n^2*a)

theorem regular_test_pipeline (d : Q → A → Q) (accept : Q → Bool) (i : Q)
    (S : List Q) (L : List A) (hSN : S.Nodup) (hLN : L.Nodup)
    (hS : ∀ q, q ∈ S) (hL : ∀ a, a ∈ L) :
    ∃ out k, (out = true ↔ ∃ r, admissible d accept i r ∧ hasInternalBranch (pairStep d) r) ∧
      k ≤ 200*(Fintype.card Q^2+1)*(L.length+1) ∧
      ∃ (C₁ : List (Q × List Q)) (C₂ : List ((Q × Q) × List (Q × Q)))
        (T : Finset Q) (M N : Finset (Q × Q)) (kTables kMarks : Nat),
        let ret := scanWork d L (marks T M N) (componentID C₂) (pairRoots S)
        out = ret.1 ∧ k = constructionCharge S.length L.length + kTables + kMarks + ret.2 ∧
        (∀ x y, componentID C₁ x = componentID C₁ y ↔ sameSCC d x y) ∧
        (∀ r, marks T M N r = true ↔ admissible d accept i r) ∧
        ∃ kQ kR, TableTrace d S L C₁ kQ ∧ TableTrace (pairStep d) (pairRoots S) L C₂ kR ∧
          kTables = kQ+kR ∧ MarksTrace d accept i S L (componentID C₁) T M N kMarks := by
  let n := Fintype.card Q
  let a := L.length
  let R := pairRoots S
  let qf := rows d L
  let pr := reverseRows (directedEntries (pairStep d) R L)
  let E := R.filter (fun p => accept p.1 && !accept p.2)
  let D := diagonalRoots S
  have hR := pairRoots_complete S hS
  have hN : S.length = n := by
    rw [← List.toFinset_card_of_nodup hSN, show S.toFinset = Finset.univ by ext q; simp [hS q]]
    exact Finset.card_univ
  have hRl : R.length = n^2 := (pairRoots_length S).trans (congrArg (·^2) hN)
  have hEl : E.length ≤ n^2 := (List.length_filter_le _ _).trans hRl.le
  have hDl : D.length = n := (List.length_map _).trans hN
  have eSpec (r : Q × Q) : r ∈ E ↔ accept r.1 = true ∧ accept r.2 = false := by
    simp [E, show r ∈ R from hR r]
  have hF (x y : Q) : Arc qf x y ↔ labelledArc d x y := rows_arc d L hL x y
  have hRev (x y : Q × Q) : Arc pr y x ↔ labelledArc (pairStep d) x y :=
    (reverseRows_arc _ _ _).trans (directedEntries_mem _ _ _ hR hL x y)
  obtain ⟨q₁,q₂,f₁,g₁,s₁,s₂,C₁,hq₁,hq₂,hB₁,hC₁,hK₁⟩ := labelled_components d S L hS hL
  obtain ⟨r₁,r₂,f₂,g₂,s₃,s₄,C₂,hr₁,hr₂,hB₂,hC₂,hK₂⟩ :=
    labelled_components (pairStep d) R L hR hL
  let pf := reverseRows (filteredEntries d R L (componentID C₁))
  have hFiltered (x y : Q × Q) : Arc pf y x ↔ restrictedArc d x y :=
    filteredRows_arc d R L hR hL _ hC₁ x y
  obtain ⟨T,tr₁,k₁,h₁⟩ := Run.exists_on qf ∅ [i]
  obtain ⟨M,tr₂,k₂,h₂⟩ := Run.exists_on pr ∅ E
  obtain ⟨N,tr₃,k₃,h₃⟩ := Run.exists_on pf ∅ D
  have hm := marks_exact d accept i qf pr pf hF hRev hFiltered E D eSpec
    (diagonalRoots_mem S hS) h₁ h₂ h₃
  let ret := scanWork d L (marks T M N) (componentID C₂) R
  let kTables := s₁+s₂+2*f₁.length+2*writes C₁ + (s₃+s₄+2*f₂.length+2*writes C₂)
  let kMarks := k₁+k₂+k₃
  let k := constructionCharge S.length L.length+kTables+kMarks+ret.2
  have hTest : ret.1 = true ↔ ∃ r, admissible d accept i r ∧ hasInternalBranch (pairStep d) r := by
    change (scanWork _ _ _ _ _).1 = true ↔ _
    rw [scanWork_exact]
    exact scan_correct d accept i R L hR hL hLN _ _ hm hC₂
  refine ⟨ret.1,k,hTest,?_,C₁,C₂,T,M,N,kTables,kMarks,rfl,rfl,hC₁,hm,_,_,
    ⟨q₁,q₂,f₁,g₁,s₁,s₂,hq₁,hq₂,hB₁,rfl⟩,
    ⟨r₁,r₂,f₂,g₂,s₃,s₄,hr₁,hr₂,hB₂,rfl⟩,rfl,
    ⟨tr₁,tr₂,tr₃,k₁,k₂,k₃,h₁,h₂,h₃,rfl⟩⟩
  have hLen₁ : (∑ x : Q, (qf x).length) = n*a := by simp [qf, rows, n, a]
  have hLen₂ : (∑ x : Q × Q, (pr x).length) = n^2*a := by
    rw [reverseRows_lengths,directedEntries_length,hRl]
  have hLen₃ : (∑ x : Q × Q, (pf x).length) ≤ n^2*a := by
    rw [← hRl]
    exact filteredRows_length d R L _
  have hBound₁ := h₁.cost_bound
  have hBound₂ := h₂.cost_bound
  have hBound₃ := h₃.cost_bound
  rw [hLen₁] at hBound₁
  rw [hLen₂,Fintype.card_prod, ← pow_two] at hBound₂
  rw [Fintype.card_prod, ← pow_two] at hBound₃
  rw [hN] at hK₁
  rw [hRl,Fintype.card_prod, ← pow_two] at hK₂
  have hRet := scanWork_bound d L (marks T M N) (componentID C₂) R
  have hRet' : ret.2 ≤ 1 + 7*n^2 + 6*(n^2*a) := by
    rw [hRl] at hRet
    convert hRet using 1; ring
  have hn : n ≤ n^2 := by
    cases n with
    | zero => decide
    | succ b =>
      rw [pow_two]
      exact by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (b+1) (Nat.succ_pos b)
  have hna : n*a ≤ n^2*a := Nat.mul_le_mul_right _ hn
  change k ≤ 200*(n^2+1)*(a+1)
  have hrs : 200*(n^2+1)*(a+1) = 200*(n^2*a)+200*n^2+200*a+200 := by ring
  rw [hrs]
  change constructionCharge S.length a + kTables + kMarks + ret.2 ≤ _
  rw [hN]
  dsimp only [kTables, kMarks, constructionCharge]
  change k₁ ≤ 1+2*1+2*(n*a)+4*n at hBound₁
  change k₂ ≤ 1+2*E.length+2*(n^2*a)+4*n^2 at hBound₂
  change k₃ ≤ 1+2*D.length+2*(∑ x : Q × Q, (pf x).length)+4*n^2 at hBound₃
  rw [hDl] at hBound₃
  change _ ≤ 2+2*n+14*n+2*(n*a)+2*(n*a) at hK₁
  change _ ≤ 2+2*n^2+14*n^2+2*(n^2*a)+2*(n^2*a) at hK₂
  omega

/-- The explicit quadratic-state bound for nonempty alphabets. The
recognized predicate is exactly Theorem 2.9(c), including positive
return/reset words. -/
theorem regular_test_quadratic (d : Q → A → Q) (accept : Q → Bool) (i : Q)
    (S : List Q) (L : List A) (hSN : S.Nodup) (hLN : L.Nodup)
    (hS : ∀ q, q ∈ S) (hL : ∀ a, a ∈ L) (ha : 0 < L.length) :
    ∃ out k, k ≤ 800*Fintype.card Q^2*L.length ∧
      (out = true ↔ ∃ p q pre post u v z, run d i pre = p ∧
        accept (run d p post) = true ∧ accept (run d q post) = false ∧
        u ≠ [] ∧ u ≠ v ∧ u.length = v.length ∧
        run d p u = p ∧ run d q u = q ∧ run d p v = p ∧ run d q v = q ∧
        z ≠ [] ∧ run d p z = q ∧ run d q z = q) := by
  obtain ⟨out,k,hout,hk,_⟩ := regular_test_pipeline d accept i S L hSN hLN hS hL
  letI : Nonempty Q := ⟨i⟩
  have hn : 0 < Fintype.card Q := Fintype.card_pos
  have hnp : 0 < Fintype.card Q^2 := Nat.pow_pos hn
  have h₁ : Fintype.card Q^2+1 ≤ 2*Fintype.card Q^2 := by omega
  have h₂ : L.length+1 ≤ 2*L.length := by omega
  refine ⟨out,k,hk.trans ?_,hout.trans ?_⟩
  · calc
      _ = 200*((Fintype.card Q^2+1)*(L.length+1)) := by ring
      _ ≤ 200*((2*Fintype.card Q^2)*(2*L.length)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
      _ = _ := by ring
  · refine Iff.trans ?_ (graph_marks_iff_dfa_witness d accept i)
    constructor
    · rintro ⟨⟨p,q⟩,⟨h₁,h₂,h₃⟩,h₄⟩
      exact ⟨p,q,h₁,(separates_iff_square_targets d accept p q).1 h₂,h₃,h₄⟩
    · rintro ⟨p,q,h₁,h₂,h₃,h₄⟩
      exact ⟨(p,q),⟨h₁,(separates_iff_square_targets d accept p q).2 h₂,h₃⟩,h₄⟩

open P13.ThreeBlockDFA P13.Observation P11.FixedTyping

private theorem positive_padded_product {u v z w : List A}
    (hpos : 0 < u.length) (hv : u.length = v.length) (hz : u.length = z.length)
    (pre post : List A) (h : product u v z w) : pre ++ w ++ post ≠ [] := by
  obtain ⟨bs,hne,rfl⟩ := h
  cases bs with
  | nil => exact False.elim (hne rfl)
  | cons b bs =>
    have hlen : 0 < (spell u v z b).length := by
      cases b <;> simp only [spell] <;> omega
    intro e
    have hh := congrArg List.length e
    simp only [encode,List.length_append,List.length_nil] at hh
    omega

/-- The regular-language test detects failure on the exposed fibres, not
failure on all fibres of the DFA's transition semigroup. The DFA need
agree with the given test only on positive words. -/
theorem regular_test_fibre_quadratic {B : Type} [Semigroup B] [Fintype B]
    (t : PosWord A →ₙ* B) (ht : Function.Surjective t) (C : Set B)
    (d : Q → A → Q) (accept : Q → Bool) (i : Q)
    (hAccept : ∀ w, w ≠ [] → (accept (run d i w) = true ↔ TestLanguage t C w))
    (S : List Q) (L : List A) (hSN : S.Nodup) (hLN : L.Nodup)
    (hS : ∀ q, q ∈ S) (hL : ∀ a, a ∈ L) (ha : 0 < L.length) :
    ∃ out k, k ≤ 800*Fintype.card Q^2*L.length ∧
      (out = true ↔ ¬ RestrictedFibreCondition {C} t) := by
  obtain ⟨out,k,hk,he⟩ := regular_test_quadratic d accept i S L hSN hLN hS hL ha
  refine ⟨out,k,hk,he.trans ?_⟩
  rw [test_fibre_failure_iff_blockWitness t ht C]
  constructor
  · rintro ⟨p,q,pre,post,u,v,z,hpre,hp,hq,hu,hne,hl,hup,huq,hvp,hvq,hz,hzp,hzq⟩
    have hup' : 0 < u.length := List.length_pos_iff.mpr hu
    have hzp' : 0 < z.length := List.length_pos_iff.mpr hz
    obtain ⟨U,V,Z,_,_,_,hpos,hV,hZ,hUV,hUZ,hVZ,h⟩ :=
      dfa_to_three_blocks d accept i p q pre post u v z hpre hp hq hup huq hvp hvq
        hzp hzq hne hl hup' hzp'
    exact ⟨pre,post,U,V,Z,hpos,hV,hZ,hUV,hUZ,hVZ, fun w hw =>
      (hAccept _ (positive_padded_product hpos hV hZ pre post hw)).symm.trans (h w hw)⟩
  · rintro ⟨pre,post,U,V,Z,hpos,hV,hZ,hUV,hUZ,hVZ,h⟩
    obtain ⟨p,q,⟨pre',hpre⟩,⟨post',hp,hq⟩,⟨z,hz,hzp,hzq⟩,u,v,hu,_,hl,hne,hup,huq,hvp,hvq⟩ :=
      three_blocks_to_dfa d accept i pre post U V Z hpos hV hZ hUV hUZ hVZ
        (fun w hw => (hAccept _ (positive_padded_product hpos hV hZ pre post hw)).trans (h w hw))
    exact ⟨p,q,pre',post',u,v,z,hpre,hp,hq,hu,hne,hl,hup,huq,hvp,hvq,hz,hzp,hzq⟩

end P13.RegularTestGraph
