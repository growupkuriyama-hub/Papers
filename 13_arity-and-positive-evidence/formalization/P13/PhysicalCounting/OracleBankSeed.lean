import P13.PhysicalCounting.OracleWalkMove

/-! Initialize the raw oracle scratch from protected counting
registers. Old contents of the diagnostic fields do not matter.
The raw source ordinal and all constants survive the copy. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

structure SeedSources (C : ℕ) where
  zero : Fin C
  one : Fin C
  states : Fin C
  alphabet : Fin C
  fuelRadix : Fin C
  ordinal : Fin C

def SeedSources.cols {C : ℕ} (S : SeedSources C) : List (Fin C) :=
  [S.zero,S.one,S.states,S.alphabet,S.fuelRadix,S.ordinal]

def seedColumn {C : ℕ} (S : SeedSources C) (k : Fin 14) : Fin C :=
  match k.val with
  | 0 => S.one
  | 2 => S.states
  | 3 => S.alphabet
  | 4 => S.fuelRadix
  | 5 => S.ordinal
  | _ => S.zero

theorem seed_column_is_source {C : ℕ} (S : SeedSources C) (k : Fin 14) :
    seedColumn S k∈S.cols := by
  unfold seedColumn
  split <;> simp [SeedSources.cols]

def rawSlots : List (Fin 14) := (List.finRange 14).filter (· != 1)

def seedPlan {C : ℕ} (layout : Fin 14↪Fin C) (S : SeedSources C) : List (Fin C×Fin C) :=
  rawSlots.map (fun k => (seedColumn S k,layout k))

def seededRawBank {C : ℕ} (layout : Fin 14↪Fin C) (S : SeedSources C) : AlignedRoutine :=
  copyRoutine S.zero (seedPlan layout S)

set_option maxHeartbeats 800000 in
theorem raw_seed_exact {C n m b : ℕ} (layout : Fin 14↪Fin C) (S : SeedSources C)
    (ord : Fin (vertexWidth n m b)) (ws : List (Row C))
    (hProtect : ∀ k∈S.cols,k∉Set.range layout)
    (hZ : value (column S.zero ws)=0) (hO : value (column S.one ws)=1)
    (hN : value (column S.states ws)=n) (hM : value (column S.alphabet ws)=m)
    (hB : value (column S.fuelRadix ws)=b+1) (hOrd : value (column S.ordinal ws)=ord.val) :
    let out := runCopies (seedPlan layout S) ws
    readyRaw layout ord out ∧
      (∀ k,k∉Set.range layout → column k out=column k ws) := by
  let plan := seedPlan layout S
  have hNodup : (plan.map Prod.snd).Nodup := by
    have hSlots : rawSlots.Nodup := by decide
    exact (show (rawSlots.map layout).Nodup from hSlots.map layout.injective)
  have hProtected : ∀ a∈plan,∀ w∈plan,a.1≠w.2 := by
    intro a ha w hw he
    obtain ⟨ka,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨kw,_,rfl⟩ := List.mem_map.mp hw
    exact (hProtect _ (seed_column_is_source S ka)) ⟨kw,he.symm⟩
  have hDestination (k : Fin 14) (hk : k≠1) :
      value (column (layout k) (runCopies plan ws))=value (column (seedColumn S k) ws) := by
    have hMem : k∈rawSlots := by simp [rawSlots,hk]
    have hp : (seedColumn S k,layout k)∈plan :=
      List.mem_map.mpr ⟨k,hMem,rfl⟩
    exact congrArg value (prepare_copy_destination plan ws hNodup hProtected (seedColumn S k,layout k) hp)
  refine ⟨⟨?_,?_⟩,?_⟩
  · have he := hDestination 5 (by decide)
    exact he.trans hOrd
  · intro k h1 h5
    rw [hDestination k h1]
    have hNo1 : k.val≠1 := fun he => h1 (Fin.ext he)
    have hNo5 : k.val≠5 := fun he => h5 (Fin.ext he)
    have hu := k.isLt
    have hCases : k.val=0 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=6 ∨ k.val=7 ∨
        k.val=8 ∨ k.val=9 ∨ k.val=10 ∨ k.val=11 ∨ k.val=12 ∨ k.val=13 := by omega
    rcases hCases with hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj
    all_goals simp only [seedColumn,diagnosticInput,hj]; assumption
  · intro k hk
    exact runCopies_protect plan ws k (by
      intro a ha hEq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact hk ⟨j,hEq.symm⟩)

theorem seed_raw_first {C l n m b : ℕ} (layout : Fin 14↪Fin C) (S : SeedSources C)
    (ord : Fin (vertexWidth n m b)) (x : Fin l→Bool) (i : Fin (l+2)) (b₀ : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (hProtect : ∀ k∈S.cols,k∉Set.range layout)
    (hZ : value (column S.zero ws)=0) (hO : value (column S.one ws)=1)
    (hN : value (column S.states ws)=n) (hM : value (column S.alphabet ws)=m)
    (hB : value (column S.fuelRadix ws)=b+1) (hOrd : value (column S.ordinal ws)=ord.val)
    (hl : t b₀=marker) (hw : Rows t (b₀+1) ws) (hr : t (b₀+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (seededRawBank layout S) x i (b₀+1) (b₀+1+C*ws.length)
      ((seedPlan layout S).length*(4*(C*ws.length)+3)) t u ∧
      Rows u (b₀+1) out ∧ out.length=ws.length ∧ readyRaw layout ord out ∧
      (∀ k,k∉Set.range layout → column k out=column k ws) ∧ u b₀=marker ∧ u (b₀+1+C*ws.length)=marker := by
  obtain ⟨u,hRun,hRows,hL,hR⟩ := copy_routine_first S.zero (seedPlan layout S) x i b₀ t ws hl hw hr
  obtain ⟨hData,hFrame⟩ := raw_seed_exact layout S ord ws hProtect hZ hO hN hM hB hOrd
  exact ⟨u,runCopies (seedPlan layout S) ws,hRun,hRows,runCopies_length _ _,hData,hFrame,hL,hR⟩

structure SeedBankReady {C n m b : ℕ} (S : SeedSources C) (ord : Fin (vertexWidth n m b))
    (ws : List (Row C)) : Prop where
  zero : value (column S.zero ws)=0
  one : value (column S.one ws)=1
  states : value (column S.states ws)=n
  alphabet : value (column S.alphabet ws)=m
  fuelRadix : value (column S.fuelRadix ws)=b+1
  ordinal : value (column S.ordinal ws)=ord.val

theorem SeedBankReady.transport {C n m b : ℕ} {S : SeedSources C}
    {ord : Fin (vertexWidth n m b)} {ws out : List (Row C)}
    (hIn : SeedBankReady S ord ws) (frame : ∀ k∈S.cols,column k out=column k ws) :
    SeedBankReady S ord out := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [frame _ (by simp [SeedSources.cols])]; exact hIn.zero
  · rw [frame _ (by simp [SeedSources.cols])]; exact hIn.one
  · rw [frame _ (by simp [SeedSources.cols])]; exact hIn.states
  · rw [frame _ (by simp [SeedSources.cols])]; exact hIn.alphabet
  · rw [frame _ (by simp [SeedSources.cols])]; exact hIn.fuelRadix
  · rw [frame _ (by simp [SeedSources.cols])]; exact hIn.ordinal

def seededRawPair {C : ℕ} (p q : Fin 14↪Fin C) (S T : SeedSources C) : AlignedRoutine :=
  (seededRawBank p S).thenCall (seededRawBank q T)

def seedPairCost {C : ℕ} (p q : Fin 14↪Fin C) (S T : SeedSources C) (width : ℕ) : ℕ :=
  (seedPlan p S).length*(4*(C*width)+3)+1+(seedPlan q T).length*(4*(C*width)+3)

theorem seed_raw_pair_first {C l n m b : ℕ} (p q : Fin 14↪Fin C) (S T : SeedSources C)
    (left right : Fin (vertexWidth n m b)) (x : Fin l→Bool) (i : Fin (l+2)) (origin : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (hDis : Disjoint (Set.range p) (Set.range q))
    (hProtect : ∀ k∈S.cols ++ T.cols,k∉Set.range p ∧ k∉Set.range q)
    (hS : SeedBankReady S left ws) (hT : SeedBankReady T right ws)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (seededRawPair p q S T) x i (origin+1) (origin+1+C*ws.length)
        (seedPairCost p q S T ws.length) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧ readyRaw p left out ∧ readyRaw q right out ∧
      (∀ k,k∉Set.range p → k∉Set.range q → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  obtain ⟨s,mid,hA,hMid,hN,hReadyL,hFrame,hL,hR⟩ :=
    seed_raw_first p S left x i origin t ws (fun k hk => (hProtect k (List.mem_append.mpr (.inl hk))).1)
      hS.zero hS.one hS.states hS.alphabet hS.fuelRadix hS.ordinal hl hw hr
  have hT' := hT.transport (fun k hk => hFrame k (hProtect k (List.mem_append.mpr (.inr hk))).1)
  have hR' : s (origin+1+C*mid.length)=marker := by rw [hN]; exact hR
  obtain ⟨u,out,hB,hOut,hN',hReadyR,hFrame',hL',hR''⟩ :=
    seed_raw_first q T right x i origin s mid (fun k hk => (hProtect k (List.mem_append.mpr (.inr hk))).2)
      hT'.zero hT'.one hT'.states hT'.alphabet hT'.fuelRadix hT'.ordinal hL hMid hR'
  rw [hN] at hB hN' hR''
  have hp (k : Fin 14) : column (p k) out=column (p k) mid :=
    hFrame' _ (fun hk => Set.disjoint_left.mp hDis ⟨k,rfl⟩ hk)
  refine ⟨u,out,hA.then hB,hOut,hN',?_,hReadyR,?_,hL',hR''⟩
  · refine ⟨?_,?_⟩
    · rw [hp]; exact hReadyL.1
    · intro k h1 h5
      rw [hp]; exact hReadyL.2 k h1 h5
  · intro k hxp hxq
    exact (hFrame' k hxq).trans (hFrame k hxp)

end P13.Diagnostics.Indexed.PhysicalAdapter
