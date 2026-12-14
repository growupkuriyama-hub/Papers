import P13.PhysicalCounting.DiagnosticTableValidated
import P13.PhysicalCounting.DiagnosticFooterSyntax
import P13.PhysicalCounting.DiagnosticFleischerJackInput

/-! Reject missing separators in the whole diagnostic, not merely
in a detached footer function. Before the footer returns, no
accepting control is available to the input parser. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack
open TwoTrack.CommandLoop
open DiagnosticColumns

private def NoAcceptInstruction {q c : ℕ} (M : Source q c) : Prop :=
  ∀ p i s a, M.action p i s a≠.accept

private theorem link_no_accept_instr {q r c : ℕ} {A : Source q c} {B : Source r c}
    (exit : Fin q→Bool) (g : Fin q→Fin r) (ha : NoAcceptInstruction A) (hb : NoAcceptInstruction B) :
    NoAcceptInstruction (link A B exit g) := by
  intro p i s a
  have hMap {q r : ℕ} (f : Fin q→Fin r) (z : Op q) (h : z≠.accept) : mapOp f z≠.accept := by
    cases z <;> simp_all [mapOp]
  simp only [link]
  cases h : (finSumFinEquiv (m:=q) (n:=r)).symm p with
  | inl k =>
    by_cases hx : exit k=true
    · simp [h,hx]
    · simpa only [h,if_neg hx] using hMap leftPC _ (ha k i s a)
  | inr k => simpa only [h] using hMap rightPC _ (hb k i s a)

private theorem looping_no_accept_instr {q c : ℕ} (M : Source q c) (again : Fin q→Bool)
    (h : NoAcceptInstruction M) : NoAcceptInstruction (looping M again) := by
  intro p i t a
  simp only [looping]
  split
  · intro h'; cases h'
  · exact h p i t a

private theorem no_instr_no_accept {q c N : ℕ} (M : Source q c) (h : NoAcceptInstruction M) (x : Fin N→Bool)
    (p : Config q N) (hp : p≠none) (as : List (Fin c)) : read (TwoTrack.step M x) p as≠none := by
  have stepNo (p : Config q N) (hp : p≠none) (a : Fin c) : TwoTrack.step M x p a≠none := by
    rcases p with _|(_|⟨pc,i,j,t⟩)
    · exact (hp rfl).elim
    · intro h'; cases h'
    simp only [TwoTrack.step]
    cases he : M.action pc (readInput x i) (t j) a with
    | accept => exact (h pc _ _ a he).elim
    | reject => intro h'; cases h'
    | next k s di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]
  induction as generalizing p with
  | nil => exact hp
  | cons a as ih =>
    rw [read_cons]
    exact ih _ (stepNo p hp a)

private theorem footer_field_no_accept (zero dst : Fin 128) : NoAcceptInstruction (footerField zero dst) := by
  unfold footerField footerFieldRound footerIncrement
  apply looping_no_accept_instr
  apply link_no_accept_instr
  · intro p i s a
    simp only [readLeftCell]
    split
    · intro h; cases h
    split
    · cases i <;> intro h <;> cases h
    · intro h; cases h
  · apply link_no_accept_instr
    · intro p i s a
      simp only [fixedAdvance]
      split <;> intro h <;> cases h
    · intro p i s a
      simp only [TwoTrack.Wide.program]
      split <;> intro h <;> cases h

private theorem three_fields_no_accept : NoAcceptInstruction threeFooterFields := by
  unfold threeFooterFields twoFooterFields
  exact link_no_accept_instr _ _ (link_no_accept_instr _ _ (footer_field_no_accept initZero initW)
      (footer_field_no_accept initZero initM)) (footer_field_no_accept initZero initN)

theorem blank_footer_read_cannot_accept {N : ℕ} (x : Fin N→Bool) (as : List (Fin 1)) :
    read (TwoTrack.step (blankReadFooter 22 8) x) (initial (blankReadFooter 22 8)) as≠none := by
  let A := blankWorkspace 22 8
  let B := threeFooterFields
  let f := fun (_ : Fin (BlankWorkspaceControl 22 8)) => B.initial
  obtain ⟨t,ws,ps,_,_,_,_,_,hE,_⟩ := blank_workspace_first x 22 8 (by decide)
  intro h
  have hRun : Reach (unboundedStep (compile (blankReadFooter 22 8)) x)
      (encode (initial (blankReadFooter 22 8))) none := by
    rw [binary_reach_accept]
    exact ⟨as,h⟩
  have hCases := (link_accepts_cases A B (blankWorkspaceExit 22 8) f x (initial A)).mp hRun
  rcases hCases with ⟨w,hh⟩ | ⟨u,w,a,v,hReturn,hTail⟩
  · exact hE.before_not_accepted (fun p a b => by rw [Subsingleton.elim a b]) hh rfl
  · rw [hReturn.unique_end hE] at hTail
    exact no_instr_no_accept B three_fields_no_accept x _ (by intro he; cases he) _ hTail

private theorem link_no_accept_from_left {q r c N : ℕ} (A : Source q c) (B : Source r c)
    (f : Fin q→Bool) (g : Fin q→Fin r) (x : Fin N→Bool) (p : Config q N)
    (ha : ∀ as, read (TwoTrack.step A x) p as≠none)
    (he : ∀ as u, ¬FirstExit A x f p as u) (as : List (Fin c)) :
    read (TwoTrack.step (link A B f g) x) (mapConfig leftPC p) as≠none := by
  intro h
  have hRun : Reach (unboundedStep (compile (link A B f g)) x) (encode (mapConfig leftPC p)) none := by
    rw [binary_reach_accept]
    exact ⟨as,h⟩
  rcases (link_accepts_cases A B f g x p).mp hRun with ⟨w,hW⟩|⟨u,w,_,_,hW,_⟩
  · exact ha w hW.replay
  · exact he w u hW

private theorem link_no_return_from_left {q r c N : ℕ} (A : Source q c) (B : Source r c)
    (f : Fin q→Bool) (f' : Fin r→Bool) (g : Fin q→Fin r) (x : Fin N→Bool) (p : Config q N)
    (he : ∀ as u, ¬FirstExit A x f p as u) (as : List (Fin c)) (v : Config (q+r) N) :
    ¬FirstExit (link A B f g) x (secondExit f') (mapConfig leftPC p) as v := by
  intro h
  obtain ⟨u,_,bs,_,_,_,_,hU,_⟩ := linked_first_exit_inv A B f f' g x h
  exact he bs u hU

private theorem choice_read_zero {q c N : ℕ} (M : Source q 1) (x : Fin N→Bool)
    (p : Config q N) (as : List (Fin c)) :
    read (TwoTrack.step (singleChoice M c) x) p as =
      read (TwoTrack.step M x) p (List.replicate as.length 0) := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.length_cons,List.replicate_succ,read_cons,singleChoice_step,ih]

private theorem strip_fixed_choice_exit {q c N : ℕ} (M : Source q 1) (x : Fin N→Bool)
    (f : Fin q→Bool) {p u : Config q N} {as : List (Fin c)}
    (h : FirstExit (singleChoice M c) x f p as u) :
    FirstExit M x f p (List.replicate as.length 0) u := by
  induction h with
  | done he => exact .done he
  | more hp _ ih =>
    simp only [List.length_cons,List.replicate_succ]
    refine .more hp ?_
    simpa only [singleChoice_step] using ih

theorem validated_footer_rejects_missing_separators {N : ℕ} (x : Fin N→Bool)
    (hl : ¬∃ (i j k : Fin N), i.val<j.val ∧ j.val<k.val ∧ x i=false ∧ x j=false ∧ x k=false) :
    ¬Accepts validatedFooterMachine x (preparedCap N) := by
  let A := blankReadFooter 22 8
  let B := blankShapeProducts 22 8
  let C := blankShapeCheck 22 8
  let T := positiveWidthThen scanDiagnosticSuffix
  let f := blankFooterExit 22 8
  let g := secondExit (q:=BlankFooterControl 22 8) footerProductsExit
  let h := blankShapeExit 22 8
  have hA (as : List (Fin 1)) (u) : ¬FirstExit A x f (initial A) as u :=
    fun he => hl ((blank_footer_returns_iff_three_zeros x).mp ⟨as,u,he⟩)
  have ha (as : List (Fin 1)) : read (TwoTrack.step A x) (initial A) as≠none :=
    blank_footer_read_cannot_accept x as
  have hB (as : List (Fin 1)) (u) : ¬FirstExit B x g (initial B) as u :=
    link_no_return_from_left A footerProducts f footerProductsExit (fun _ => footerProducts.initial) x (initial A) hA as u
  have hb (as : List (Fin 1)) : read (TwoTrack.step B x) (initial B) as≠none :=
    link_no_accept_from_left A footerProducts f (fun _ => footerProducts.initial) x (initial A) ha hA as
  have hC (as : List (Fin 1)) (u) : ¬FirstExit C x h (initial C) as u :=
    link_no_return_from_left B shapeCheck g shapeExit (fun _ => shapeCheck.initial) x (initial B) hB as u
  have hc (as : List (Fin 1)) : read (TwoTrack.step C x) (initial C) as≠none :=
    link_no_accept_from_left B shapeCheck g (fun _ => shapeCheck.initial) x (initial B) hb hB as
  let D := singleChoice C 2
  let U := pad (Nat.le_succ _) T
  let f' := guardPC shapeOK (fun _ => T.initial)
  let P := link D U h f'
  have hD (as : List (Fin 2)) (u) : ¬FirstExit D x h (initial D) as u := by
    intro hD
    exact hC _ _ (strip_fixed_choice_exit C x h hD)
  have hd (as : List (Fin 2)) : read (TwoTrack.step D x) (initial D) as≠none := by
    change read (TwoTrack.step (singleChoice C 2) x) (initial C) as≠none
    rw [choice_read_zero]
    exact hc _
  intro hAcc
  obtain ⟨as,_,hRun⟩ := (accepts_iff_unbounded_within _ _ _).mp hAcc
  have hR : Reach (unboundedStep (compile P) x) (encode (initial P)) none := by
    rw [encode_initial]
    exact ⟨as,hRun⟩
  rw [binary_reach_accept] at hR
  obtain ⟨bs,hBs⟩ := hR
  exact link_no_accept_from_left D U h f' x (initial D) hd hD bs hBs

theorem three_physical_zeros_imply_count {N : ℕ} (x : Fin N→Bool)
    (i j k : Fin N) (hij : i.val<j.val) (hjk : j.val<k.val)
    (hi : x i=false) (hj : x j=false) (hk : x k=false) :
    3≤(List.ofFn x).count false := by
  let l := (List.finRange N).filter (fun p => x p==false)
  have hNodup : l.Nodup := (List.nodup_finRange N).filter _
  have hne₁ : i≠j := fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h)
  have hne₂ : i≠k := fun h => (Nat.ne_of_lt (hij.trans hjk)) (congrArg Fin.val h)
  have hne₃ : j≠k := fun h => (Nat.ne_of_lt hjk) (congrArg Fin.val h)
  have hSub : ({i,j,k} : Finset (Fin N)) ⊆ l.toFinset := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> simp [l,hi,hj,hk]
  have hCount := Finset.card_le_card hSub
  have hCard : ({i,j,k} : Finset (Fin N)).card=3 := by
    rw [Finset.card_insert_of_not_mem (by simp [hne₁,hne₂]),
      Finset.card_insert_of_not_mem (by simp [hne₃]),Finset.card_singleton]
  rw [hCard,List.toFinset_card_of_nodup hNodup] at hCount
  rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  exact hCount

theorem validated_raw_exact (raw : List Bool) :
    Accepts validatedFooterMachine (listInput raw) (preparedCap raw.length) ↔
      ∃ F, encodeTableFooter F=raw ∧ ValidFooter F ∧
      ∃ d : Fin F.states→Fin F.alphabet→Fin F.states, DensePrefix (footerInput F) F.bits d ∧ TableCondition d := by
  constructor
  · intro h
    cases he : parseTableFooter raw with
    | some F =>
      have hCode := parse_table_footer_canonical he
      refine ⟨F,hCode,?_⟩
      subst raw
      exact (validated_footer_exact F).mp h
    | none =>
      have hNo : (parseTableFooter raw).isSome≠true := by simp [he]
      have hLt : ¬3≤raw.count false := fun h => hNo ((parse_footer_some_iff_three_separators raw).mpr h)
      have hList : List.ofFn (listInput raw)=raw := by
        have hf : listInput raw=(fun i : Fin raw.length => raw[i.val]) := by
          funext i
          exact congrArg (·.getD false) (List.getElem?_eq_getElem i.isLt)
        rw [hf,List.ofFn_getElem]
      exact (validated_footer_rejects_missing_separators (listInput raw)
        (by
          rintro ⟨i,j,k,hij,hjk,hi,hj,hk⟩
          have hp := three_physical_zeros_imply_count (listInput raw) i j k hij hjk hi hj hk
          rw [hList] at hp
          exact hLt hp) h).elim
  · rintro ⟨F,hCode,hF⟩
    subst raw
    exact (validated_footer_exact F).mpr hF


/-- The same fixed validator has polynomial accepting witnesses for
its exact raw-input language. This only bounds successful witnesses,
not all branches of the unbounded program. -/
theorem validated_raw_short_exact (raw : List Bool) :
    let N := raw.length
    let M := validatedFooterMachine
    let x := listInput raw
    (∃ as, as.length+1≤configurationCoefficient 2304 5890
        (let controls {q c : ℕ} (_ : Program q c) := q; controls M) * (N+1)^(1+1+2304) ∧
      Within M x (preparedCap N) (unboundedStart M) as ∧
      read (unboundedStep M x) (unboundedStart M) as=none) ↔
      ∃ F, encodeTableFooter F=raw ∧ ValidFooter F ∧
      ∃ d : Fin F.states→Fin F.alphabet→Fin F.states, DensePrefix (footerInput F) F.bits d ∧ TableCondition d := by
  refine Iff.trans ⟨?_,?_⟩ (validated_raw_exact raw)
  · rintro ⟨as,_,hs,he⟩
    exact (accepts_iff_unbounded_within _ _ _).mpr ⟨as,hs,he⟩
  · intro h
    obtain ⟨as,hs,he⟩ := (accepts_iff_unbounded_within _ _ _).mp h
    obtain ⟨bs,hB,hS,hE⟩ := shorten_within_accept _ _ _ _ hs he
    exact ⟨bs,hB.trans (physical_prepared_polynomial_card _ _),hS,hE⟩

theorem validated_represented_footer (F : TableFooter) (hv : ValidFooter F)
    (d : Fin F.states→Fin F.alphabet→Fin F.states) (hx : DensePrefix (footerInput F) F.bits d) :
    Accepts validatedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) ↔ TableCondition d := by
  refine (validated_footer_exact_valid_header F hv).trans ⟨?_,fun h => ⟨d,hx,h⟩⟩
  rintro ⟨e,he,h⟩
  have hEq : e=d := by
    funext p a
    apply Fin.ext
    exact (he.cell (valid_footer_fits hv) p a).symm.trans (hx.cell (valid_footer_fits hv) p a)
  exact hEq ▸ h

/-- The printed reduction now lands in the exact full-language
validator. This does not implement the source-side output transducer. -/
theorem validated_fleischer_jack_input {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (final : Fin n→Bool) (h₀ : final q₀=false) :
    let F := tableFooterOf (show 0<n*n+1 by omega) (FleischerJack.table d q₀ final)
    Accepts validatedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) ↔
      ¬FleischerJack.accepted d q₀ final := by
  let T := FleischerJack.table d q₀ final
  have hn : 0<n*n+1 := by omega
  have hm : 0<m*n+2 := by omega
  exact (validated_represented_footer (tableFooterOf hn T) (table_footer_valid hn hm T) T
    (table_footer_dense_prefix hn T)).trans (FleischerJack.table_condition_iff_empty d q₀ final h₀)

end P13.Diagnostics.Indexed.PhysicalAdapter
