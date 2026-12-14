import P13.PhysicalPairMatch
import P13.PhysicalScanCounter
import P13.PhysicalOutcomeLink

/-! One descending alphabet iteration. The stored counter either
signals exhaustion or supplies the next label; a protected copy
restores the first source state before querying both table cells. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev TryCopySize (C : ℕ) := 2*Wide.size C
abbrev TryRestoreSize (C : ℕ) := 2+TryCopySize C
abbrev TryTailSize (C : ℕ) := TryRestoreSize C+PairMatchSize C
abbrev TryLetterSize (C : ℕ) := ScanArmSize C+TryTailSize C

def restorePlan {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved : Fin C) : List (Fin C×Fin C) :=
  [(saved,e 10)]

def restoreDriver {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved : Fin C) : Driver C 2 1 :=
  copyPlan (e 0) (restorePlan e saved)

def restoreSource {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved : Fin C) : Source (TryRestoreSize C) 1 :=
  link (fixedAdvance 1) (drive (restoreDriver e saved)) advanceExit
    (fun _ => (drive (restoreDriver e saved)).initial)

def restoreExit {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved : Fin C) : Fin (TryRestoreSize C)→Bool :=
  secondExit (nodeExit (copyPlanExit (restorePlan e saved)))

def tryTail {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C) : Source (TryTailSize C) 1 :=
  link (restoreSource e saved) (pairMatch e r s) (restoreExit e saved) (fun _ => (pairMatch e r s).initial)

def tryLetter {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C) : Source (TryLetterSize C) 1 :=
  link (scanArm (e 0) (e 9)) (tryTail e saved r s) armReady (fun _ => (tryTail e saved r s).initial)

def tryLetterExit {C : ℕ} : Fin (TryLetterSize C)→Bool := outcomeExit armEmpty (secondExit pairMatchExit)

def tryLetterStart {C n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (TryLetterSize C) n :=
  mapConfig leftPC (armStart (C:=C) i b t)

def tryLetterEmpty {C n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (TryLetterSize C) n :=
  mapConfig leftPC (armEnd true i b t)

def tryLetterEnd {C n : ℕ} (f g : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config (TryLetterSize C) n := mapConfig rightPC (mapConfig rightPC (pairMatchEnd f g i b t))

theorem try_letter_empty_framed {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column (e 0) ws)=0) (hCount : value (column (e 9) ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤4*(C*ws.length)+4 ∧
      BoundedTrace (tryLetter e saved r s) x (b+1+C*ws.length) (tryLetterStart i b t) as ∧
      FirstExit (tryLetter e saved r s) x tryLetterExit (tryLetterStart i b t) as (tryLetterEmpty i b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      (∀ k,k∉Set.range e → column k out=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨as,u,out,hT,hS,hE,hRows,hLen,_,hKeep,hL,hR⟩ :=
    scan_arm_first (e 0) (e 9) x i b t ws hZ hl hw hr
  simp only [hCount,decide_true] at hE
  rw [show armExit (C:=C)=(fun p => armReady p || armEmpty p) from funext arm_exit_split] at hE
  obtain ⟨he,hs⟩ := outcome_left_replay (scanArm (e 0) (e 9)) (tryTail e saved r s) armReady armEmpty
    (secondExit pairMatchExit) (fun _ => (tryTail e saved r s).initial) x hE hS (arm_outcome_flag true i b u).2
  exact ⟨as,u,out,hT,hs,he,hRows,hLen,(fun k hk => hKeep k (fun he => hk ⟨9,he.symm⟩)),hL,hR⟩

theorem try_letter_empty_first {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column (e 0) ws)=0) (hCount : value (column (e 9) ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol),as.length≤4*(C*ws.length)+4 ∧
      BoundedTrace (tryLetter e saved r s) x (b+1+C*ws.length) (tryLetterStart i b t) as ∧
      FirstExit (tryLetter e saved r s) x tryLetterExit (tryLetterStart i b t) as (tryLetterEmpty i b u) := by
  obtain ⟨as,u,_,hT,hS,hE,_,_,_,_,_⟩ :=
    try_letter_empty_framed e saved r s x i b t ws hZ hCount hl hw hr
  exact ⟨as,u,hT,hS,hE⟩

private theorem restore_first {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (saved : Fin C) (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),as.length≤(4*(C*ws.length)+3)+2 ∧
      BoundedTrace (restoreSource e saved) x (b+1+C*ws.length) (mapConfig leftPC (advanceAt 0 i b t)) as ∧
      FirstExit (restoreSource e saved) x (restoreExit e saved) (mapConfig leftPC (advanceAt 0 i b t)) as
        (mapConfig rightPC (driveStart (restoreDriver e saved) 1 i (b+1) u)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ column (e 10) out=column saved ws ∧
      (∀ p,p≠e 10→column p out=column p ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨bs,u,hB,hS,hE,hRows,hFrame⟩ := copy_plan_first (e 0) (restorePlan e saved) x i b t ws hl hw hr
  obtain ⟨hMove,hMoveS⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  let up := fun (_ : Fin 2) => (drive (restoreDriver e saved)).initial
  have hUp : resumeConfig up (advanceAt (Fin.last 1) i (b+1) t)=
      driveStart (restoreDriver e saved) 0 i (b+1) t := rfl
  obtain ⟨hAll,_⟩ := hMove.chain_bounded (fixedAdvance 1) (drive (restoreDriver e saved)) advanceExit up
    x (0 : Fin 1) (hMoveS.mono (l:=b+1+C*ws.length) (by omega)) (hUp.symm ▸ hS)
  have hAllE := linked_first_exit (fixedAdvance 1) (drive (restoreDriver e saved)) advanceExit
    (nodeExit (copyPlanExit (restorePlan e saved))) up x (0 : Fin 1) hMove (hUp.symm ▸ hE)
  let out := (evaluate .copy saved (e 10) false ws).2
  refine ⟨0::0::bs,u,out,?_,hAll,hAllE,hRows,eval_length ..,copy_destination ..,
    fun p hp => other_column .copy saved (e 10) p false ws hp,
    (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr⟩
  simp only [List.length_cons]
  simp only [restorePlan,List.length_cons,List.length_nil,Nat.one_mul] at hB
  omega

theorem try_letter_prefix_first {C N n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (hSaved : saved∉Set.range e) (hROut : r∉Set.range e) (hSOut : s∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (table : DensePrefix x w d) (p q U V : Fin n) (a : Fin m)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hCount : value (column (e 9) ws)=a.val+1) (hP : value (column saved ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let posP := (p.val*m+a.val)*w
    let posQ := (q.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let W := 4*(C*ws.length)+3
    let f := decide (d p a≠U)
    let g := decide (d q a≠V)
    let pairTime := wideCellDebit C ws.length w posP a.val p.val i.val+1+
      (2*W+1+wideCellDebit C ws.length w posQ a.val q.val (posP+w+1))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤(W+1)+1+(W+2)+1+pairTime+1+(2*(4*(C*ws.length)+2)+3) ∧
      BoundedTrace (tryLetter e saved r s) x cap (tryLetterStart i b t) as ∧
      FirstExit (tryLetter e saved r s) x tryLetterExit (tryLetterStart i b t) as (tryLetterEnd f g j b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (e 9) out)=a.val ∧
      (∀ k,k∉Set.range e → column k out=column k ws) ∧
      (∀ k : Fin CellWorkSize,9≤k.val → k≠9 → k≠10 → k≠14 → column (e k) out=column (e k) ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧
      u b=marker ∧ u cap=marker ∧ j.val=posQ+w+1 := by
  obtain ⟨as,t₁,u₁,hA,hAS,hAE,hRows₁,hL₁,hCnt,hKeep₁,hL,hR₁⟩ :=
    scan_arm_first (e 0) (e 9) x i b t ws hZ hl hw hr
  have hNz : value (column (e 9) ws)≠0 := by omega
  simp only [hNz,decide_false] at hAE
  rw [show armExit (C:=C)=(fun p => armReady p || armEmpty p) from funext arm_exit_split] at hAE
  have hCount₁ := hCnt (Nat.pos_of_ne_zero hNz)
  rw [hCount,Nat.add_sub_cancel] at hCount₁
  have hR₁' : t₁ (b+1+C*u₁.length)=marker := by rw [hL₁]; exact hR₁
  obtain ⟨bs,t₂,u₂,hB,hBS,hBE,hRows₂,hL₂,hP₂,hKeep₂,hL₂mark,hR₂⟩ :=
    restore_first e saved x i b t₁ u₁ hL hRows₁ hR₁'
  have hL₂' : u₂.length=ws.length := hL₂.trans hL₁
  have hR₂' : t₂ (b+1+C*u₂.length)=marker := by rw [hL₂]; exact hR₂
  have hOutside₀ (k : Fin C) (hk : k∉Set.range e) (j : Fin CellWorkSize) : k≠e j :=
    fun he => hk ⟨j,he.symm⟩
  have hNo₁ (k : Fin CellWorkSize) (h : k≠9) : e k≠e 9 := fun he => h (e.injective he)
  have hNo₂ (k : Fin CellWorkSize) (h : k≠10) : e k≠e 10 := fun he => h (e.injective he)
  have hKeep (k : Fin C) (h₁ : k≠e 9) (h₂ : k≠e 10) : column k u₂=column k ws :=
    (hKeep₂ k h₂).trans (hKeep₁ k h₁)
  have hValue (k : Fin CellWorkSize) (h₁ : k≠9) (h₂ : k≠10) :
      value (column (e k) u₂)=value (column (e k) ws) := congrArg value (hKeep _ (hNo₁ _ h₁) (hNo₂ _ h₂))
  have hP₂' : value (column (e 10) u₂)=p.val :=
    (congrArg value (hP₂.trans (hKeep₁ saved (hOutside₀ saved hSaved 9)))).trans hP
  have hA₂ : value (column (e 9) u₂)=a.val :=
    (congrArg value (hKeep₂ _ (hNo₂ 9 (by decide)))).trans hCount₁
  obtain ⟨cs,u,out,j,hC,hCS,hCE,_,hRows₃,hL₃,hKeep₃,hCaller₃,hZ₃,hStride₃,hLeft,hRight,hJ⟩ :=
    pair_match_prefix_first e r s hROut hSOut h d x table p q U V a i b t₂ u₂ hWpos
      ((hValue 0 (by decide) (by decide)).trans hZ) hA₂ hP₂'
      ((hValue 11 (by decide) (by decide)).trans hW) ((hValue 12 (by decide) (by decide)).trans hOne)
      ((hValue 13 (by decide) (by decide)).trans hQ) ((hValue 5 (by decide) (by decide)).trans hStride)
      ((congrArg value (hKeep r (hOutside₀ r hROut 9) (hOutside₀ r hROut 10))).trans hR)
      ((congrArg value (hKeep s (hOutside₀ s hSOut 9) (hOutside₀ s hSOut 10))).trans hS)
      (hL₂'.symm ▸ hFit) (hL₂'.symm ▸ hCap) hL₂mark hRows₂ hR₂'
  rw [hL₁] at hB hBS
  rw [hL₂'] at hC hCS hRight
  let up₂ := fun (_ : Fin (TryRestoreSize C)) => (pairMatch e r s).initial
  have hUp₂ : resumeConfig up₂ (mapConfig rightPC (driveStart (restoreDriver e saved) 1 i (b+1) t₂))=
      pairMatchStart e i b t₂ := rfl
  obtain ⟨hTail,_⟩ := hBE.chain_bounded (restoreSource e saved) (pairMatch e r s) (restoreExit e saved)
    up₂ x (0 : Fin 1) hBS (hUp₂.symm ▸ hCS)
  have hTailE := linked_first_exit (restoreSource e saved) (pairMatch e r s) (restoreExit e saved)
    pairMatchExit up₂ x (0 : Fin 1) hBE (hUp₂.symm ▸ hCE)
  let up₁ := fun (_ : Fin (ScanArmSize C)) => (tryTail e saved r s).initial
  have hUp₁ : resumeConfig up₁ (armEnd (C:=C) false i b t₁)=mapConfig leftPC (advanceAt 0 i b t₁) := rfl
  have hArm := arm_outcome_flag (C:=C) false i b t₁
  obtain ⟨hAllE,hAll⟩ := outcome_link_replay (scanArm (e 0) (e 9)) (tryTail e saved r s)
    armReady armEmpty (secondExit pairMatchExit) up₁ x (0 : Fin 1) hAE hAS
    hArm.1 hArm.2 (hUp₁.symm ▸ hTailE) (hUp₁.symm ▸ hTail)
  refine ⟨as++0::(bs++0::cs),u,out,j,?_,hAll,hAllE,hRows₃,hL₃.trans hL₂',
    (congrArg value (hCaller₃ 9 (by decide) (by decide) (by decide))).trans hA₂,
    (fun k hk => (hKeep₃ k hk).trans (hKeep k (hOutside₀ k hk 9) (hOutside₀ k hk 10))),
    (fun k hk h₉ h₁₀ h₁₄ => (hCaller₃ k hk h₁₀ h₁₄).trans (hKeep _ (hNo₁ _ h₉) (hNo₂ _ h₁₀))),
    hZ₃.trans (hKeep _ (hNo₁ _ (by decide)) (hNo₂ _ (by decide))),
    hStride₃.trans (hKeep _ (hNo₁ _ (by decide)) (hNo₂ _ (by decide))),hLeft,hRight,hJ⟩
  simp only [List.length_append,List.length_cons]
  omega

theorem try_letter_valid_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (hSaved : saved∉Set.range e) (hROut : r∉Set.range e) (hSOut : s∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (p q U V : Fin n) (a : Fin m)
    (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hCount : value (column (e 9) ws)=a.val+1) (hP : value (column saved ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let posP := (p.val*m+a.val)*w
    let posQ := (q.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let W := 4*(C*ws.length)+3
    let f := decide (d p a≠U)
    let g := decide (d q a≠V)
    let pairTime := wideCellDebit C ws.length w posP a.val p.val i.val+1+
      (2*W+1+wideCellDebit C ws.length w posQ a.val q.val (posP+w+1))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (n*(m*w)+2)),
      as.length≤(W+1)+1+(W+2)+1+pairTime+1+(2*(4*(C*ws.length)+2)+3) ∧
      BoundedTrace (tryLetter e saved r s) (raw h d) cap (tryLetterStart i b t) as ∧
      FirstExit (tryLetter e saved r s) (raw h d) tryLetterExit (tryLetterStart i b t) as (tryLetterEnd f g j b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (e 9) out)=a.val ∧
      (∀ k,k∉Set.range e → column k out=column k ws) ∧
      (∀ k : Fin CellWorkSize,9≤k.val → k≠9 → k≠10 → k≠14 → column (e k) out=column (e k) ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧
      u b=marker ∧ u cap=marker := by
  obtain ⟨as,u,rows,j,hT,hB,hE,hRows,hLen,hR,hKeep,hCaller,hZero,hStride',hLeft,hRight,_⟩ :=
    try_letter_prefix_first e saved r s hSaved hROut hSOut h d (raw h d) (raw_dense_prefix h d) p q U V a i b t ws
      hWpos hZ hCount hP hW hOne hQ hStride hR hS hFit hCap hl hw hr
  exact ⟨as,u,rows,j,hT,hB,hE,hRows,hLen,hR,hKeep,hCaller,hZero,hStride',hLeft,hRight⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
