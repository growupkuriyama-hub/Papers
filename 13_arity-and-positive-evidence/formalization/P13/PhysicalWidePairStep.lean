import P13.PhysicalPairStep
import P13.PhysicalWideRepeatCell

/-! Repeat a pair transition inside a larger live bank. The caller
can retain target coordinates, vertex tags and physical loop counters
outside the selected sub-bank through both table calls. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def wideStorePlan {C : ℕ} (e : Fin CellWorkSize↪Fin C) : List (Fin C×Fin C) := mapCopyPlan e pairStorePlan
def widePairStore {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Driver C 3 1 := copyPlan (e 0) (wideStorePlan e)

abbrev WidePairCellSize (C : ℕ) := WideRepeatCellSize C+(3*Wide.size C+WideRepeatCellSize C)

def widePairTail {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Source (3*Wide.size C+WideRepeatCellSize C) 1 :=
  link (drive (widePairStore e)) (wideRepeatCell e) (nodeExit (copyPlanExit (wideStorePlan e)))
    (fun _ => (wideRepeatCell e).initial)

def widePairCell {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Source (WidePairCellSize C) 1 :=
  link (wideRepeatCell e) (widePairTail e) wideRepeatCellExit (fun _ => (widePairTail e).initial)

def widePairExit {C : ℕ} : Fin (WidePairCellSize C)→Bool := secondExit (secondExit wideRepeatCellExit)

def wideCellDebit (C rows w pos a p i : ℕ) : ℕ :=
  let W := 4*(C*rows)+3
  6*W+1+((2*a+1)*W+1+((2*p+1)*W+1+(4*(C*rows)+i+7+(pos+2)*W+3+(3*w+1)*W)))

theorem wide_pair_prefix_first {C N n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (table : DensePrefix x w d)
    (p q : Fin n) (a : Fin m) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let posP := (p.val*m+a.val)*w
    let posQ := (q.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let start := mapConfig leftPC (wideRepeatCellStart e i b t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤wideCellDebit C ws.length w posP a.val p.val i.val+1+
        (2*(4*(C*ws.length)+3)+1+
          wideCellDebit C ws.length w posQ a.val q.val (posP+w+1)) ∧
      BoundedTrace (widePairCell e) x cap start as ∧
      FirstExit (widePairCell e) x widePairExit start as
        (mapConfig rightPC (mapConfig rightPC (wideRepeatCellEnd e j b u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column (e 14) out)=(d p a).val ∧ value (column (e 8) out)=(d q a).val ∧
      column (e 15) out=column (e 15) ws ∧
      (∀ r : Fin C,r∉Set.range e → column r out=column r ws) ∧
      (∀ r : Fin CellWorkSize,9≤r.val → r≠10 → r≠14 → column (e r) out=column (e r) ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧ u b=marker ∧ u cap=marker ∧ j.val=posQ+w+1 := by
  obtain ⟨as,t₁,u₁,j₁,hA₁,hS₁,hE₁,hRows₁,hL₁,hV₁,hKeep₁,hOutside₁,hZero₁,hStride₁,hLeft₁,hRight₁,hJ₁⟩ :=
    wide_repeat_prefix_first e h d x table p a i b t ws hWpos hZ hA hP hW hOne hStride hFit hCap hl hw hr
  have hRight₁' : t₁ (b+1+C*u₁.length)=marker := by rw [hL₁]; exact hRight₁
  let middle := runCopies (wideStorePlan e) u₁
  obtain ⟨bs,t₂,hA₂,hS₂,hE₂,hRows₂,hOut₂⟩ :=
    copy_plan_first (e 0) (wideStorePlan e) x j₁ b t₁ u₁ hLeft₁ hRows₁ hRight₁'
  have hL₂ : middle.length=u₁.length := runCopies_length (wideStorePlan e) u₁
  have hLen : middle.length=ws.length := hL₂.trans hL₁
  have hLeft₂ := (hOut₂ b (.inl le_rfl)).trans hLeft₁
  have hRight₂ : t₂ (b+1+C*middle.length)=marker := by
    rw [hL₂,hOut₂ _ (.inr (by omega))]
    exact hRight₁'
  have hCopy (r s : Fin CellWorkSize) (h : copyOrigin pairStorePlan r=s) :
      column (e r) middle=column (e s) u₁ := by
    rw [show middle=runCopies (mapCopyPlan e pairStorePlan) u₁ from rfl,runCopies_column,copy_origin_map,h]
  have hMid (r s : Fin CellWorkSize) (h : copyOrigin pairStorePlan r=s) :
      value (column (e r) middle)=value (column (e s) u₁) := congrArg value (hCopy r s h)
  have hValue₂ (r s : Fin CellWorkSize) (h : copyOrigin pairStorePlan r=s) (hs : 9≤s.val) :
      value (column (e r) middle)=value (column (e s) ws) :=
    (hMid r s h).trans (congrArg value (hKeep₁ s hs))
  obtain ⟨cs,u,out,j,hA₃,hS₃,hE₃,hRows₃,hL₃,hV₃,hKeep₃,hOutside₃,hZero₃,hStride₃,hLeftOut,hRightOut,hJ⟩ :=
    wide_repeat_prefix_first e h d x table q a j₁ b t₂ middle hWpos
      ((hMid 0 0 (by decide)).trans ((congrArg value hZero₁).trans hZ))
      ((hValue₂ 9 9 (by decide) (by decide)).trans hA)
      ((hValue₂ 10 13 (by decide) (by decide)).trans hQ)
      ((hValue₂ 11 11 (by decide) (by decide)).trans hW)
      ((hValue₂ 12 12 (by decide) (by decide)).trans hOne)
      ((hMid 5 5 (by decide)).trans ((congrArg value hStride₁).trans hStride))
      (hLen.symm ▸ hFit) (hLen.symm ▸ hCap) hLeft₂ hRows₂ hRight₂
  rw [hL₁] at hA₂ hS₂
  rw [hLen,hJ₁] at hA₃
  rw [hLen] at hS₃ hRightOut
  let up₂ := fun (_ : Fin (3*Wide.size C)) => (wideRepeatCell e).initial
  have hUp₂ : resumeConfig up₂ (driveStart (widePairStore e) 2 j₁ (b+1) t₂)=wideRepeatCellStart e j₁ b t₂ := rfl
  obtain ⟨hTail,_⟩ := hE₂.chain_bounded (drive (widePairStore e)) (wideRepeatCell e) (nodeExit (copyPlanExit (wideStorePlan e)))
    up₂ x (0 : Fin 1) hS₂ (hUp₂.symm ▸ hS₃)
  have hTailE := linked_first_exit (drive (widePairStore e)) (wideRepeatCell e) (nodeExit (copyPlanExit (wideStorePlan e)))
    wideRepeatCellExit up₂ x (0 : Fin 1) hE₂ (hUp₂.symm ▸ hE₃)
  let up₁ := fun (_ : Fin (WideRepeatCellSize C)) => (widePairTail e).initial
  have hUp₁ : resumeConfig up₁ (wideRepeatCellEnd e j₁ b t₁)=
      mapConfig leftPC (driveStart (widePairStore e) 0 j₁ (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hE₁.chain_bounded (wideRepeatCell e) (widePairTail e) wideRepeatCellExit up₁
    x (0 : Fin 1) hS₁ (hUp₁.symm ▸ hTail)
  have hAllE := linked_first_exit (wideRepeatCell e) (widePairTail e) wideRepeatCellExit (secondExit wideRepeatCellExit)
    up₁ x (0 : Fin 1) hE₁ (hUp₁.symm ▸ hTailE)
  have hFirstValue : value (column (e 14) out)=(d p a).val :=
    ((congrArg value (hKeep₃ 14 (by decide))).trans (hMid 14 8 (by decide))).trans hV₁
  have hProtect := (hKeep₃ 15 (by decide)).trans ((hCopy 15 15 (by decide)).trans (hKeep₁ 15 (by decide)))
  have hProtectOutside (r : Fin C) (hr : r∉Set.range e) : column r out=column r ws := by
    have hMid : column r middle=column r u₁ := by
      apply runCopies_protect
      intro t ht
      change t∈pairStorePlan.map (fun q => (e q.1,e q.2)) at ht
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
      exact fun he => hr ⟨q.2,he.symm⟩
    exact (hOutside₃ r hr).trans (hMid.trans (hOutside₁ r hr))
  have hMiddleKeep (r : Fin CellWorkSize) (h₁ : r≠10) (h₂ : r≠14) :
      column (e r) middle=column (e r) u₁ := by
    apply runCopies_protect
    intro row hrow
    change row∈pairStorePlan.map (fun p => (e p.1,e p.2)) at hrow
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hrow
    simp [pairStorePlan] at hp
    rcases hp with rfl|rfl
    · exact fun he => h₂ (e.injective he)
    · exact fun he => h₁ (e.injective he)
  have hCaller (r : Fin CellWorkSize) (hr : 9≤r.val) (h₁ : r≠10) (h₂ : r≠14) :
      column (e r) out=column (e r) ws :=
    (hKeep₃ r hr).trans ((hMiddleKeep r h₁ h₂).trans (hKeep₁ r hr))
  have hZeroOut := hZero₃.trans ((hMiddleKeep 0 (by decide) (by decide)).trans hZero₁)
  have hStrideOut := hStride₃.trans ((hMiddleKeep 5 (by decide) (by decide)).trans hStride₁)
  refine ⟨as++0::(bs++0::cs),u,out,j,?_,hAll,hAllE,hRows₃,hL₃.trans hLen,hFirstValue,hV₃,hProtect,hProtectOutside,hCaller,hZeroOut,hStrideOut,hLeftOut,hRightOut,hJ⟩
  simp only [List.length_append,List.length_cons,wideCellDebit]
  change bs.length≤2*(4*(C*ws.length)+3) at hA₂
  omega

theorem wide_pair_step_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p q : Fin n) (a : Fin m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let posP := (p.val*m+a.val)*w
    let posQ := (q.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let start := mapConfig leftPC (wideRepeatCellStart e i b t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (n*(m*w)+2)),
      as.length≤wideCellDebit C ws.length w posP a.val p.val i.val+1+
        (2*(4*(C*ws.length)+3)+1+
          wideCellDebit C ws.length w posQ a.val q.val (posP+w+1)) ∧
      BoundedTrace (widePairCell e) (raw h d) cap start as ∧
      FirstExit (widePairCell e) (raw h d) widePairExit start as
        (mapConfig rightPC (mapConfig rightPC (wideRepeatCellEnd e j b u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column (e 14) out)=(d p a).val ∧ value (column (e 8) out)=(d q a).val ∧
      column (e 15) out=column (e 15) ws ∧
      (∀ r : Fin C,r∉Set.range e → column r out=column r ws) ∧
      (∀ r : Fin CellWorkSize,9≤r.val → r≠10 → r≠14 → column (e r) out=column (e r) ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧ u b=marker ∧ u cap=marker ∧ j.val=posQ+w+1 := by
  exact wide_pair_prefix_first e h d (raw h d) (raw_dense_prefix h d) p q a i b t ws hWpos hZ hA hP hW hOne hQ hStride hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
