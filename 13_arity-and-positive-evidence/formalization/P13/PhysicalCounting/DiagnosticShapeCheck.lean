import P13.PhysicalCounting.DiagnosticSumPlan

/-! The footer's length check as actual fixed tape code:
    N = n*(m*w) + n + m + w + 3.
The product is already in its dedicated column. Only the
new arithmetic total register is written; the final comparison
returns a bit rather than assuming the numeric shape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

theorem counter_value_unique {u v : List Bool} (hLen : u.length=v.length)
    (h : value u=value v) : u=v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hLen.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hLen
    | cons b v =>
      have ha : a=b := by
        cases a <;> cases b <;> simp [value] at h ⊢ <;> omega
      subst b
      have ht : value u=value v := by
        change (if a then 1 else 0)+2*value u=(if a then 1 else 0)+2*value v at h
        omega
      exact congrArg (List.cons a) (ih (Nat.succ.inj hLen) ht)

private theorem compare_value_same {C : ℕ} (src dst : Fin C) (ws : List (Row C)) :
    (evaluate .compare src dst false ws).1=false ↔ value (column src ws)=value (column dst ws) := by
  rw [compare_flag]
  have hLen : (column src ws).length=(column dst ws).length := by simp [column]
  constructor
  · exact fun h => congrArg value h.2
  · exact fun h => ⟨rfl,counter_value_unique hLen h⟩

private theorem compare_does_not_write {C : ℕ} (src dst : Fin C) (f : Bool) (ws : List (Row C)) :
    (evaluate .compare src dst f ws).2=ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    have he : writeCol dst (w dst) w=w := by funext k; by_cases hk : k=dst <;> simp [writeCol,hk]
    simp [evaluate,Register.cell,ih,he]

abbrev totalCol : Fin 128 := 74
def shapeCopies : List (Fin 128×Fin 128) := [(payloadLenCol,totalCol)]
def shapeTerms : List (Fin 128×Bool) := [(initN,false),(initM,false),(initW,false),
  (initZero,true),(initZero,true),(initZero,true)]

def shapeArm := link (fixedAdvance 1) (drive (copyPlan initZero shapeCopies))
  advanceExit (fun _ => (drive (copyPlan initZero shapeCopies)).initial)
def shapeSum := link shapeArm (drive (sumPlan totalCol shapeTerms))
  (secondExit (nodeExit (copyPlanExit shapeCopies))) (fun _ => (drive (sumPlan totalCol shapeTerms)).initial)
def shapeCheck := link shapeSum (Wide.program (c:=1) .compare (0 : Fin 128) totalCol false)
  (secondExit (nodeExit (sumPlanExit shapeTerms)))
    (fun _ => (Wide.program (c:=1) .compare (0 : Fin 128) totalCol false).initial)

def shapeExit : Fin (((2+(shapeCopies.length+1)*Wide.size 128)+(shapeTerms.length+1)*Wide.size 128)+Wide.size 128)→Bool :=
  secondExit (Wide.exit (C:=128))

set_option maxHeartbeats 1000000 in
theorem shape_check_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker) (hRows : Rows t (b+1) ws)
    (hr : t (b+1+128*ws.length)=marker) (hZ : value (column initZero ws)=0)
    (hFit : value (column payloadLenCol ws)+
      (value (column initN ws)+value (column initM ws)+value (column initW ws)+3)<2^ws.length) :
    let total := value (column payloadLenCol ws)+
      (value (column initN ws)+value (column initM ws)+value (column initW ws)+3)
    let top := b+1+128*ws.length
    ∃ (bad : Bool) (u : ℕ→Symbol) (out : List (Row 128)) (as : List (Fin 1)),
      (bad=false ↔ value (column 0 ws)=total) ∧ value (column totalCol out)=total ∧
      FirstExit shapeCheck x shapeExit (bankAt shapeCheck.initial i b t) as
        (mapConfig rightPC (Wide.active (Wide.done bad) i b u)) ∧
      BoundedTrace shapeCheck x top (bankAt shapeCheck.initial i b t) as ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u top=marker ∧
      (∀ c,c≠totalCol→column c out=column c ws) := by
  let top := b+1+128*ws.length
  let D := copyPlan initZero shapeCopies
  let E := sumPlan totalCol shapeTerms
  let P := Wide.program (c:=1) .compare (0 : Fin 128) totalCol false
  let f := fun (_ : Fin 2) => (drive D).initial
  let g := fun (_ : Fin (2+(shapeCopies.length+1)*Wide.size 128)) => (drive E).initial
  let k := fun (_ : Fin ((2+(shapeCopies.length+1)*Wide.size 128)+(shapeTerms.length+1)*Wide.size 128)) =>
    P.initial
  let ys := runCopies shapeCopies ws
  let zs := runSums totalCol shapeTerms ys
  have hY : ys.length=ws.length := runCopies_length ..
  have hS : zs.length=ws.length := (sum_plan_length ..).trans hY
  have hProt₁ (c : Fin 128) (hc : c≠totalCol) : column c ys=column c ws :=
    runCopies_protect shapeCopies ws c (by
      intro ab h
      have he : ab=(payloadLenCol,totalCol) := by simpa [shapeCopies] using h
      simpa only [he] using hc)
  have hPVal : value (column totalCol ys)=value (column payloadLenCol ws) := by
    rw [show column totalCol ys=column (copyOrigin shapeCopies totalCol) ws from runCopies_column ..]
    rfl
  have hShape : sumCharge shapeTerms ys=
      value (column initN ws)+value (column initM ws)+value (column initW ws)+3 := by
    unfold sumCharge
    simp only [shapeTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Register.bit,
      Bool.false_eq_true,if_false,if_true,Nat.add_zero]
    rw [hProt₁ initN (by decide),hProt₁ initM (by decide),hProt₁ initW (by decide),hProt₁ initZero (by decide),hZ]
    omega
  have hTerms (p : Fin 128×Bool) (hp : p∈shapeTerms) : p.1≠totalCol := by
    simp only [shapeTerms,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with hp|hp|hp|hp|hp|hp <;> subst p <;> decide
  have hTotal := exact_sum_value totalCol shapeTerms ys hTerms (by rwa [hPVal,hShape,hY])
  rw [hPVal,hShape] at hTotal
  have hProt (c : Fin 128) (hc : c≠totalCol) : column c zs=column c ws :=
    (sum_preserves_column totalCol c hc shapeTerms ys).trans (hProt₁ c hc)
  obtain ⟨hGo,hGoB⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  obtain ⟨as,u,_,hCB,hCE,hCopy,hCFrame⟩ := copy_plan_first initZero shapeCopies x i b t ws hl hRows hr
  have hConf : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=driveStart D 0 i (b+1) t := rfl
  have hCopied := linked_first_exit (fixedAdvance 1) (drive D) advanceExit (nodeExit (copyPlanExit shapeCopies))
    f x (0 : Fin 1) hGo (hConf.symm ▸ hCE)
  obtain ⟨hCopiedB,_⟩ := hGo.chain_bounded (fixedAdvance 1) (drive D) advanceExit f x (0 : Fin 1)
    (hGoB.mono (Nat.le_add_right ..)) (hConf.symm ▸ hCB)
  have hL' : u b=marker := (hCFrame b (.inl le_rfl)).trans hl
  have hLast' : u (b+1+128*ys.length)=marker := by
    rw [hY]
    exact (hCFrame top (.inr (by dsimp [top]; omega))).trans hr
  obtain ⟨bs,v,_,hSB,hSE,hD,hFrame⟩ := sum_plan_first totalCol shapeTerms x i b u ys hL' hCopy hLast'
  rw [hY] at hSB hFrame
  have hEntry : resumeConfig g (mapConfig rightPC (driveStart D (Fin.last shapeCopies.length) i (b+1) u))=
      driveStart E 0 i (b+1) u := rfl
  have hSum := linked_first_exit shapeArm (drive E) (secondExit (nodeExit (copyPlanExit shapeCopies)))
    (nodeExit (sumPlanExit shapeTerms)) g x (0 : Fin 1) hCopied (hEntry.symm ▸ hSE)
  obtain ⟨hSumB,_⟩ := hCopied.chain_bounded shapeArm (drive E) (secondExit (nodeExit (copyPlanExit shapeCopies)))
    g x (0 : Fin 1) hCopiedB (hEntry.symm ▸ hSB)
  have hL'' : v b=marker := (hFrame b (.inl le_rfl)).trans hL'
  have hLast'' : v (b+1+128*zs.length)=marker := by
    rw [hS]
    have hOld : u top=marker := by dsimp [top]; rwa [hY] at hLast'
    exact (hFrame top (.inr (by dsimp [top]; omega))).trans hOld
  obtain ⟨cs,out,_,hE,hB,hRows',hFrame'⟩ :=
    bank_first_exit .compare (0 : Fin 128) totalCol false (0 : Fin 1) x i b v zs hL'' hD hLast''
  let bad := (evaluate .compare (0 : Fin 128) totalCol false zs).1
  change FirstExit P x (Wide.exit (C:=128)) (Wide.active (Wide.ready 0 false) i (b+1) v)
    cs (Wide.active (Wide.done bad) i b out) at hE
  have hConf' : resumeConfig k
      (mapConfig rightPC (driveStart E (Fin.last shapeTerms.length) i (b+1) v))=
      Wide.active (Wide.ready 0 false) i (b+1) v := rfl
  rw [hS] at hB hFrame'
  have hAll := linked_first_exit shapeSum P (secondExit (nodeExit (sumPlanExit shapeTerms)))
    (Wide.exit (C:=128)) k x (0 : Fin 1) hSum (hConf'.symm ▸ hE)
  obtain ⟨hAllB,_⟩ := hSum.chain_bounded shapeSum P (secondExit (nodeExit (sumPlanExit shapeTerms)))
    k x (0 : Fin 1) hSumB (hConf'.symm ▸ hB)
  have hLast : v top=marker := by dsimp [top]; rwa [hS] at hLast''
  have hFlag := compare_value_same (0 : Fin 128) totalCol zs
  rw [hProt 0 (by decide),hTotal] at hFlag
  rw [compare_does_not_write] at hRows'
  exact ⟨bad,out,zs,((List.replicate 1 0++0::as)++0::bs)++0::cs,hFlag,hTotal,hAll,hAllB,
    hRows',hS,(hFrame' b (.inl le_rfl)).trans hL'',(hFrame' top (.inr (by dsimp [top]; omega))).trans hLast,hProt⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
