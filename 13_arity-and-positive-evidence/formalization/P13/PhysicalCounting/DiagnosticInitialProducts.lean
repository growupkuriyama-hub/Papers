import P13.PhysicalCounting.DiagnosticAlignedProduct

/-! Stage the first fixed arithmetic constant of the prepared
diagnostic layout, its row stride m*w. The original dimension
registers are strictly read-only throughout the computation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

private theorem copy_flag {C : ℕ} (src dst : Fin C) (ws : List (Row C)) :
    (evaluate .copy src dst false ws).1=false := by
  induction ws with
  | nil => rfl
  | cons a ws ih => exact ih

theorem copy_aligned_first {C N : ℕ} (src dst : Fin C) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hL : t b=marker)
    (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let P := eraseColumn src dst
    let top := b+1+C*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)),
      as.length≤4*(C*ws.length)+4 ∧
      FirstExit P x (secondExit (Wide.exit (C:=C))) (bankAt P.initial i b t) as
        (mapConfig rightPC (Wide.active (Wide.done false) i b u)) ∧
      BoundedTrace P x top (bankAt P.initial i b t) as ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u top=marker ∧
      column dst zs=column src ws ∧ (∀ c,c≠dst→column c zs=column c ws) := by
  let W := Wide.program (c:=1) .copy src dst false
  let f := fun (_ : Fin 2) => W.initial
  let top := b+1+C*ws.length
  obtain ⟨as,u,hT,hE,hB,hNew,hFrame⟩ := bank_first_exit .copy src dst false (0 : Fin 1) x i b t ws hL hRows hR
  rw [copy_flag] at hE
  obtain ⟨hMove,hMoveB⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  have hResume : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=
      Wide.active (Wide.ready src false) i (b+1) t := rfl
  have hExit := linked_first_exit (fixedAdvance 1) W advanceExit (Wide.exit (C:=C)) f x
    (0 : Fin 1) hMove (hResume.symm ▸ hE)
  obtain ⟨hSpace,_⟩ := hMove.chain_bounded (fixedAdvance 1) W advanceExit f x (0 : Fin 1)
    (hMoveB.mono (Nat.le_add_right ..)) (hResume.symm ▸ hB)
  refine ⟨u,_,_,?_,hExit,hSpace,hNew,eval_length ..,(hFrame b (.inl le_rfl)).trans hL,
    (hFrame top (.inr (by dsimp [top]; omega))).trans hR,copy_destination ..,?_⟩
  · simp only [List.length_append,List.length_replicate,List.length_cons]
    omega
  · exact fun c hc => other_column .copy src dst c false ws hc

def stagedProduct {C : ℕ} (zero scratch a b out : Fin C) :=
  link (eraseColumn a scratch) (alignedProduct zero scratch b out)
    (secondExit (Wide.exit (C:=C))) (fun _ => (alignedProduct zero scratch b out).initial)

def stagedProductExit (C : ℕ) : Fin ((2+Wide.size C)+((2+3*Wide.size C)+2))→Bool :=
  secondExit (alignedProductExit C)

theorem staged_product_first {C N : ℕ} (zero scratch a add dst : Fin C)
    (hzs : zero≠scratch) (hzd : zero≠dst) (hsd : scratch≠dst) (has : add≠scratch) (had : add≠dst)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    (hZ : value (column zero ws)=0)
    (hFit : value (column dst ws)+value (column a ws)*value (column add ws)<2^ws.length) :
    let M := stagedProduct zero scratch a add dst
    let top := b+1+C*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)),
      FirstExit M x (stagedProductExit C) (bankAt M.initial i b t) as
        (mapConfig rightPC (mapConfig rightPC (bankAt 1 i b u))) ∧
      BoundedTrace M x top (bankAt M.initial i b t) as ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u top=marker ∧
      value (column dst zs)=value (column dst ws)+value (column a ws)*value (column add ws) ∧
      (∀ c,c≠dst→c≠scratch→column c zs=column c ws) := by
  let A := eraseColumn a scratch
  let P := alignedProduct zero scratch add dst
  let f := fun (_ : Fin (2+Wide.size C)) => P.initial
  obtain ⟨s,ys,as,_,hE,hB,hData,hY,hLab,hLast,hCopy,hProt⟩ :=
    copy_aligned_first a scratch x i b t ws hl hRows hr
  have hFit' : value (column dst ys)+value (column scratch ys)*value (column add ys)<2^ys.length := by
    rwa [hCopy,hProt dst hsd.symm,hProt add has,hY]
  have hz : value (column zero ys)=0 := (congrArg value (hProt zero hzs)).trans hZ
  obtain ⟨u,zs,bs,_,hPE,hPB,hC,hLen,hL',hR',hVal,hKeep⟩ :=
    aligned_product_first zero scratch add dst x i b s ys hzs hzd hsd has had hz hFit' hLab hData (by rwa [hY])
  have hResume : resumeConfig f (mapConfig rightPC (Wide.active (Wide.done false) i b s))=
      bankAt P.initial i b s := rfl
  rw [hY] at hPB hR'
  have hAll := linked_first_exit A P (secondExit (Wide.exit (C:=C))) (alignedProductExit C) f x
    (0 : Fin 1) hE (hResume.symm ▸ hPE)
  obtain ⟨hAllB,_⟩ := hE.chain_bounded A P (secondExit (Wide.exit (C:=C))) f x (0 : Fin 1)
    hB (hResume.symm ▸ hPB)
  refine ⟨u,zs,as++0::bs,hAll,hAllB,hC,hLen.trans hY,hL',hR',?_,?_⟩
  · rw [hVal,hCopy,hProt dst hsd.symm,hProt add has]
  · exact fun c ha ht => (hKeep c ht ha).trans (hProt c ht)

abbrev strideCol : Fin 128 := 51
abbrev productScratch : Fin 128 := 72
abbrev payloadLenCol : Fin 128 := 73

def strideProgram := stagedProduct initZero productScratch initM initW strideCol
def payloadProduct := stagedProduct initZero productScratch initN strideCol payloadLenCol

def footerProducts := link strideProgram payloadProduct (stagedProductExit 128)
  (fun _ => payloadProduct.initial)

def footerProductsExit :
    Fin (((2+Wide.size 128)+((2+3*Wide.size 128)+2))+((2+Wide.size 128)+((2+3*Wide.size 128)+2)))→Bool :=
  secondExit (stagedProductExit 128)

theorem footer_products_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker) (hRows : Rows t (b+1) ws)
    (hr : t (b+1+128*ws.length)=marker)
    (hZ : value (column initZero ws)=0) (hS : value (column strideCol ws)=0)
    (hP : value (column payloadLenCol ws)=0)
    (fitS : value (column initM ws)*value (column initW ws)<2^ws.length)
    (fitP : value (column initN ws)*(value (column initM ws)*value (column initW ws))<2^ws.length) :
    let top := b+1+128*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)),
      FirstExit footerProducts x footerProductsExit (bankAt footerProducts.initial i b t) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (bankAt 1 i b u)))) ∧
      BoundedTrace footerProducts x top (bankAt footerProducts.initial i b t) as ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u top=marker ∧
      value (column strideCol zs)=value (column initM ws)*value (column initW ws) ∧
      value (column payloadLenCol zs)=value (column initN ws)*(value (column initM ws)*value (column initW ws)) ∧
      (∀ c,c≠strideCol→c≠payloadLenCol→c≠productScratch→column c zs=column c ws) := by
  obtain ⟨s,ys,as,hE,hB,hR,hY,hL,hLast,hs,hKeep⟩ := staged_product_first
    initZero productScratch initM initW strideCol (by decide) (by decide) (by decide) (by decide) (by decide)
    x i b t ws hl hRows hr hZ (by rwa [hS,Nat.zero_add])
  rw [hS,Nat.zero_add] at hs
  have hz : value (column initZero ys)=0 := (congrArg value (hKeep _ (by decide) (by decide))).trans hZ
  have hPs : value (column payloadLenCol ys)=0 :=
    (congrArg value (hKeep _ (by decide) (by decide))).trans hP
  have hn : column initN ys=column initN ws := hKeep _ (by decide) (by decide)
  obtain ⟨u,zs,bs,hPExit,hPBS,hData,hLen,hL',hR',hp,hKeep'⟩ := staged_product_first
    initZero productScratch initN strideCol payloadLenCol (by decide) (by decide) (by decide) (by decide) (by decide)
    x i b s ys hL hR (by rwa [hY]) hz (by rwa [hY,hPs,Nat.zero_add,hn,hs])
  rw [hY] at hPBS hR'
  let f := fun (_ : Fin ((2+Wide.size 128)+((2+3*Wide.size 128)+2))) => payloadProduct.initial
  have hEntry : resumeConfig f (mapConfig rightPC (mapConfig rightPC (bankAt 1 i b s)))=
      bankAt payloadProduct.initial i b s := rfl
  have hTotal := linked_first_exit strideProgram payloadProduct (stagedProductExit 128)
    (stagedProductExit 128) f x (0 : Fin 1) hE (hEntry.symm ▸ hPExit)
  obtain ⟨hTotalB,_⟩ := hE.chain_bounded strideProgram payloadProduct (stagedProductExit 128) f x
    (0 : Fin 1) hB (hEntry.symm ▸ hPBS)
  refine ⟨u,zs,as++0::bs,hTotal,hTotalB,hData,hLen.trans hY,hL',hR',?_,?_,?_⟩
  · rw [hKeep' strideCol (by decide) (by decide),hs]
  · rw [hp,hPs,Nat.zero_add,hn,hs]
  · exact fun c hs hp hm => (hKeep' c hp hm).trans (hKeep c hs hm)

end P13.Diagnostics.Indexed.PhysicalAdapter
