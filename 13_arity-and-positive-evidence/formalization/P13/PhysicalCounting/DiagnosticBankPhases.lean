import P13.PhysicalCounting.DiagnosticBlankShape
import P13.PhysicalCounting.CountingFixedPrepared

/-! Aligned phases of the blank-start initializer. The phase interface
names both physical heads, both bank markers, every numerical column,
and the full prefix-space bound. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

structure BankPhase where
  controls : ℕ
  source : Source controls 1
  exit : Fin controls → Bool

def BankPhase.thenDo (A B : BankPhase) : BankPhase where
  controls := A.controls+B.controls
  source := link A.source B.source A.exit (fun _ => B.source.initial)
  exit := secondExit B.exit

def BankPhase.Realizes (A : BankPhase) (P : ℕ → BankNumbers → Prop) (F : BankNumbers → BankNumbers) : Prop :=
  ∀ {N : ℕ} (x : Fin N → Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ → Symbol) (ws : List (Row 128)),
    t b=marker → Rows t (b+1) ws → t (b+1+128*ws.length)=marker → P ws.length (bankNumbers ws) →
    ∃ (u : ℕ → Symbol) (out : List (Row 128)) (as : List (Fin 1)) (p : Fin A.controls),
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out=F (bankNumbers ws) ∧
      FirstExit A.source x A.exit (bankAt A.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace A.source x (b+1+128*ws.length) (bankAt A.source.initial i b t) as

theorem BankPhase.Realizes.thenDo {A B : BankPhase} {P Q : ℕ → BankNumbers → Prop}
    {F G : BankNumbers → BankNumbers} (hA : A.Realizes P F) (hB : B.Realizes Q G) :
    (A.thenDo B).Realizes (fun w v => P w v ∧ Q w (F v)) (G ∘ F) := by
  intro N x i b t ws hl hr ht h
  rcases h with ⟨hP,hQ⟩
  obtain ⟨u,ys,as,p,hRows,hY,hL,hR,hNums,hExit,hTrace⟩ := hA x i b t ws hl hr ht hP
  have hTop : u (b+1+128*ys.length)=marker := by rwa [hY]
  have hNext : Q ys.length (bankNumbers ys) := by rwa [hY,hNums]
  obtain ⟨v,zs,bs,q,hRows',hZ,hL',hR',hNums',hExit',hTrace'⟩ := hB x i b u ys hL hRows hTop hNext
  rw [hY] at hR' hTrace'
  let f : Fin A.controls → Fin B.controls := fun _ => B.source.initial
  have hEntry : resumeConfig f (bankAt p i b u)=bankAt B.source.initial i b u := rfl
  have hE := linked_first_exit A.source B.source A.exit B.exit f x (0 : Fin 1) hExit (hEntry.symm ▸ hExit')
  obtain ⟨hT,_⟩ := hExit.chain_bounded A.source B.source A.exit f x (0 : Fin 1) hTrace (hEntry.symm ▸ hTrace')
  refine ⟨v,zs,as++0::bs,rightPC q,hRows',hZ.trans hY,hL',hR',?_,hE,hT⟩
  rw [hNums',hNums]
  rfl

def copyPhase (src dst : Fin 128) : BankPhase :=
  ⟨_,eraseColumn src dst,secondExit (Wide.exit (C:=128))⟩

def copyNumbers (src dst : Fin 128) (v : BankNumbers) := Function.update v dst (v src)

theorem copy_phase (src dst : Fin 128) : (copyPhase src dst).Realizes (fun _ _ => True) (copyNumbers src dst) := by
  intro N x i b t ws hl hr ht _
  obtain ⟨u,zs,as,_,hE,hB,hRows,hLen,hL,hR,hDest,hKeep⟩ := copy_aligned_first src dst x i b t ws hl hr ht
  refine ⟨u,zs,as,_,hRows,hLen,hL,hR,?_,hE,hB⟩
  funext k
  by_cases hk : k=dst
  · subst k; simpa [bankNumbers,copyNumbers] using congrArg value hDest
  · simpa [copyNumbers,bankNumbers,hk] using congrArg value (hKeep k hk)

def offsetPhase (mode : Register.Mode) (dst : Fin 128) : BankPhase :=
  ⟨_,link (fixedAdvance 1) (Wide.program (c:=1) mode initZero dst true) advanceExit
      (fun _ => (Wide.program (c:=1) mode initZero dst true).initial), secondExit (Wide.exit (C:=128))⟩

private theorem offset_phase_of (mode : Register.Mode) (dst : Fin 128)
    (P : ℕ → BankNumbers → Prop) (F : ℕ → ℕ)
    (hVal : ∀ ws : List (Row 128), P ws.length (bankNumbers ws) →
      value (column dst (evaluate mode initZero dst true ws).2)=F (bankNumbers ws dst)) :
    (offsetPhase mode dst).Realizes P (fun v => Function.update v dst (F (v dst))) := by
  intro N x i b t ws hl hr ht hp
  let M := Wide.program (c:=1) mode initZero dst true
  let f : Fin 2 → Fin (Wide.size 128) := fun _ => M.initial
  obtain ⟨as,u,_,hE,hB,hRows,hKeep⟩ := bank_first_exit mode initZero dst true (0 : Fin 1) x i b t ws hl hr ht
  obtain ⟨hGo,hGoB⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  have hResume : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=
      Wide.active (Wide.ready initZero true) i (b+1) t := rfl
  have hAll := linked_first_exit (fixedAdvance 1) M advanceExit (Wide.exit (C:=128)) f x
    (0 : Fin 1) hGo (hResume.symm ▸ hE)
  obtain ⟨hT,_⟩ := hGo.chain_bounded (fixedAdvance 1) M advanceExit f x (0 : Fin 1)
    (hGoB.mono (Nat.le_add_right ..)) (hResume.symm ▸ hB)
  refine ⟨u,_,_,_,hRows,eval_length ..,(hKeep b (.inl le_rfl)).trans hl,
    (hKeep _ (.inr (by omega))).trans ht,?_,hAll,hT⟩
  funext k
  by_cases hk : k=dst
  · subst k; simpa [bankNumbers] using hVal ws hp
  · simp [bankNumbers,hk,other_column mode initZero dst k true ws hk]

theorem increment_phase (dst : Fin 128) :
    (offsetPhase .add dst).Realizes (fun W v => v initZero=0 ∧ v dst+1<2^W)
      (fun v => Function.update v dst (v dst+1)) :=
  offset_phase_of .add dst (fun W v => v initZero=0 ∧ v dst+1<2^W) (·+1) (fun ws h => (survey_increase_exact initZero dst ws h.1 h.2).2)

theorem decrement_phase (dst : Fin 128) :
    (offsetPhase .subtract dst).Realizes (fun _ v => v initZero=0 ∧ 0<v dst)
      (fun v => Function.update v dst (v dst-1)) := by
  apply offset_phase_of .subtract dst (fun _ v => v initZero=0 ∧ 0<v dst) (·-1)
  intro ws h
  have he := (survey_decrease_exact initZero dst ws h.1 h.2).2
  change value (column dst (evaluate .subtract initZero dst true ws).2)+1=bankNumbers ws dst at he
  omega

def productPhase (a m dst : Fin 128) : BankPhase :=
  ⟨_,stagedProduct initZero productScratch a m dst,stagedProductExit 128⟩

def cleanProduct (a m dst : Fin 128) : BankPhase :=
  (productPhase a m dst).thenDo (copyPhase initZero productScratch)

def productNumbers (a m dst : Fin 128) (v : BankNumbers) :=
  Function.update (Function.update v dst (v dst+v a*v m)) productScratch 0

theorem clean_product_phase (a m dst : Fin 128)
    (hzd : initZero≠dst) (hsd : productScratch≠dst) (hms : m≠productScratch) (hmd : m≠dst) :
    (cleanProduct a m dst).Realizes (fun W v => v initZero=0 ∧ v dst+v a*v m<2^W)
      (productNumbers a m dst) := by
  intro N x i b t ws hl hr ht hp
  obtain ⟨u,ys,as,hE,hB,hRows,hY,hL,hR,hValue,hKeep⟩ :=
    staged_product_first initZero productScratch a m dst (by decide) hzd hsd hms hmd x i b t ws hl hr ht hp.1 hp.2
  obtain ⟨v,zs,bs,q,hRows',hZ,hL',hR',hNums,hE',hT'⟩ :=
    copy_phase initZero productScratch x i b u ys hL hRows (by rwa [hY]) trivial
  let A := productPhase a m dst
  let B := copyPhase initZero productScratch
  let f : Fin A.controls → Fin B.controls := fun _ => B.source.initial
  have hRes : resumeConfig f (mapConfig rightPC (mapConfig rightPC (bankAt 1 i b u))) =
      bankAt B.source.initial i b u := rfl
  rw [hY] at hR' hT'
  have hTotal := linked_first_exit A.source B.source A.exit B.exit f x (0 : Fin 1) hE (hRes.symm ▸ hE')
  obtain ⟨hT,_⟩ := hE.chain_bounded A.source B.source A.exit f x (0 : Fin 1) hB (hRes.symm ▸ hT')
  refine ⟨v,zs,as++0::bs,rightPC q,hRows',hZ.trans hY,hL',hR',?_,hTotal,hT⟩
  rw [hNums]
  funext k
  by_cases hk : k=productScratch
  · subst k
    simpa [copyNumbers,productNumbers,bankNumbers,hKeep initZero hzd (by decide)] using hp.1
  by_cases hd : k=dst
  · subst k
    simpa [copyNumbers,productNumbers,bankNumbers,hsd.symm] using hValue
  · simp [copyNumbers,productNumbers,bankNumbers,hk,hd,hKeep k hd hk]

theorem diagnostic_vertex_number (n m : ℕ) (hn : 0<n) :
    vertexWidth n m (n^2-1)=3*n^7*m^2+2 := by
  have hi : 1≤n^2 := Nat.succ_le_of_lt (Nat.pow_pos hn)
  unfold vertexWidth ticketWidth
  rw [Nat.sub_add_cancel hi]
  ring

end P13.Diagnostics.Indexed.PhysicalAdapter
