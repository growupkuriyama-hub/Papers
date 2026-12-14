import P13.PhysicalCopyPlan
import P13.PhysicalInitHandoff
import P13.PhysicalRankKind
import P13.PhysicalSerial

/-! Normalize an input-query return and store its Boolean in a
designated caller register. The query may leave the input head at
any position; this epilogue restores it to the left input end and
re-enters the work bank at the aligned caller position. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value rewindInput rewindConfig rewindExit)

def normalizeQueryHeads : Source (2+2) 1 :=
  link rewindInput (fixedAdvance 1) rewindExit (fun _ => 0)

def queryHeadsExit : Fin (2+2)→Bool := secondExit advanceExit

theorem query_heads_return {n cap : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (h : b+1≤cap) :
    let start := mapConfig leftPC (rewindConfig 0 i b t)
    ∃ as : List (Fin 1), as.length=i.val+3 ∧
      BoundedTrace normalizeQueryHeads x cap start as ∧
      FirstExit normalizeQueryHeads x queryHeadsExit start as
        (mapConfig rightPC (advanceAt (Fin.last 1) (n:=n) 0 (b+1) t)) := by
  have hE := Counter.rewind_first_exit x i b t
  have hS := rewind_bound x (rewindConfig 0 i b t) (show b≤cap by omega)
    (List.replicate (i.val+1) (0 : Fin 1))
  obtain ⟨hME,hMS⟩ := fixed_advance_replay x 0 b 1 t (0 : Fin 2) rfl
  have hR : resumeConfig (fun (_ : Fin 2) => (0 : Fin 2)) (rewindConfig 1 (n:=n) 0 b t)=
      advanceAt 0 (n:=n) 0 b t := rfl
  obtain ⟨ht,_⟩ := hE.chain_bounded rewindInput (fixedAdvance 1) rewindExit (fun _ => 0)
    x (0 : Fin 1) hS (hR.symm ▸ hMS.mono h)
  have he := linked_first_exit rewindInput (fixedAdvance 1) rewindExit advanceExit
    (fun _ => 0) x (0 : Fin 1) hE (hR.symm ▸ hME)
  exact ⟨List.replicate (i.val+1) 0++[0,0],by simp [Nat.add_assoc],ht,he⟩

abbrev PublishFlagSize (C : ℕ) := 4+2*Wide.size C

def publishFlag {C : ℕ} (source dst : Fin C) : Source (PublishFlagSize C) 1 :=
  let D := copyPlan source [(source,dst)]
  link normalizeQueryHeads (drive D) queryHeadsExit (fun _ => (drive D).initial)

def publishFlagExit {C : ℕ} : Fin (PublishFlagSize C)→Bool :=
  secondExit (nodeExit (C:=C) (fun (p : Fin 2) => p.val=1))

def publishFlagStart {C n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config (PublishFlagSize C) n :=
  mapConfig leftPC (mapConfig (leftPC (q:=2) (r:=2)) (rewindConfig 0 i b t))

theorem publish_flag_first {C n : ℕ} (source dst : Fin C) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := copyPlan source [(source,dst)]
    let cap := b+1+C*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)), as.length ≤ i.val+4+(4*(C*ws.length)+3) ∧
      BoundedTrace (publishFlag source dst) x cap (publishFlagStart i b t) as ∧
      FirstExit (publishFlag source dst) x publishFlagExit (publishFlagStart i b t) as
        (mapConfig rightPC (driveStart D (Fin.last 1) (n:=n) 0 (b+1) u)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      column dst out=column source ws ∧ (∀ k,k≠dst → column k out=column k ws) ∧
      u b=marker ∧ u cap=marker := by
  let D := copyPlan source [(source,dst)]
  let cap := b+1+C*ws.length
  obtain ⟨as,hA,hAS,hAE⟩ := query_heads_return x i b t (show b+1≤cap by dsimp [cap]; omega)
  obtain ⟨bs,u,hB,hBS,hBE,hOut,hFrame⟩ := copy_plan_first source [(source,dst)] x 0 b t ws hl hRows hr
  let f := fun (_ : Fin 4) => (drive D).initial
  have hMid : resumeConfig f (mapConfig rightPC (advanceAt (Fin.last 1) (n:=n) 0 (b+1) t)) =
      driveStart D 0 (n:=n) 0 (b+1) t := rfl
  obtain ⟨hS,_⟩ := hAE.chain_bounded normalizeQueryHeads (drive D) queryHeadsExit f x
    (0 : Fin 1) hAS (hMid.symm ▸ hBS)
  have hE := linked_first_exit normalizeQueryHeads (drive D) queryHeadsExit
    (nodeExit (copyPlanExit [(source,dst)])) f x (0 : Fin 1) hAE (hMid.symm ▸ hBE)
  refine ⟨as++0::bs,u,runCopies [(source,dst)] ws,?_,hS,hE,hOut,runCopies_length _ _,?_,?_,
    (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr⟩
  · rw [List.length_append,List.length_cons,hA]
    change bs.length≤1*(4*(C*ws.length)+3) at hB
    omega
  · rw [runCopies_column]
    simp [copyOrigin]
  · intro k hk
    rw [runCopies_column]
    simp [copyOrigin,hk]

def reportBool {C : ℕ} (zero one dst : Fin C) (f : Fin 2) : Source (PublishFlagSize C) 1 :=
  publishFlag (if finTwoEquiv f then one else zero) dst

def boolResume {q C : ℕ} (code : Fin q→Bool) (zero one dst : Fin C) (pc : Fin q) :
    Fin (2*PublishFlagSize C) :=
  let f := finTwoEquiv.symm (code pc)
  framePC f (reportBool zero one dst f).initial

def boolQueryCall {q C : ℕ} (M : Source q 1) (stop code : Fin q→Bool)
    (zero one dst : Fin C) : AlignedRoutine where
  control := q+2*PublishFlagSize C
  code := link M (frameSource (reportBool zero one dst) (0 : Fin 2)) stop (boolResume code zero one dst)
  stop := secondExit (frameExit (fun _ => publishFlagExit (C:=C)))

theorem AlignedRun.weaken_debit {n k K b cap : ℕ} {A : AlignedRoutine}
    {x : Fin n→Bool} {i : Fin (n+2)} {u v : ℕ→Symbol}
    (h : AlignedRun A x i b cap k u v) (hk : k≤K) : AlignedRun A x i b cap K u v := by
  obtain ⟨pc,as,hT,hS,hE⟩ := h.trace
  exact ⟨⟨pc,as,hT.trans hk,hS,hE⟩⟩

theorem bool_query_return_at {q C n : ℕ} (M : Source q 1) (stop code : Fin q→Bool)
    (zero one dst : Fin C) (x : Fin n→Bool) (b budget : ℕ) (t u : ℕ→Symbol)
    (ws : List (Row C)) (pc : Fin q) (i : Fin (n+2)) (as : List (Fin 1))
    (hTime : as.length≤budget)
    (hS : BoundedTrace M x (b+1+C*ws.length) (alignedAt M.initial 0 (b+1) t) as)
    (hE : FirstExit M x stop (alignedAt M.initial 0 (b+1) t) as (alignedAt pc i b u))
    (hZ : value (column zero ws)=0) (hO : value (column one ws)=1)
    (hl : u b=marker) (hRows : Rows u (b+1) ws) (hr : u (b+1+C*ws.length)=marker) :
    ∃ z out, AlignedRun (boolQueryCall M stop code zero one dst) x 0 (b+1) (b+1+C*ws.length)
      (budget+1+(i.val+4+(4*(C*ws.length)+3))) t z ∧ Rows z (b+1) out ∧ out.length=ws.length ∧
      value (column dst out)=(if code pc then 1 else 0) ∧
      (∀ k,k≠dst → column k out=column k ws) ∧ z b=marker ∧ z (b+1+C*ws.length)=marker := by
  let flag := finTwoEquiv.symm (code pc)
  let src := if code pc then one else zero
  let D := copyPlan src [(src,dst)]
  let callFrame := frameSource (reportBool zero one dst) (0 : Fin 2)
  obtain ⟨bs,z,out,hB,hBS,hBE,hOut,hLen,hDst,hKeep,hL,hR⟩ :=
    publish_flag_first src dst x i b u ws hl hRows hr
  have hJob : reportBool zero one dst flag=publishFlag src dst := by
    simp [reportBool,flag,src]
  have hEntry : resumeConfig (boolResume code zero one dst) (alignedAt pc i b u)=
      mapConfig (framePC flag) (publishFlagStart (C:=C) i b u) := by
    change alignedAt (framePC flag (reportBool zero one dst flag).initial) i b u=_
    rw [hJob]
    rfl
  have hBS' : BoundedTrace (reportBool zero one dst flag) x (b+1+C*ws.length)
      (publishFlagStart i b u) bs := hJob.symm ▸ hBS
  have hBE' : FirstExit (reportBool zero one dst flag) x publishFlagExit (publishFlagStart i b u) bs
      (mapConfig rightPC (driveStart D (Fin.last 1) (n:=n) 0 (b+1) z)) := hJob.symm ▸ hBE
  have hFrameS := frameBounded (reportBool zero one dst) 0 flag x hBS'
  have hFrameE := frameFirstExit (reportBool zero one dst) 0 flag x (fun _ => publishFlagExit) hBE'
  obtain ⟨hAll,_⟩ := hE.chain_bounded M callFrame stop (boolResume code zero one dst) x (0 : Fin 1) hS
    (hEntry.symm ▸ hFrameS)
  have hAllE := linked_first_exit M callFrame stop (frameExit (fun _ => publishFlagExit))
    (boolResume code zero one dst) x (0 : Fin 1) hE (hEntry.symm ▸ hFrameE)
  let endPC := rightPC (q:=q) (r:=2*PublishFlagSize C) (framePC flag (rightPC (q:=4) (r:=2*Wide.size C) (drivePC (C:=C) (Fin.last 1)
    ((D.cmd (Fin.last 1)).macro (c:=1)).initial)))
  refine ⟨z,out,⟨⟨endPC,as++0::bs,?_,hAll,hAllE⟩⟩,hOut,hLen,?_,hKeep,hL,hR⟩
  · rw [List.length_append,List.length_cons]
    omega
  · rw [hDst]
    by_cases hpc : code pc <;> simp [src,hpc,hZ,hO]

theorem bool_query_return {q C n : ℕ} (M : Source q 1) (stop code : Fin q→Bool)
    (zero one dst : Fin C) (x : Fin n→Bool) (b budget : ℕ) (t u : ℕ→Symbol)
    (ws : List (Row C)) (pc : Fin q) (i : Fin (n+2)) (as : List (Fin 1))
    (hTime : as.length≤budget)
    (hS : BoundedTrace M x (b+1+C*ws.length) (alignedAt M.initial 0 (b+1) t) as)
    (hE : FirstExit M x stop (alignedAt M.initial 0 (b+1) t) as (alignedAt pc i b u))
    (hZ : value (column zero ws)=0) (hO : value (column one ws)=1)
    (hl : u b=marker) (hRows : Rows u (b+1) ws) (hr : u (b+1+C*ws.length)=marker) :
    ∃ z out, AlignedRun (boolQueryCall M stop code zero one dst) x 0 (b+1) (b+1+C*ws.length)
      (budget+1+(n+5+1+(4*(C*ws.length)+3))) t z ∧ Rows z (b+1) out ∧ out.length=ws.length ∧
      value (column dst out)=(if code pc then 1 else 0) ∧
      (∀ k,k≠dst → column k out=column k ws) ∧ z b=marker ∧ z (b+1+C*ws.length)=marker := by
  obtain ⟨z,out,hRun,hOut,hLen,hAns,hKeep,hL,hR⟩ :=
    bool_query_return_at M stop code zero one dst x b budget t u ws pc i as hTime hS hE hZ hO hl hRows hr
  exact ⟨z,out,hRun.weaken_debit (by have := i.isLt; omega),hOut,hLen,hAns,hKeep,hL,hR⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
