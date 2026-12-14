import P13.PhysicalWidePairStep
import P13.PhysicalHeadEquality

/-! Physical evaluation of the label predicate used by the diagnostic
edge scan: does one actual table transition send the stored source
pair to the stored target pair? The target registers are protected
while both cells are queried, then compared without a tape write. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev PairMatchSize (C : ℕ) := WidePairCellSize C+HeadEqualSize C

def pairMatch {C : ℕ} (e : Fin CellWorkSize↪Fin C) (r s : Fin C) : Source (PairMatchSize C) 1 :=
  link (widePairCell e) (compareHeadPair (e 14) r (e 8) s) widePairExit
    (fun _ => (compareHeadPair (e 14) r (e 8) s).initial)

def pairMatchExit {C : ℕ} : Fin (PairMatchSize C)→Bool := secondExit compareHeadExit

def pairMatchStart {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config (PairMatchSize C) n :=
  mapConfig leftPC (mapConfig leftPC (wideRepeatCellStart e i b t))

def pairMatchEnd {C n : ℕ} (f g : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (PairMatchSize C) n :=
  mapConfig rightPC (compareHeadOutcome f g i b t)

def pairMatchResult {C : ℕ} (p : Fin (PairMatchSize C)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => false
  | .inr u => !(compareHeadFlag u)

def pairMatchConfigResult {C n : ℕ} (p : Config (PairMatchSize C) n) : Bool :=
  match p with
  | some (some (s,_,_,_)) => pairMatchResult s
  | _ => false

def pairMatchReturnPC {C : ℕ} (f g : Bool) : Fin (PairMatchSize C) :=
  rightPC (q:=WidePairCellSize C) (r:=HeadEqualSize C)
    (rightPC (q:=Wide.size C) (r:=2*CompareTailSize C)
      (framePC (finTwoEquiv.symm f) (rightPC (q:=2) (r:=Wide.size C) ((Wide.codec C).symm (done g)))))

theorem pair_match_return {C n : ℕ} (f g : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    pairMatchConfigResult (pairMatchEnd (C:=C) f g i b t)= !(f || g) := by
  simp only [pairMatchConfigResult,pairMatchEnd,compareHeadOutcome,mapConfig,pairMatchResult,rightPC,
    Wide.active,Equiv.symm_apply_apply]
  exact congrArg Bool.not (compare_head_flag_exact (C:=C) f g)

theorem pair_match_prefix_first {C N n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (r s : Fin C)
    (hrOut : r∉Set.range e) (hsOut : s∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (table : DensePrefix x w d)
    (p q U V : Fin n) (a : Fin m) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let posP := (p.val*m+a.val)*w
    let posQ := (q.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let f := decide (d p a≠U)
    let g := decide (d q a≠V)
    let pairTime := wideCellDebit C ws.length w posP a.val p.val i.val+1+
      (2*(4*(C*ws.length)+3)+1+wideCellDebit C ws.length w posQ a.val q.val (posP+w+1))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤pairTime+1+(2*(4*(C*ws.length)+2)+3) ∧
      BoundedTrace (pairMatch e r s) x cap (pairMatchStart e i b t) as ∧
      FirstExit (pairMatch e r s) x pairMatchExit (pairMatchStart e i b t) as (pairMatchEnd f g j b u) ∧
      pairMatchConfigResult (pairMatchEnd (C:=C) f g j b u)=decide (pairStep d (p,q) a=(U,V)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      (∀ k,k∉Set.range e→column k out=column k ws) ∧
      (∀ k : Fin CellWorkSize,9≤k.val → k≠10 → k≠14 → column (e k) out=column (e k) ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧
      u b=marker ∧ u cap=marker ∧ j.val=posQ+w+1 := by
  obtain ⟨as,u,out,j,hA,hAS,hAE,hRows,hLen,hV₁,hV₂,_,hKeep,hCaller,hZeroOut,hStrideOut,hLeft,hRight,hJ⟩ :=
    wide_pair_prefix_first e h d x table p q a i b t ws hWpos hZ hA hP hW hOne hQ hStride hFit hCap hl hw hr
  have hRight' : u (b+1+C*out.length)=marker := by rw [hLen]; exact hRight
  obtain ⟨bs,hB,hBS,hBE⟩ := compare_head_first (e 14) r (e 8) s x j b u out hLeft hRows hRight'
  have hR' := (congrArg value (hKeep r hrOut)).trans hR
  have hS' := (congrArg value (hKeep s hsOut)).trans hS
  rw [hLen] at hB hBS
  rw [hV₁,hV₂,hR',hS'] at hBE
  have hNE₁ : (d p a).val≠U.val ↔ d p a≠U := not_congr Fin.val_inj
  have hNE₂ : (d q a).val≠V.val ↔ d q a≠V := not_congr Fin.val_inj
  simp only [hNE₁,hNE₂] at hBE
  let up := fun (_ : Fin (WidePairCellSize C)) => (compareHeadPair (e 14) r (e 8) s).initial
  have hUp : resumeConfig up (mapConfig rightPC (mapConfig rightPC (wideRepeatCellEnd e j b u))) =
      mapConfig leftPC (Wide.active (ready (e 14) false) j (b+1) u) := rfl
  obtain ⟨hAll,_⟩ := hAE.chain_bounded (widePairCell e) (compareHeadPair (e 14) r (e 8) s)
    widePairExit up x (0 : Fin 1) hAS (hUp.symm ▸ hBS)
  have hAllE := linked_first_exit (widePairCell e) (compareHeadPair (e 14) r (e 8) s) widePairExit
    compareHeadExit up x (0 : Fin 1) hAE (hUp.symm ▸ hBE)
  refine ⟨as++0::bs,u,out,j,?_,hAll,hAllE,?_,hRows,hLen,hKeep,hCaller,hZeroOut,hStrideOut,hLeft,hRight,hJ⟩
  · rw [List.length_append,List.length_cons]
    omega
  · rw [pair_match_return]
    by_cases hp : d p a=U <;> by_cases hq : d q a=V <;> simp [pairStep,hp,hq]

theorem pair_match_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (r s : Fin C)
    (hrOut : r∉Set.range e) (hsOut : s∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p q U V : Fin n) (a : Fin m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let posP := (p.val*m+a.val)*w
    let posQ := (q.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let f := decide (d p a≠U)
    let g := decide (d q a≠V)
    let pairTime := wideCellDebit C ws.length w posP a.val p.val i.val+1+
      (2*(4*(C*ws.length)+3)+1+wideCellDebit C ws.length w posQ a.val q.val (posP+w+1))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (n*(m*w)+2)),
      as.length≤pairTime+1+(2*(4*(C*ws.length)+2)+3) ∧
      BoundedTrace (pairMatch e r s) (raw h d) cap (pairMatchStart e i b t) as ∧
      FirstExit (pairMatch e r s) (raw h d) pairMatchExit (pairMatchStart e i b t) as (pairMatchEnd f g j b u) ∧
      pairMatchConfigResult (pairMatchEnd (C:=C) f g j b u)=decide (pairStep d (p,q) a=(U,V)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      (∀ k,k∉Set.range e→column k out=column k ws) ∧
      (∀ k : Fin CellWorkSize,9≤k.val → k≠10 → k≠14 → column (e k) out=column (e k) ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧
      u b=marker ∧ u cap=marker := by
  obtain ⟨as,u,rows,j,hT,hB,hE,hR,hRows,hLen,hKeep,hCaller,hZero,hStride',hLeft,hRight,_⟩ :=
    pair_match_prefix_first e r s hrOut hsOut h d (raw h d) (raw_dense_prefix h d) p q U V a i b t ws
      hWpos hZ hA hP hW hOne hQ hStride hR hS hFit hCap hl hw hr
  exact ⟨as,u,rows,j,hT,hB,hE,hR,hRows,hLen,hKeep,hCaller,hZero,hStride',hLeft,hRight⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
