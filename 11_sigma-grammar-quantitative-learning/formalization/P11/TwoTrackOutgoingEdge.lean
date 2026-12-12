import P11.TwoTrackCommandBlocks
import P11.TwoTrackCommandRefinement

/-! First mixed physical command sequence for the explicit-graph
walk. One bounded vertex guess is copied to an adjacency-address
scratch register. The graph bit is read from the literal input.
This command checks a genuine arc, not an added identity edge. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)
open CommandLoop

abbrev C := 8
def zero : Fin C := 1
def dim : Fin C := 2
def rowSlot : Fin C := 3
def probe : Fin C := 4
def candidate : Fin C := 5
def scratch : Fin C := 6
abbrev Q := Guess.selectSize C+Wide.size C+Wide.graphLookupSize C

def copy : Wide.Command C := ⟨.copy,candidate,probe,false⟩

def block (p : Fin 3) : Block 2 2 :=
  if p=0 then selectBlock dim candidate scratch
  else if p=1 then arithmeticBlock copy
  else graphBlock zero rowSlot dim probe

theorem fits (p : Fin 3) : (block p).controls≤Q := by
  unfold block
  split
  · decide
  · split <;> decide

def jump (p : Fin 3) (flag : Fin 2) (_ : InputSymbol) (_ : Symbol) (_ : Fin 2) : Jump 3 :=
  if p=0 then
    if flag=1 then .next 1 .stay .stay else .reject
  else if p=1 then .next 2 .stay .right
  else if flag=1 then .accept else .reject

def D : Driver 3 Q 2 2 := blocks block fits 0 jump

def entry {n : ℕ} (p : Fin 3) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config Q n :=
  some (some ((D.cmd p).initial,i,j,t))

private theorem atEntry {n : ℕ} (p : Fin 3) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    entry p i j t=mapConfig (Fin.castLE (fits p))
      (some (some ((block p).source.initial,i,j,t))) := rfl

private theorem branch_select {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (u : ℕ → Symbol) :
    resume D input 0
      (mapConfig (Fin.castLE (fits 0)) (show Config (block 0).controls n from
        Guess.selectReturn dim candidate scratch true i b u)) 0=.regular 1 (entry 1 i (b+1) u) := by
  let R := Wide.vertexDriver dim candidate scratch
  let f : Fin (block 0).controls := rightPC (rightPC
    (Wide.drivePC (Wide.vertexResult true)
      ((Wide.codec C).symm (Wide.ready (R.cmd (Wide.vertexResult true)).src
        (R.cmd (Wide.vertexResult true)).flag))))
  have h : D.returned 0 (f.castLE (fits 0))=some 1 := by decide
  change resume D input 0 (some (some (f.castLE (fits 0),i,b+1,u))) 0=_
  simp only [resume,h]
  rfl


private theorem branch_copy {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (u : ℕ → Symbol) :
    resume D input 1
      (mapConfig (Fin.castLE (fits 1)) (show Config (block 1).controls n from
        Wide.active (Wide.done (C:=C) false) i b u)) 0=.regular 2 (entry 2 i (b+1) u) := by
  simp [resume,D,blocks,jump,entry,block,arithmeticBlock,Wide.active,mapConfig,move,moveNat,flagLabel]

private theorem branch_edge {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (b : ℕ) (u : ℕ → Symbol) (h : A row col=true) :
    resume D (Wide.graphInput A s t) 2
      (mapConfig (Fin.castLE (fits 2)) (show Config (block 2).controls (Wide.graphSize s t) from
        Wide.graphReadState (C:=C) (A row col) (Wide.graphDataAt s t row col) b u)) 0=.accept := by
  simp [resume,D,blocks,jump,block,Wide.graphReadState,mapConfig,flagLabel,h]


private theorem cross {n k : ℕ} {inp : Fin n → Bool} {p q : Fin 3}
    {s t u : Config Q n} {as : List (Fin 2)}
    (hf : FirstExit (D.cmd p) inp (D.exit p) s as t)
    (hs : BoundedTrace (D.cmd p) inp k s as)
    (he : resume D inp p t 0=.regular q u) (hb : head u≤k) :
    BoundedTrace (program D) inp k (mapConfig (pc p) s) (as++[0]) ∧
    read (step (program D) inp) (mapConfig (pc p) s) (as++[0])=mapConfig (pc q) u := by
  obtain ⟨hr,ht⟩ := lift_prefix D inp p hf.before hs
  have hx := returned_step D inp p t 0 hf.at_end
  rw [he] at hx
  refine ⟨ht.append ?_,by rw [read_append,hr,read_cons,hx]; rfl⟩
  rw [hr]
  apply BoundedTrace.cons
  · rw [←hr]; exact last_head ht
  · rw [hx]; exact .nil (by simpa only [Result.lower,head_mapConfig] using hb)

def arcBoundary {N : ℕ} (s t row col : Fin N) (b : ℕ) (u : ℕ → Symbol) :
    Config (3*Q) (Wide.graphSize s t) :=
  mapConfig (pc (2 : Fin 3)) (mapConfig (Fin.castLE (fits 2))
    (show Config (block 2).controls (Wide.graphSize s t) from
      Wide.graphReadState (C:=C) true (Wide.graphDataAt s t row col) b u))

def arcBoundaryCost (n W : ℕ) : ℕ := 14*(C*W)+2*n+21+(3*n+1)*(4*(C*W)+3)

/-- The physical preacceptance boundary is a reusable state. In
particular it has the chosen destination still in its live column. -/
theorem reaches_arc_boundary_costed {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hedge : A row col=true) :
    let inp := Wide.graphInput A s t
    let start := mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape)
    ∃ f ws' w, w.length≤ arcBoundaryCost (Wide.graphSize s t) ws.length ∧ Rows f (b+1) ws' ∧ ws'.length=ws.length ∧ value (column candidate ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → f p=tape p) ∧
      BoundedTrace (program D) inp (b+1+C*ws.length) start w ∧
      read (step (program D) inp) start w=arcBoundary s t row col b f ∧
      step (program D) inp (arcBoundary s t row col b f) 0=none := by
  let inp := Wide.graphInput A s t
  let k := b+1+C*ws.length
  let j : Fin (value (column dim ws)) := Fin.cast hd.symm col
  have hj : j.val=col.val := rfl
  obtain ⟨u,a,hcostA,ha,hsa,hua,hca,hkeep,hframe⟩ := Guess.select_any_vertex dim candidate scratch
    (by decide) (by decide) (by decide) inp i b tape ws hl hw hm j
  let ws₁ := Wide.vertexRows dim candidate scratch (Guess.fill candidate (Guess.chooseValue candidate j.val) 0 ws)
  have hl₁ := (hframe b (.inl le_rfl)).trans hl
  have hlen₁ : ws₁.length=ws.length := by simp [ws₁]
  have hm₁ : u (b+1+C*ws₁.length)=marker := by rw [hlen₁,hframe _ (.inr (by omega)),hm]
  have he₀ := (padded_block_returns (k:=k) block fits 0 0 jump inp (Guess.selectStart candidate i b tape)
    (Guess.selectReturn dim candidate scratch true i b u) a).mpr ⟨by rw [show (block 0).exit=Guess.selectExit (C:=C) from selectBlock_exit dim candidate scratch]; exact ha,hsa⟩
  change FirstExit (D.cmd 0) inp (D.exit 0) (entry 0 i (b+1) tape) a
    (mapConfig (Fin.castLE (fits 0)) (Guess.selectReturn dim candidate scratch true i b u)) ∧
    BoundedTrace (D.cmd 0) inp k (entry 0 i (b+1) tape) a at he₀
  obtain ⟨d,v,hcostD,he,hsd,hdRows,houtside⟩ := Wide.bank_first_exit .copy candidate probe false (0 : Fin 2)
    inp i b u ws₁ hl₁ hua hm₁
  have hflag : (Wide.evaluate .copy candidate probe false ws₁).1=false :=
    (Wide.eval_flag .copy candidate probe false ws₁).trans <| by
      generalize Wide.pair candidate probe ws₁=w
      induction w with
      | nil => rfl
      | cons w ws ih => exact ih
  rw [hflag] at he
  let ws₂ := (Wide.evaluate .copy candidate probe false ws₁).2
  have hlen₂ : ws₂.length=ws.length := by simp [ws₂,hlen₁]
  have left := (houtside b (.inl le_rfl)).trans hl₁
  have right : v (b+1+C*ws₂.length)=marker := by
    rw [hlen₂,←hlen₁,houtside _ (.inr (by omega)),hm₁]
  have he₁ := (padded_block_returns (k:=k) block fits 0 1 jump inp
    (Wide.active (Wide.ready candidate false) i (b+1) u)
    (Wide.active (Wide.done (C:=C) false) i b v) d).mpr
      ⟨by rw [show (block 1).exit=Wide.exit (C:=C) from arithmeticBlock_exit copy]; exact he,
       by rw [hlen₁] at hsd; exact hsd⟩
  change FirstExit (D.cmd 1) inp (D.exit 1) (entry 1 i (b+1) u) d
    (mapConfig (Fin.castLE (fits 1)) (Wide.active (Wide.done (C:=C) false) i b v)) ∧
    BoundedTrace (D.cmd 1) inp k (entry 1 i (b+1) u) d at he₁
  have hp : value (column probe ws₂)=col.val := by
    rw [show column probe ws₂=column candidate ws₁ from Wide.copy_destination candidate probe false ws₁]
    exact hca.trans hj
  have hc (c : Fin C) (h₁ : c≠probe) (h₂ : c≠candidate) (h₃ : c≠scratch) :
      column c ws₂=column c ws :=
    (Wide.other_column .copy candidate probe c false ws₁ h₁).trans (hkeep c h₂ h₃)
  obtain ⟨z,f,ws',hcostZ,hz₁,hsz,houtRows,hflen,hcols,hff⟩ := graphBlock_replay zero rowSlot dim probe
    (by decide) (by decide) (by decide) (by decide) (by decide) A s t row col i b v ws₂
    (by rw [hc zero (by decide) (by decide) (by decide),hz])
    (by rw [hc rowSlot (by decide) (by decide) (by decide),hr])
    (by rw [hc dim (by decide) (by decide) (by decide),hd])
    hp (by rw [hlen₂]; exact hcap) left hdRows right
  have he₂ := (padded_block_returns (k:=k) block fits 0 2 jump inp
    (mapConfig leftPC (Wide.originStart (F:=3) i (b+1) v))
    (Wide.graphReadState (C:=C) (A row col) (Wide.graphDataAt s t row col) b f) z).mpr
      ⟨hz₁,by rw [hlen₂] at hsz; exact hsz⟩
  change FirstExit (D.cmd 2) inp (D.exit 2) (entry 2 i (b+1) v) z
    (mapConfig (Fin.castLE (fits 2))
      (Wide.graphReadState (C:=C) (A row col) (Wide.graphDataAt s t row col) b f)) ∧
    BoundedTrace (D.cmd 2) inp k (entry 2 i (b+1) v) z at he₂
  obtain ⟨hs₀,hr₀⟩ := cross he₀.1 he₀.2 (branch_select inp i b u)
    (show b+1≤k from by dsimp [k]; omega)
  obtain ⟨hs₁,hr₁⟩ := cross he₁.1 he₁.2 (branch_copy inp i b v)
    (show b+1≤k from by dsimp [k]; omega)
  obtain ⟨hr₂,hs₂⟩ := lift_prefix D inp 2 he₂.1.before he₂.2
  have hswitch := returned_step D inp 2 _ 0 he₂.1.at_end
  rw [branch_edge A s t row col b f hedge] at hswitch
  rw [hlen₂] at hff
  rw [hlen₁] at houtside
  refine ⟨f,ws',((a++[0])++(d++[0]))++z,?_,houtRows,hflen.trans hlen₂,?_,?_,?_,?_,?_,?_⟩
  · rw [hlen₁] at hcostD
    rw [hlen₂] at hcostZ
    let n := Wide.graphSize s t
    let scale := 4*(C*ws.length)+3
    have hi : i.val≤n+1 := by have hh := i.isLt; dsimp [n]; omega
    have hpref : Wide.graphPrefix s t≤n := Nat.le_add_right _ _
    have hrow' : row.val<N := row.isLt
    have hN' : N≤n := by unfold n Wide.graphSize Wide.graphPrefix; omega
    have hoff : Wide.graphOffset row col+1≤n := by
      have ho := (finProdFinEquiv (row,col)).isLt
      unfold n Wide.graphSize Wide.graphOffset
      omega
    have hmul : (2*row.val+1)*scale+(Wide.graphOffset row col+1)*scale≤(3*n+1)*scale := by
      rw [←Nat.add_mul]
      apply Nat.mul_le_mul_right
      omega
    simp only [List.length_append,List.length_cons,List.length_nil,arcBoundaryCost]
    change _≤14*(C*ws.length)+2*n+21+(3*n+1)*scale
    change z.length≤ i.val+Wide.graphPrefix s t+4+(2*row.val+1)*scale+1+
      (Wide.graphOffset row col+1)*scale at hcostZ
    omega
  · have hcc := (hcols candidate (by decide) (by decide)).trans
      (Wide.other_column .copy candidate probe candidate false ws₁ (by decide))
    exact (congrArg value hcc).trans (hca.trans hj)
  · intro p h₁ h₂ h₃ h₄
    exact (hcols p h₃ h₄).trans (hc p h₄ h₁ h₂)
  · intro p hp
    exact (hff p hp).trans ((houtside p hp).trans (hframe p hp))
  · exact (hs₀.append (hr₀.symm ▸ hs₁)).append (by rw [read_append,hr₀,hr₁]; exact hs₂)
  · rw [read_append,read_append,hr₀,hr₁,hr₂,hedge]
    rfl
  · simpa only [arcBoundary,hedge,Result.lower] using hswitch

theorem reaches_arc_boundary {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hedge : A row col=true) :
    let inp := Wide.graphInput A s t
    let start := mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape)
    ∃ f ws' w, Rows f (b+1) ws' ∧ ws'.length=ws.length ∧ value (column candidate ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → f p=tape p) ∧
      BoundedTrace (program D) inp (b+1+C*ws.length) start w ∧
      read (step (program D) inp) start w=arcBoundary s t row col b f ∧
      step (program D) inp (arcBoundary s t row col b f) 0=none := by
  obtain ⟨f,ws',w,_,hrows,hlen,hv,hc,hf,hs,hr,ha⟩ :=
    reaches_arc_boundary_costed A s t row col i b tape ws hz hr hd hcap hl hw hm hedge
  exact ⟨f,ws',w,hrows,hlen,hv,hc,hf,hs,hr,ha⟩

/-- Any actual outgoing neighbour supplies a bounded accepting
physical choice word for the three-command dispatcher. -/
theorem accepts_an_outgoing_edge {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hedge : A row col=true) :
    let input := Wide.graphInput A s t
    let start := encode (mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape))
    ∃ v, Within (compile (program D)) input (2*(b+1+C*ws.length)+1) start v ∧
      read (unboundedStep (compile (program D)) input) start v=none := by
  obtain ⟨f,ws',w,_,_,_,_,_,hsp,hread,hstep⟩ := reaches_arc_boundary A s t row col i b tape ws
    hz hr hd hcap hl hw hm hedge
  have h : BoundedTrace (program D) (Wide.graphInput A s t) (b+1+C*ws.length)
      (mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape)) (w++[0]) :=
    hsp.append (by
      rw [hread]
      apply BoundedTrace.cons
      · rw [←hread]; exact last_head hsp
      · rw [hstep]; exact .nil (Nat.zero_le _))
  exact ⟨expand (w++[0]),h.expand,by rw [read_expand,read_append,hread,read_cons,hstep,read_nil]; rfl⟩

end P11.Complexity.WorkTape.TwoTrack.Outgoing
