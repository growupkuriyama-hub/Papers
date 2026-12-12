import P11.TwoTrackWalkTimed
import P11.TwoTrackBlankHeader
import P11.TwoTrackDriverFirstExit

/-! Initialize the explicit graph reachability walk from genuinely
blank work tape. The input's unary header stores N, source, target;
the fuel is computed as N-1, not built into finite control. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (marker value)
open Wide (Row Rows column)

def prepBoot : Wide.Driver C 4 1 where
  entry := 0
  cmd p := if p=0 then ⟨.copy,probe,target,false⟩
    else if p=1 then ⟨.copy,dim,fuel,false⟩ else decrement
  branch p _ _ _ := .next (p+1) .stay

def prepStop (p : Fin 4) : Bool := p==3

def prepCopy (ws : List (Row C)) : List (Row C) := (Wide.evaluate .copy probe target false ws).2
def prepFuel (ws : List (Row C)) : List (Row C) := (Wide.evaluate .copy dim fuel false (prepCopy ws)).2
def prepped (ws : List (Row C)) : List (Row C) := (decrement.effect (prepFuel ws)).2

@[simp] theorem prepped_length (ws : List (Row C)) : (prepped ws).length=ws.length := by
  simp [prepped,decrement,Wide.Command.effect,prepFuel,prepCopy]

theorem prepped_keeps (ws : List (Row C)) (p : Fin C) (hp : p≠fuel) (hq : p≠target) :
    column p (prepped ws)=column p ws := by
  rw [prepped,decrement_frame _ _ hp,prepFuel,Wide.other_column .copy dim fuel p false _ hp,
    prepCopy,Wide.other_column .copy probe target p false _ hq]

theorem prepped_target (ws : List (Row C)) :
    column target (prepped ws)=column probe ws := by
  rw [prepped,decrement_frame _ _ (by decide : target≠fuel),prepFuel,
    Wide.other_column .copy dim fuel target false _ (by decide),prepCopy,Wide.copy_destination]

theorem prepped_budget (ws : List (Row C)) (hz : value (column zero ws)=0)
    (hN : 0<value (column dim ws)) :
    value (column fuel (prepped ws))=value (column dim ws)-1 := by
  have hf : column fuel (prepFuel ws)=column dim ws := by
    rw [prepFuel,Wide.copy_destination,prepCopy,Wide.other_column .copy probe target dim false _ (by decide)]
  have hzero : value (column zero (prepFuel ws))=0 := by
    rw [prepFuel,Wide.other_column .copy dim fuel zero false _ (by decide),prepCopy,
      Wide.other_column .copy probe target zero false _ (by decide),hz]
  have hborrow : (decrement.effect (prepFuel ws)).1=false := by
    cases he : (decrement.effect (prepFuel ws)).1
    · rfl
    · have h := (decrement_zero_iff (prepFuel ws) hzero).mp he
      rw [hf] at h
      omega
  have h := decrement_value (prepFuel ws) hzero hborrow
  rw [hf] at h
  change value (column fuel (prepped ws))+1=value (column dim ws) at h
  omega

theorem prep_boot_first_exit {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) :
    ∃ as u, as.length≤3*arithCost ws.length ∧
      FirstExit (Wide.drive prepBoot) input (Wide.nodeExit prepStop) (Wide.driveStart prepBoot 0 i (b+1) t) as
        (Wide.driveStart prepBoot 3 i (b+1) u) ∧
      BoundedTrace (Wide.drive prepBoot) input (b+1+C*ws.length) (Wide.driveStart prepBoot 0 i (b+1) t) as ∧
      Rows u (b+1) (prepped ws) ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  have h₀ : Wide.nextLive prepBoot input ⟨0,i,ws⟩ 0=some ⟨1,i,prepCopy ws⟩ := by
    simp [Wide.nextLive,prepBoot,move,Wide.Command.effect,prepCopy]
  have h₁ : Wide.nextLive prepBoot input ⟨1,i,prepCopy ws⟩ 0=some ⟨2,i,prepFuel ws⟩ := by
    simp [Wide.nextLive,prepBoot,move,Wide.Command.effect,prepFuel,show (1 : Fin 4)≠0 by decide]
  have h₂ : Wide.nextLive prepBoot input ⟨2,i,prepFuel ws⟩ 0=some ⟨3,i,prepped ws⟩ := by
    simp [Wide.nextLive,prepBoot,move,prepped,show (2 : Fin 4)≠0 by decide,show (2 : Fin 4)≠1 by decide]
  have hu : Wide.Until prepBoot input prepStop ⟨0,i,ws⟩ [0,0,0] ⟨3,i,prepped ws⟩ :=
    .more (by rfl) h₀ (.more (by rfl) h₁ (.more (by rfl) h₂ (.done (by rfl))))
  obtain ⟨as,u,hcost,hs,he,hu,hf⟩ := hu.replay b t hl hw hm
  exact ⟨as,u,hcost,he,hs,hu,hf⟩

def walkCols : List (Fin C) := [dim,rowSlot,probe]
abbrev headerWalkSize := RowStride.sizeN 3 7+(2+(C+2)+Wide.headerSize walkCols)
abbrev bootWalkSize := headerWalkSize+4*Wide.size C
abbrev blankWalkSize := bootWalkSize+3*walkControlSize

def walkHeader : Source headerWalkSize 1 := Wide.bootHeader 3 zero walkCols

def walkBoot : Source bootWalkSize 1 :=
  link walkHeader (Wide.drive prepBoot) (Wide.bootHeaderExit 3 walkCols) (fun _ => (Wide.drive prepBoot).initial)

def walkBootExit : Fin bootWalkSize → Bool := finalExit (Wide.nodeExit prepStop)

def blankWalk : Source blankWalkSize 2 :=
  link (singleChoice walkBoot 2) (CommandLoop.program walkDriver) walkBootExit
    (fun _ => (CommandLoop.program walkDriver).initial)

def bootWalkCost (N n W : ℕ) (s t : Fin N) : ℕ :=
  4^3*(n*(2*W+4)+3)+n+C+6+Wide.headerSteps W (Wide.graphFields dim rowSlot probe s t)
    +3*arithCost W+1

def bootWalkBound (W : ℕ) : ℕ := RowStride.maxIndex (W+1) 3

private theorem prepared_le_boot (W : ℕ) : 8+8*W≤bootWalkBound W := by
  have h := RowStride.maxIndex_cells (W+1) 3
  change bootWalkBound W+1=8*(W+1+1) at h
  omega

theorem walk_boot_first_exit {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    let n := Wide.graphSize s t
    let W := Length.width n
    let inp := Wide.graphInput (Wide.graphArc A) s t
    ∃ u ws w, w.length≤bootWalkCost N n W s t ∧
      FirstExit walkBoot inp walkBootExit (initial walkBoot) w
        (mapConfig rightPC (Wide.driveStart prepBoot 3 (Wide.graphDataStart s t) 8 u)) ∧
      BoundedTrace walkBoot inp (bootWalkBound W) (initial walkBoot) w ∧
      Rows u 8 ws ∧ ws.length=W ∧ u 7=marker ∧ u (8+C*W)=marker ∧
      value (column zero ws)=0 ∧ value (column dim ws)=N ∧
      value (column rowSlot ws)=s.val ∧ value (column target ws)=t.val ∧
      value (column fuel ws)=N-1 := by
  let n := Wide.graphSize s t
  let W := Length.width n
  let inp := Wide.graphInput (Wide.graphArc A) s t
  let fields := Wide.graphFields dim rowSlot probe s t
  have hcols : fields.map Prod.fst=walkCols := rfl
  have hz₀ : ∀ f ∈ fields, zero≠f.1 := by simp [fields,Wide.graphFields,zero,dim,rowSlot,probe]
  have hn : ∀ f ∈ fields, (f.1 : Fin C).val≠0 := by simp [fields,Wide.graphFields,dim,rowSlot,probe]
  obtain ⟨as,u,ws,ha,he,hs,hrows,hlen,hl,hr,hv⟩ := Wide.boot_header_first_exit 3 zero (by decide) inp
    (Wide.graph_fields (Wide.graphArc A) s t dim rowSlot probe) hz₀ hn
  have hm : u (8+C*ws.length)=marker := by rw [hlen]; exact hr
  obtain ⟨bs,v,hb,heb,hsb,hvrows,hout⟩ :=
    prep_boot_first_exit inp (Wide.graphDataStart s t) 7 u ws hl hrows hm
  have he' : FirstExit walkHeader inp (Wide.bootHeaderExit 3 walkCols) (initial walkHeader) as
      (mapConfig rightPC (mapConfig rightPC (Wide.headerResult walkCols (Wide.graphDataStart s t) 8 u))) := he
  have hsp : BoundedTrace walkHeader inp (bootWalkBound W) (initial walkHeader) as := hs
  have hp : resumeConfig (fun (_ : Fin headerWalkSize) => (Wide.drive prepBoot).initial)
      (mapConfig rightPC (mapConfig rightPC (Wide.headerResult walkCols (Wide.graphDataStart s t) 8 u))) =
        Wide.driveStart prepBoot 0 (Wide.graphDataStart s t) 8 u := rfl
  have hbs := hsb.mono (show 7+1+C*ws.length≤bootWalkBound W by rw [hlen]; exact prepared_le_boot W)
  obtain ⟨hfin,hbound⟩ := he'.sequential walkHeader (Wide.drive prepBoot) (Wide.bootHeaderExit 3 walkCols)
    (Wide.nodeExit prepStop) (fun _ => (Wide.drive prepBoot).initial) inp 0 (hp.symm ▸ heb)
    hsp (hp.symm ▸ hbs)
  have hz : value (column zero ws)=0 := by
    rw [hv]
    simp [Wide.headerSum,Wide.graphFields,zero,dim,rowSlot,probe]
  have hd : value (column dim ws)=N := by
    rw [hv]
    simp [Wide.headerSum,Wide.graphFields,dim,rowSlot,probe]
  have hsrc : value (column rowSlot ws)=s.val := by
    rw [hv]
    simp [Wide.headerSum,Wide.graphFields,dim,rowSlot,probe]
  have htgt : value (column probe ws)=t.val := by
    rw [hv]
    simp [Wide.headerSum,Wide.graphFields,dim,rowSlot,probe]
  have hcost : (as++0::bs).length≤bootWalkCost N n W s t := by
    rw [hlen] at hb
    simp only [List.length_append,List.length_cons,bootWalkCost]
    have ha' : as.length≤4^3*(n*(2*W+4)+3)+n+C+6+Wide.headerSteps W fields := ha
    have hb' : bs.length≤3*arithCost W := hb
    calc
      as.length+(bs.length+1) ≤ _ := Nat.add_le_add ha' (Nat.add_le_add_right hb' 1)
      _ = _ := by simp [fields,Nat.add_assoc]
  refine ⟨v,prepped ws,as++0::bs,hcost,hfin,hbound,hvrows,by simpa using hlen,
    (hout 7 (.inl le_rfl)).trans hl,?_,?_,?_,?_,?_,?_⟩
  · exact (hout (8+C*W) (.inr (by rw [hlen]; change 7+C*W<8+C*W; omega))).trans hr
  · rw [prepped_keeps ws zero (by decide) (by decide),hz]
  · rw [prepped_keeps ws dim (by decide) (by decide),hd]
  · rw [prepped_keeps ws rowSlot (by decide) (by decide),hsrc]
  · rw [prepped_target,htgt]
  · rw [prepped_budget ws hz (by rw [hd]; exact Nat.zero_lt_of_lt s.isLt),hd]


theorem indexed_walk_reach {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    Walk (Wide.graphDelta A) t (N-1) s ↔ Relation.ReflTransGen (fun p q => A p q=true) s t := by
  rw [←Wide.graphDelta_reach_iff,walk_spec,reach_iff_short,Fintype.card_fin]
  have hN := Nat.zero_lt_of_lt s.isLt
  simp only [Nat.le_sub_one_iff_lt hN,Nat.lt_iff_add_one_le]

private theorem boot_resume {n : ℕ} (i : Fin (n+2)) (u : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin bootWalkSize) => (CommandLoop.program walkDriver).initial)
      (mapConfig rightPC (Wide.driveStart prepBoot 3 i 8 u)) =
      mapConfig (CommandLoop.pc (0 : Fin 3)) (walkStart i 7 u) := rfl

/-- An actual blank binary work tape suffices for reachability on the
encoded explicit graph. Acceptance is exact and every accepting
witness used by the contract respects the logarithmic tape bound. -/
theorem blank_walk_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    let inp := Wide.graphInput (Wide.graphArc A) s t
    let W := Length.width (Wide.graphSize s t)
    Accepts (compile blankWalk) inp (2*bootWalkBound W+1) ↔
      Relation.ReflTransGen (fun p q => A p q=true) s t := by
  let n := Wide.graphSize s t
  let W := Length.width n
  let inp := Wide.graphInput (Wide.graphArc A) s t
  obtain ⟨u,ws,w,_,he,hs,hu,hlen,hl,hr,hz,hN,hrow,hgoal,hfuel⟩ := walk_boot_first_exit A s t
  have hp := boot_resume (Wide.graphDataStart s t) u
  have hb := compiled_deterministic_call_iff walkBoot (CommandLoop.program walkDriver) walkBootExit
    (fun _ => (CommandLoop.program walkDriver).initial) inp (0 : Fin 2) he hs
  dsimp only at hb
  rw [hp] at hb
  have hk : 7+1+C*ws.length≤bootWalkBound W := by rw [hlen]; exact prepared_le_boot W
  have hm : u (7+1+C*ws.length)=marker := by rw [hlen]; exact hr
  have hcap : n<2^ws.length := by rw [hlen]; exact Length.fits_width n
  have hx := CommandLoop.compiled_driver_iff (k:=bootWalkBound W) walkDriver inp
    0 (walkStart (Wide.graphDataStart s t) 7 u)
  dsimp only at hx
  rw [bounded_compile_from_iff] at hx
  have hc := countdown_exact_walk_within A s t t 7 (bootWalkBound W) (N-1) s (Wide.graphDataStart s t)
    u ws hl hu hm hk hcap hz hN hrow hgoal hfuel
  have hw := (exact_walk_iff A t s (N-1)).trans (indexed_walk_reach A s t)
  dsimp only
  rw [accepts_iff_unbounded_within,←encode_initial]
  exact hb.trans (hx.trans (hc.trans hw))

/-- Bounded binary time for successful normalized graph inputs includes
blank allocation, field parsing, parameter copy and the walk itself.
The theorem does not stipulate behaviour on malformed graph words. -/
theorem blank_walk_costed_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    let n := Wide.graphSize s t
    let W := Length.width n
    let inp := Wide.graphInput (Wide.graphArc A) s t
    let M := compile blankWalk
    (∃ w, w.length≤4*(bootWalkCost N n W s t+1+walkCost n W (N-1)) ∧
      Within M inp (2*bootWalkBound W+1) (unboundedStart M) w ∧
      read (unboundedStep M inp) (unboundedStart M) w=none) ↔
        Relation.ReflTransGen (fun p q => A p q=true) s t := by
  let n := Wide.graphSize s t
  let W := Length.width n
  let inp := Wide.graphInput (Wide.graphArc A) s t
  constructor
  · rintro ⟨w,_,hw,hr⟩
    apply (blank_walk_iff A s t).mp
    rw [accepts_iff_unbounded_within]
    exact ⟨w,hw,hr⟩
  · intro h
    obtain ⟨u,ws,as,hcost,hf,hs,hu,hlen,hl,hr,hz,hN,hrow,hgoal,hfuel⟩ := walk_boot_first_exit A s t
    have hh := (exact_walk_iff A t s (N-1)).mpr ((indexed_walk_reach A s t).mpr h)
    have hm : u (7+1+C*ws.length)=marker := by rw [hlen]; exact hr
    have hcap : n<2^ws.length := by rw [hlen]; exact Length.fits_width n
    have hk : 7+1+C*ws.length≤bootWalkBound W := by rw [hlen]; exact prepared_le_boot W
    obtain ⟨bs,hbc,hbs,hres⟩ := countdown_costed A s t t 7 (7+1+C*ws.length) hh
      (Wide.graphDataStart s t) u ws hl hu hm rfl hcap hz hN hrow hgoal hfuel
    have hp := boot_resume (Wide.graphDataStart s t) u
    obtain ⟨hf',hs'⟩ := hf.singleChoice hs (0 : Fin 2)
    obtain ⟨ht,hf''⟩ := hf'.chain_bounded (singleChoice walkBoot 2) (CommandLoop.program walkDriver)
      walkBootExit (fun _ => (CommandLoop.program walkDriver).initial) inp 0 hs' (hp.symm ▸ hbs.mono hk)
    rw [hp] at hf''
    have hread : read (step blankWalk inp) (initial blankWalk) (List.replicate as.length 0++0::bs)=none := by
      have hh : read (step blankWalk inp) (initial blankWalk) (List.replicate as.length 0++0::bs)=
          mapConfig rightPC (read (step (CommandLoop.program walkDriver) inp)
            (mapConfig (CommandLoop.pc (0 : Fin 3)) (siteStart 0 (Wide.graphDataStart s t) 7 u)) bs) := hf''
      rw [hres] at hh
      exact hh
    refine ⟨expand (List.replicate as.length 0++0::bs),?_,?_,?_⟩
    · rw [Counter.expand_length,List.length_append,List.length_cons,List.length_replicate]
      rw [hlen] at hbc
      omega
    · have ht' : BoundedTrace blankWalk inp (bootWalkBound W) (initial blankWalk)
          (List.replicate as.length 0++0::bs) := ht
      simpa only [encode_initial] using ht'.expand
    · rw [←encode_initial,read_expand,hread]
      rfl


theorem blank_binary_space_exact (W : ℕ) : 2*bootWalkBound W+1=16*W+31 := by
  have h := RowStride.maxIndex_cells (W+1) 3
  change bootWalkBound W+1=8*(W+1+1) at h
  omega

end P11.Complexity.WorkTape.TwoTrack.Outgoing
