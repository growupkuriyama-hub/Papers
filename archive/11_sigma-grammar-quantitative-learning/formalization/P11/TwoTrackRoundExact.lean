import P11.TwoTrackRoundControl

/-! A complete physical round for the explicit graph, assuming the
previous layer total is exact. Its final count is uniquely determined,
even though each membership bit was guessed nondeterministically. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.Round

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream Machine
open Counter (value)
open Wide (column)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

noncomputable def remaining {N : ℕ} (A : Fin N → Fin N → Bool) (source : Fin N)
    (depth m : ℕ) : ℕ :=
  ((down (ordinalVertex source) m).filter (reached (Wide.graphDelta A) source (depth+1))).length

@[simp] theorem remaining_zero {N : ℕ} (A : Fin N → Fin N → Bool) (source : Fin N) (d : ℕ) :
    remaining A source d 0=0 := rfl

theorem remaining_succ {N : ℕ} (A : Fin N → Fin N → Bool) (s : Fin N)
    (d m : ℕ) (hm : m<N) :
    remaining A s d (m+1)=remaining A s d m+
      (if reached (Wide.graphDelta A) s (d+1) ⟨m,hm⟩ then 1 else 0) := by
  have h : down (ordinalVertex s) (m+1)=(⟨m,hm⟩ : Fin N)::down (ordinalVertex s) m := by
    simp [down,ordinalVertex,hm]
  unfold remaining
  rw [h,List.filter_cons]
  cases reached (Wide.graphDelta A) s (d+1) ⟨m,hm⟩ <;> simp

theorem remaining_all {N : ℕ} (A : Fin N → Fin N → Bool) (s : Fin N) (d : ℕ) :
    remaining A s d N = (layer (Wide.graphDelta A) s (d+1)).card := by
  unfold remaining
  rw [← List.toFinset_card_of_nodup ((ordinal_nodup s).filter _)]
  congr 1
  ext p
  simp [ordinal_mem, mem_layer]

def queryValue {N b W : ℕ} (B : Bank N b W) : ℕ := value (column querySlot B.rows)
def roundValue {N b W : ℕ} (B : Bank N b W) : ℕ := value (column roundSlot B.rows)

def Keeps {N b W : ℕ} (B V : Bank N b W) : Prop :=
  column sourceSlot V.rows=column sourceSlot B.rows ∧
  column depthSlot V.rows=column depthSlot B.rows ∧
  column priorSlot V.rows=column priorSlot B.rows

theorem Keeps.refl {N b W : ℕ} (B : Bank N b W) : Keeps B B := ⟨rfl,rfl,rfl⟩

theorem Keeps.trans {N b W : ℕ} {B V D : Bank N b W}
    (h : Keeps B V) (h' : Keeps V D) : Keeps B D :=
  ⟨h'.1.trans h.1,h'.2.1.trans h.2.1,h'.2.2.trans h.2.2⟩

theorem Keeps.fromProtected {N b W : ℕ} {B V : Bank N b W} (h : Protected B V) : Keeps B V :=
  ⟨h _ (by decide) (by decide) (by decide) ⟨0,rfl⟩,
    h _ (by decide) (by decide) (by decide) ⟨1,rfl⟩,
    h _ (by decide) (by decide) (by decide) ⟨7,rfl⟩⟩

private theorem from_alu {N b W : ℕ} {B V : Bank N b W} {dst : Fin slots}
    (h : ∀ j, j≠dst → column j V.rows=column j B.rows)
    (hsrc : sourceSlot≠dst) (hdepth : depthSlot≠dst) (hprior : priorSlot≠dst) : Keeps B V :=
  ⟨h _ hsrc,h _ hdepth,h _ hprior⟩

def roundDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config (4*size+1) n :=
  some (some (AcceptReturn.returnPC,i,2*b+1,t))

/-- Every actual bounded return has exactly the previous scratch
total plus the number of next-layer members among the requested
ordinals, preserving the source, depth and prior total. -/
theorem round_return_sound {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    (hm : queryValue B+roundValue B≤N)
    {w : List (Fin 2)} {y : Config (4*size+1) (Wide.graphSize s z)}
    (h : FirstExit returning (Wide.graphInput (Wide.graphArc A) s z) AcceptReturn.exit
      (roundStart i b B.tape) w y)
    (hb : BoundedTrace returning (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (roundStart i b B.tape) w) :
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W), y=roundDone j b V.tape ∧
      roundValue V=roundValue B+remaining A source d (queryValue B) ∧ Keeps B V := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let k := 2*(b+1+C*W)+1
  let total := roundValue B+remaining A source d (queryValue B)
  obtain ⟨u,hr,rfl⟩ :=
    (returned_boundary_iff (k:=k) controller inp siteNoAccept 0 (siteStart 0 i b B.tape) (by simp [siteStart]) y).mp ⟨w,h,hb⟩
  let I := fun (p : Fin 4) (x : Config size (Wide.graphSize s z)) =>
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      x=siteStart p j b V.tape ∧ Keeps B V ∧
      (if p=0 then queryValue V+roundValue V≤N ∧ total=roundValue V+remaining A source d (queryValue V)
       else if p=3 then queryValue V+roundValue V<N ∧ total=roundValue V+1+remaining A source d (queryValue V)
       else queryValue V+roundValue V<N ∧ total=roundValue V+remaining A source d (queryValue V+1))
  let O := fun v : Config (4*size) (Wide.graphSize s z) =>
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      AcceptReturn.saved v=roundDone j b V.tape ∧ roundValue V=total ∧ Keeps B V
  have hi : I 0 (siteStart 0 i b B.tape) := by
    refine ⟨i,B,rfl,Keeps.refl B,?_⟩
    change queryValue B+roundValue B≤N ∧ total=_
    exact ⟨hm,rfl⟩
  apply hr.invariant (I:=I) (O:=O) _ _ hi
  · intro p x t v a p' x' hx h₁ h₂ hres
    obtain ⟨j,V,rfl,hkeep,hbudget⟩ := hx
    fin_cases p
    · change queryValue V+roundValue V≤N ∧
        total=roundValue V+remaining A source d (queryValue V) at hbudget
      obtain ⟨D,hD,hrows,hcols⟩ := alu_return_sound inp 0 decrementQuery siteDown j V
        (by decide) (by decide) h₁ h₂
      have hk' := hkeep.trans (from_alu hcols (by decide) (by decide) (by decide))
      have hcnt : roundValue D=roundValue V := congrArg value (hcols _ (by decide))
      change resume controller inp 0 t a=_ at hres
      rw [hD,down_dispatch] at hres
      by_cases hzero : (decrementQuery.effect V.rows).1=true
      · rw [if_pos hzero] at hres
        contradiction
      · have hf : (decrementQuery.effect V.rows).1=false := by simpa using hzero
        have hv : queryValue D+1=queryValue V := by
          unfold queryValue
          rw [hrows]
          exact query_decrement V.rows V.zeroed hf
        have hnew : queryValue D+roundValue D<N := by omega
        have htot : total=roundValue D+remaining A source d (queryValue D+1) := by rw [hcnt,hv,hbudget.2]
        by_cases ha : a=0
        · simp only [hzero,if_false,if_pos ha] at hres
          injection hres with hp' hx'
          subst p'
          exact ⟨j,D,hx'.symm,hk',by simpa using And.intro hnew htot⟩
        · simp only [hzero,if_false,if_neg ha] at hres
          injection hres with hp' hx'
          subst p'
          exact ⟨j,D,hx'.symm,hk',by simpa using And.intro hnew htot⟩
    · -- A false query was certified.
      change queryValue V+roundValue V<N ∧
        total=roundValue V+remaining A source d (queryValue V+1) at hbudget
      let goal : Fin N := ⟨queryValue V,by omega⟩
      obtain ⟨hbit,j',D,hD,hprot⟩ := check_return_sound false A s z source goal d j V hcap hW
        ((congrArg value hkeep.1).trans hs) ((congrArg value hkeep.2.1).trans hd) rfl
        ((congrArg value hkeep.2.2).trans hp) h₁ h₂
      have hq : queryValue D=queryValue V :=
        congrArg value (hprot _ (by decide) (by decide) (by decide) ⟨5,rfl⟩)
      have hcnt : roundValue D=roundValue V :=
        congrArg value (hprot _ (by decide) (by decide) (by decide) ⟨6,rfl⟩)
      have htest : reached (Wide.graphDelta A) source (d+1) goal=false := by
        cases hh : reached (Wide.graphDelta A) source (d+1) goal
        · rfl
        · have hh' := hbit.mpr ((reached_true _ _ _ _).mp hh)
          contradiction
      have htot : total=roundValue D+remaining A source d (queryValue D) := by
        rw [hcnt,hq,hbudget.2,remaining_succ A source d (queryValue V) goal.isLt]
        change _+(_+(if reached (Wide.graphDelta A) source (d+1) goal then 1 else 0))=_
        simp [htest]
      change resume controller inp 1 t a=_ at hres
      have hstep : resume controller inp 1 (checkOut false j' b D.tape) a =
          .regular 0 (siteStart 0 j' b D.tape) := check_dispatch inp false j' b D.tape a
      rw [hD,hstep] at hres
      injection hres with hp' hx'
      subst p'
      exact ⟨j',D,hx'.symm,hkeep.trans (Keeps.fromProtected hprot),
        by simpa using And.intro (show queryValue D+roundValue D≤N by omega) htot⟩
    · -- A true query was certified; one increment is now owed.
      change queryValue V+roundValue V<N ∧
        total=roundValue V+remaining A source d (queryValue V+1) at hbudget
      let goal : Fin N := ⟨queryValue V,by omega⟩
      obtain ⟨hbit,j',D,hD,hprot⟩ := check_return_sound true A s z source goal d j V hcap hW
        ((congrArg value hkeep.1).trans hs) ((congrArg value hkeep.2.1).trans hd) rfl
        ((congrArg value hkeep.2.2).trans hp) h₁ h₂
      have hq : queryValue D=queryValue V :=
        congrArg value (hprot _ (by decide) (by decide) (by decide) ⟨5,rfl⟩)
      have hcnt : roundValue D=roundValue V :=
        congrArg value (hprot _ (by decide) (by decide) (by decide) ⟨6,rfl⟩)
      have htest := (reached_true (Wide.graphDelta A) source (d+1) goal).mpr (hbit.mp rfl)
      have htot : total=roundValue D+1+remaining A source d (queryValue D) := by
        rw [hcnt,hq,hbudget.2,remaining_succ A source d (queryValue V) goal.isLt]
        change _+(_+(if reached (Wide.graphDelta A) source (d+1) goal then 1 else 0))=_
        rw [htest]
        simp only [if_true]
        omega
      change resume controller inp 2 t a=_ at hres
      have hstep : resume controller inp 2 (checkOut true j' b D.tape) a =
          .regular 3 (siteStart 3 j' b D.tape) := check_dispatch inp true j' b D.tape a
      rw [hD,hstep] at hres
      injection hres with hp' hx'
      subst p'
      exact ⟨j',D,hx'.symm,hkeep.trans (Keeps.fromProtected hprot),
        by simpa using And.intro (show queryValue D+roundValue D<N by omega) htot⟩
    · change queryValue V+roundValue V<N ∧
        total=roundValue V+1+remaining A source d (queryValue V) at hbudget
      obtain ⟨D,hD,hrows,hcols⟩ := alu_return_sound inp 3 incrementRound siteUp j V
        (by decide) (by decide) h₁ h₂
      have hk' := hkeep.trans (from_alu hcols (by decide) (by decide) (by decide))
      have hq : queryValue D=queryValue V := congrArg value (hcols _ (by decide))
      have hfit : roundValue V+1<2^V.rows.length := by
        have hN : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
        rw [V.width]; omega
      have hcnt : roundValue D=roundValue V+1 := by
        unfold roundValue
        rw [hrows]
        exact (round_increment V.rows V.zeroed hfit).2
      change resume controller inp 3 t a=_ at hres
      rw [hD,up_dispatch] at hres
      injection hres with hp' hx'
      subst p'
      refine ⟨j,D,hx'.symm,hk',?_⟩
      change queryValue D+roundValue D≤N ∧ total=roundValue D+remaining A source d (queryValue D)
      exact ⟨by omega,by rw [hcnt,hq]; exact hbudget.2⟩
  · intro p x t v a hx h₁ h₂ hres
    obtain ⟨j,V,rfl,hkeep,hbudget⟩ := hx
    have hnot (p : Fin 4) (h0 : p≠0) (t : Config size (Wide.graphSize s z)) :
        resume controller inp p t a≠.accept := by
      rcases t with (_ | (_ | ⟨c,ii,jj,tt⟩))
      · simp [resume]
      · simp [resume]
      · cases hf : controller.returned p c with
        | none => simp [resume,hf]
        | some f =>
          have he : controller.branch p f (readInput inp ii) (tt jj) a=
              .next (if p=2 then 3 else 0) .stay .right := by
            change next p f (readInput inp ii) (tt jj) a=_
            simp [next,h0]
          simp only [resume,hf,he]
          split <;> simp
    by_cases h0 : p=0
    · subst p
      change queryValue V+roundValue V≤N ∧
        total=roundValue V+remaining A source d (queryValue V) at hbudget
      obtain ⟨D,hD,_,hcols⟩ := alu_return_sound inp 0 decrementQuery siteDown j V
        (by decide) (by decide) h₁ h₂
      have hk' := hkeep.trans (from_alu hcols (by decide) (by decide) (by decide))
      have hcnt : roundValue D=roundValue V := congrArg value (hcols _ (by decide))
      rw [hD,down_dispatch] at hres
      by_cases hz : (decrementQuery.effect V.rows).1=true
      · have hq : queryValue V=0 := (query_zero_iff V.rows V.zeroed).mp hz
        refine ⟨j,D,by rw [hD]; rfl,?_,hk'⟩
        rw [hcnt,hbudget.2,hq,remaining_zero,Nat.add_zero]
      · rw [if_neg hz] at hres
        contradiction
    · exact (hnot p h0 t hres).elim

private theorem round_has_boundary {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d m : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    (hm : queryValue B=m) (hb : m+roundValue B≤N) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ u, BoundaryRun controller inp (2*(b+1+C*W)+1) 0 (siteStart 0 i b B.tape) u := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let k := 2*(b+1+C*W)+1
  change ∃ u, BoundaryRun controller inp k 0 (siteStart 0 i b B.tape) u
  induction m generalizing i B with
  | zero =>
    obtain ⟨w,V,_,hf,ht,_,_⟩ := alu_replay (k:=k) inp 0 decrementQuery siteDown i B
      (by decide) (by decide) (by dsimp [k]; omega)
    have hzero := (query_zero_iff B.rows B.zeroed).mpr hm
    have he := down_dispatch inp (decrementQuery.effect B.rows).1 i b V.tape 0
    rw [hzero] at hf he
    exact ⟨_,.final hf ht he⟩
  | succ m ih =>
    obtain ⟨w,V,_,hdec,hdt,hrows,hcols⟩ := alu_replay (k:=k) inp 0 decrementQuery siteDown i B
      (by decide) (by decide) (by dsimp [k]; omega)
    have hfalse : (decrementQuery.effect B.rows).1=false := by
      have hn : (decrementQuery.effect B.rows).1≠true :=
        fun ht => by have hh := (query_zero_iff B.rows B.zeroed).mp ht; unfold queryValue at hm; omega
      simpa using hn
    rw [hfalse] at hdec
    have hv : queryValue V=m := by
      unfold queryValue
      rw [hrows]
      have hh := query_decrement B.rows B.zeroed hfalse
      unfold queryValue at hm
      omega
    have hcv : roundValue V=roundValue B := congrArg value (hcols _ (by decide))
    have hvb : m+roundValue V<N := by omega
    let goal : Fin N := ⟨m,by omega⟩
    have hkeep := from_alu hcols (by decide) (by decide) (by decide)
    have hVs : value (column sourceSlot V.rows)=source.val := (congrArg value hkeep.1).trans hs
    have hVd : value (column depthSlot V.rows)=d := (congrArg value hkeep.2.1).trans hd
    have hVp : value (column priorSlot V.rows)=(layer (Wide.graphDelta A) source d).card :=
      (congrArg value hkeep.2.2).trans hp
    let f := reached (Wide.graphDelta A) source (d+1) goal
    have hbit : f=true ↔ Walk (Wide.graphDelta A) goal (d+1) source := reached_true _ _ _ _
    obtain ⟨v,o,hcheck,hct⟩ := check_return_complete f A s z source goal d i V hcap hW
      hVs hVd hv hVp hbit
    obtain ⟨_,j,D,rfl,hprot⟩ := check_return_sound f A s z source goal d i V hcap hW
      hVs hVd hv hVp hcheck hct
    have hDS : value (column sourceSlot D.rows)=source.val :=
      (congrArg value (Keeps.fromProtected hprot).1).trans hVs
    have hDd : value (column depthSlot D.rows)=d :=
      (congrArg value (Keeps.fromProtected hprot).2.1).trans hVd
    have hDp : value (column priorSlot D.rows)=(layer (Wide.graphDelta A) source d).card :=
      (congrArg value (Keeps.fromProtected hprot).2.2).trans hVp
    have hDq : queryValue D=m :=
      (congrArg value (hprot _ (by decide) (by decide) (by decide) ⟨5,rfl⟩)).trans hv
    have hDc : roundValue D=roundValue V :=
      congrArg value (hprot _ (by decide) (by decide) (by decide) ⟨6,rfl⟩)
    cases hf : f
    · rw [hf] at hcheck hct
      obtain ⟨u,htail⟩ := ih j D hDS hDd hDp hDq (by omega)
      have hde := down_dispatch inp (decrementQuery.effect B.rows).1 i b V.tape 0
      rw [hfalse] at hde
      have hce := check_dispatch inp false j b D.tape 0
      exact ⟨u,.next hdec hdt hde (.next hcheck hct hce htail)⟩
    · rw [hf] at hcheck hct
      obtain ⟨a,E,_,hinc,hit,hEr,hEc⟩ := alu_replay (k:=k) inp 3 incrementRound siteUp j D
        (by decide) (by decide) (by dsimp [k]; omega)
      have hfit : roundValue D+1<2^D.rows.length := by
        rw [D.width]
        have hN : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
        omega
      have hc : roundValue E=roundValue D+1 := by
        unfold roundValue
        rw [hEr]
        exact (round_increment D.rows D.zeroed hfit).2
      have he := from_alu hEc (by decide) (by decide) (by decide)
      have hEq : queryValue E=m := (congrArg value (hEc _ (by decide))).trans hDq
      obtain ⟨u,htail⟩ := ih j E ((congrArg value he.1).trans hDS)
        ((congrArg value he.2.1).trans hDd) ((congrArg value he.2.2).trans hDp) hEq (by omega)
      have hde := down_dispatch inp (decrementQuery.effect B.rows).1 i b V.tape 1
      rw [hfalse] at hde
      have hce := check_dispatch inp true j b D.tape 0
      have hie := up_dispatch inp (incrementRound.effect D.rows).1 j b E.tape 0
      exact ⟨u,.next hdec hdt hde (.next hcheck hct hce (.next hinc hit hie htail))⟩

/-- A whole outer round success exists for every well-formed caller
bank with an exact prior count. All such successful returns have
the value given by round_return_sound. -/
theorem round_return_complete {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    (hm : queryValue B+roundValue B≤N) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (y : Config (4*size+1) (Wide.graphSize s z)),
      FirstExit returning inp AcceptReturn.exit (roundStart i b B.tape) w y ∧
      BoundedTrace returning inp (2*(b+1+C*W)+1) (roundStart i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨u,h⟩ := round_has_boundary A s z source d (queryValue B) i B hcap hW hs hd hp rfl hm
  obtain ⟨w,hr,hb⟩ := (returned_boundary_iff controller inp siteNoAccept 0
    (siteStart 0 i b B.tape) (by simp [siteStart]) (AcceptReturn.saved u)).mpr ⟨u,h,rfl⟩
  exact ⟨w,_,hr,hb⟩

/-- Starting with a full ordinal and zero fresh count, the computed
total is literally the cardinality of the next reachability layer. -/
theorem round_next_total {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    (hm : queryValue B=N) (hc : roundValue B=0)
    {w : List (Fin 2)} {y : Config (4*size+1) (Wide.graphSize s z)}
    (h : FirstExit returning (Wide.graphInput (Wide.graphArc A) s z) AcceptReturn.exit
      (roundStart i b B.tape) w y)
    (hb : BoundedTrace returning (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (roundStart i b B.tape) w) :
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W), y=roundDone j b V.tape ∧
      roundValue V=(layer (Wide.graphDelta A) source (d+1)).card ∧ Keeps B V := by
  obtain ⟨j,V,he,hn,hk⟩ := round_return_sound A s z source d i B hcap hW hs hd hp (by simp [hm,hc]) h hb
  exact ⟨j,V,he,by simpa [hm,hc,remaining_all] using hn,hk⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.Round
