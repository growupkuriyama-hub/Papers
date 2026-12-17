import P11.TwoTrackCensusReturn

/-! Low-level returned-bank refinement for the checked physical
survey. This exposes the real bank at arithmetic and inclusion
boundaries, to be assembled by BoundaryRun.invariant. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem from_padded_return {n k : ℕ} (q : Query) (want : Bool)
    (inp : Fin n → Bool) (p : Fin 4) (x : Config (block q p).controls n)
    {w : List (Fin 2)} {u : Config (ctl q) n}
    (h : FirstExit ((driver q want).cmd p) inp ((driver q want).exit p)
      (mapConfig (Fin.castLE (fits q p)) x) w u)
    (hs : BoundedTrace ((driver q want).cmd p) inp k (mapConfig (Fin.castLE (fits q p)) x) w) :
    ∃ y, u=mapConfig (Fin.castLE (fits q p)) y ∧
      FirstExit (block q p).source inp (block q p).exit x w y ∧
      BoundedTrace (block q p).source inp k x w := by
  have he : (driver q want).exit p=padExit (block q p).exit := by
    funext j
    exact pad_returned_isSome (block q p).returned j
  rw [he] at h
  change FirstExit (pad (fits q p) (block q p).source) inp (padExit (block q p).exit) _ _ _ at h
  obtain ⟨y,hu,hf⟩ := pad_first_inverse (fits q p) (block q p).source inp (block q p).exit _ _ _ h
  change BoundedTrace (pad (fits q p) (block q p).source) inp k
    (mapConfig (Fin.castLE (fits q p)) x) w at hs
  exact ⟨y,hu,hf,(pad_bounded_iff (fits q p) _ _ _ _).mp hs⟩

theorem arithmetic_bank_at_return {n N b W k : ℕ} (q : Query) (want : Bool)
    (inp : Fin n → Bool) (p : Fin 4) (op : Wide.Command slots) (he : block q p=arith op)
    (i : Fin (n+2)) (B : Bank N b W) (hz : ev zero≠op.dst) (hd : ev dim≠op.dst)
    {w : List (Fin 2)} {u : Config (ctl q) n}
    (h : FirstExit ((driver q want).cmd p) inp ((driver q want).exit p)
      (start q want p i b B.tape) w u)
    (hs : BoundedTrace ((driver q want).cmd p) inp k (start q want p i b B.tape) w) :
    ∃ V : Bank N b W, u=arithOut q p op he (op.effect B.rows).1 i b V.tape ∧
      V.rows=(op.effect B.rows).2 ∧ (∀ j, j≠op.dst → column j V.rows=column j B.rows) := by
  let x : Config (block q p).controls n := some (some ((block q p).source.initial,i,2*(b+1),B.tape))
  obtain ⟨y,hu,hf,hb⟩ := from_padded_return q want inp p x h hs
  have ht (R : Block 2 2) (hR : R=arith op)
      (x y : Config R.controls n)
      (hx : x=some (some (R.source.initial,i,2*(b+1),B.tape)))
      (hf : FirstExit R.source inp R.exit x w y)
      (hb : BoundedTrace R.source inp k x w) :
      ∃ V : Bank N b W,
        y=(hR.symm ▸ (censusArithResult (op.effect B.rows).1 i b V.tape : Config (arith op).controls n)) ∧
        V.rows=(op.effect B.rows).2 ∧ (∀ j, j≠op.dst → column j V.rows=column j B.rows) := by
    subst R x
    have hx : (arith op).exit=Wide.exit (C:=slots) := arithmeticBlock_exit op
    rw [hx] at hf
    have hh := (return_only_first_exit_iff op.macro inp (Wide.exit (C:=slots)) _ _ _).mp ⟨hf,hb⟩
    exact census_arithmetic_first_return inp i B op hz hd hh.1
  obtain ⟨V,hv,hrows,hkeep⟩ := ht (block q p) he x y rfl hf hb
  refine ⟨V,?_,hrows,hkeep⟩
  rw [hu,hv]
  rfl

theorem inclusion_bank_at_return {N b W k : ℕ} (q : Query) (want : Bool)
    (A : Fin N → Fin N → Bool) (s z source goal query : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (depth : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hsrc : value (column sourceSlot B.rows)=source.val) (hx : value (column indexSlot B.rows)=goal.val)
    (hy : value (column querySlot B.rows)=query.val) (hd : value (column depthSlot B.rows)=depth)
    (hfit : value (column countSlot B.rows)+1<2^W)
    {w : List (Fin 2)} {u : Config (ctl q) (Wide.graphSize s z)}
    (h : FirstExit ((driver q want).cmd 1) (Wide.graphInput (Wide.graphArc A) s z)
      ((driver q want).exit 1) (start q want 1 i b B.tape) w u)
    (hs : BoundedTrace ((driver q want).cmd 1) (Wide.graphInput (Wide.graphArc A) s z) (2*k+1)
      (start q want 1 i b B.tape) w) :
    Walk (Wide.graphDelta A) goal depth source ∧
      ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
        u=mapConfig (Fin.castLE (fits q 1)) (q.rememberDone (q.observe A goal query) j b V.tape) ∧
        value (column countSlot V.rows)=value (column countSlot B.rows)+1 ∧
        V.found=(q.observe A goal query || B.found) ∧
        (∀ p, od p≠countSlot → od p≠flagSlot → column (od p) V.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨y,hu,hf,hb⟩ := from_padded_return q want inp 1 (q.rememberStart i b B.tape) h hs
  have he : (block q 1).exit=q.rememberExit := by
    change (includeBlock q).exit=q.rememberExit
    funext p
    cases hx : q.rememberExit p <;> simp [Block.exit,includeBlock,hx]
  rw [he] at hf
  have hh := (return_only_first_exit_iff q.rememberInclude inp q.rememberExit _ _ w).mp ⟨hf,hb⟩
  obtain ⟨hw,j,V,rfl,hc,hf,hcols⟩ := remembered_include_sound q A s z source goal query i B depth
    hk hcap hW hsrc hx hy hd hfit hh.1 hh.2
  exact ⟨hw,j,V,hu,hc,hf,hcols⟩

private theorem dec_dispatch {n : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    resume (driver q want) inp 0 (arithOut q 0 decrementIndex (block_dec q) f i b t) a =
      .regular (if f then 2 else if a=0 then 0 else 1)
        (start q want (if f then 2 else if a=0 then 0 else 1) i b t) := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [arithOut,driver,blocks,resume,arith,arithmeticBlock,censusArithResult,Wide.active,
    mapConfig,branch,move,moveNat,start,flagLabel,hpos]

private theorem incl_dispatch {n : ℕ} (q : Query) (want f : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    resume (driver q want) inp 1
      (mapConfig (Fin.castLE (fits q 1)) (q.rememberDone f i b t)) a=.regular 0 (start q want 0 i b t) := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [driver,blocks,resume,includeBlock,Query.rememberDone,flagControlDone,
    rememberedPC,mapConfig,rightPC,leftPC,Query.rememberExit,finalExit,flagControlExit,
    setFromOddExit,Wide.exit,branch,move,moveNat,start,hpos]

private theorem cmp_dispatch {n : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    resume (driver q want) inp 2 (arithOut q 2 compareCount (block_cmp q) f i b t) a =
      if f then .reject else .regular 3 (start q want 3 i b t) := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [arithOut,driver,blocks,resume,arith,arithmeticBlock,censusArithResult,Wide.active,
    mapConfig,branch,move,moveNat,start,flagLabel,hpos]

private theorem flag_dispatch {n : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (f : Bool) (a : Fin 2) :
    resume (driver q want) inp 3 (arithOut q 3 testFound (block_flag q) f i b t) a =
      if f=(!want) then .accept else .reject := by
  cases f <;> cases want <;> simp [arithOut,driver,blocks,resume,arith,arithmeticBlock,
    censusArithResult,Wide.active,mapConfig,branch,flagLabel]

/-- Caller columns live through the entire checked scan. The index,
count and found columns are local to it. -/
def Protected {N b W : ℕ} (B V : Bank N b W) : Prop :=
  ∀ p : Fin slots, p≠indexSlot → p≠countSlot → p≠flagSlot → (∃ j, p=od j) →
    column p V.rows=column p B.rows

theorem Protected.refl {N b W : ℕ} (B : Bank N b W) : Protected B B :=
  fun _ _ _ _ _ => rfl

theorem Protected.trans {N b W : ℕ} {B V D : Bank N b W}
    (h : Protected B V) (h' : Protected V D) : Protected B D :=
  fun p a b c d => (h' p a b c d).trans (h p a b c d)

theorem count_comparison_preserves (rs : List (Wide.Row slots)) (p : Fin slots) :
    column p (compareCount.effect rs).2=column p rs := by
  by_cases h : p=priorSlot
  · subst p
    change column priorSlot (Wide.evaluate .compare countSlot priorSlot false rs).2=_
    rw [Wide.eval_destination,Register.compare_preserves,Wide.right_pair]
  · exact Wide.other_column _ _ _ _ _ _ h

def ordinalCount {N b W : ℕ} (B : Bank N b W) : ℕ :=
  value (column indexSlot B.rows)+value (column countSlot B.rows)

/-- The literal bank at every accepted return preserves source,
depth, query, prior layer total and outer counters. This is the
universal frame used by the outer census round, independent of the
accepted choice word or the query mode. -/
theorem protected_at_return {N b W : ℕ} (q : Query) (want : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val) (hm : ordinalCount B≤N)
    {w : List (Fin 2)} {y : Config (4*ctl q+1) (Wide.graphSize s z)}
    (h : FirstExit (returning q want) (Wide.graphInput (Wide.graphArc A) s z) AcceptReturn.exit
      (returningStart q want 0 i b B.tape) w y)
    (ht : BoundedTrace (returning q want) (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (returningStart q want 0 i b B.tape) w) :
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      y=some (some (AcceptReturn.returnPC,j,2*b+1,V.tape)) ∧ Protected B V := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let k := 2*(b+1+C*W)+1
  obtain ⟨u,hr,rfl⟩ := (returning_boundary_iff (k:=k) q want inp 0 i b B.tape y).mp ⟨w,h,ht⟩
  let I := fun (p : Fin 4) (x : Config (ctl q) (Wide.graphSize s z)) =>
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      x=start q want p j b V.tape ∧ Protected B V ∧
      (p=0 → ordinalCount V≤N) ∧ (p=1 → ordinalCount V<N)
  let O := fun v : Config (4*ctl q) (Wide.graphSize s z) =>
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      AcceptReturn.saved v=some (some (AcceptReturn.returnPC,j,2*b+1,V.tape)) ∧ Protected B V
  have initial : I 0 (start q want 0 i b B.tape) :=
    ⟨i,B,rfl,Protected.refl B,fun _ => hm,fun h => (by decide : (0 : Fin 4)≠1) h |>.elim⟩
  apply hr.invariant (I:=I) (O:=O) _ _ initial
  · intro p x t v a p' x' hi hf hb hres
    obtain ⟨j,V,rfl,hi,h0,h1⟩ := hi
    fin_cases p
    · obtain ⟨D,hD,hrows,hc⟩ := arithmetic_bank_at_return q want inp 0 decrementIndex (block_dec q)
        j V (by decide) (by decide) hf hb
      have hK : Protected B D := hi.trans (fun p hx _ _ _ => hc p hx)
      have hpos := h0 rfl
      have hcnt : value (column countSlot D.rows)=value (column countSlot V.rows) :=
        congrArg value (hc countSlot (by decide))
      change resume (driver q want) inp 0 t a = _ at hres
      rw [hD,dec_dispatch] at hres
      by_cases hz : (decrementIndex.effect V.rows).1=true
      · rw [if_pos hz] at hres
        injection hres with he₁ he₂
        subst p'
        exact ⟨j,D,he₂.symm,hK,fun he => by simp_all,fun he => by simp_all⟩
      · have hf' : (decrementIndex.effect V.rows).1=false := by simpa using hz
        have hine : value (column indexSlot D.rows)+1=value (column indexSlot V.rows) := by
          rw [hrows]
          exact index_decrement V.rows V.zeroed hf'
        have hless : ordinalCount D<N := by
          unfold ordinalCount at *
          omega
        by_cases ha : a=0
        · simp only [hf',Bool.false_eq_true,if_false,if_pos ha] at hres
          injection hres with he₁ he₂
          subst p'
          exact ⟨j,D,he₂.symm,hK,fun _ => by omega,fun he => by simp_all⟩
        · simp only [hf',Bool.false_eq_true,if_false,if_neg ha] at hres
          injection hres with he₁ he₂
          subst p'
          exact ⟨j,D,he₂.symm,hK,fun he => by simp_all,fun _ => hless⟩
    · have hz := h1 rfl
      have hindex : value (column indexSlot V.rows)<N := by unfold ordinalCount at hz; omega
      let goal : Fin N := ⟨value (column indexSlot V.rows),hindex⟩
      have hfit : value (column countSlot V.rows)+1<2^W := by
        have hN : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
        unfold ordinalCount at hz
        omega
      have hVs : value (column sourceSlot V.rows)=source.val :=
        (congrArg value (hi _ (by decide) (by decide) (by decide) ⟨0,rfl⟩)).trans hs
      have hVd : value (column depthSlot V.rows)=depth :=
        (congrArg value (hi _ (by decide) (by decide) (by decide) ⟨1,rfl⟩)).trans hd
      have hVy : value (column querySlot V.rows)=query.val :=
        (congrArg value (hi _ (by decide) (by decide) (by decide) ⟨5,rfl⟩)).trans hy
      obtain ⟨_,j',D,hD,hcnt,_,hp⟩ := inclusion_bank_at_return q want A s z source goal query j V
        depth le_rfl hcap hW hVs rfl hVy hVd hfit hf hb
      have hin : value (column indexSlot D.rows)=value (column indexSlot V.rows) :=
        congrArg value (hp 2 (by decide) (by decide))
      have hK : Protected B D := hi.trans (by
        intro p _ ha hb hh
        obtain ⟨j',hj⟩ := hh
        subst p
        exact hp j' ha hb)
      change resume (driver q want) inp 1 t a = _ at hres
      rw [hD,incl_dispatch] at hres
      injection hres with he₁ he₂
      subst p'
      have hle : ordinalCount D≤N := by unfold ordinalCount at *; omega
      exact ⟨j',D,he₂.symm,hK,fun _ => hle,fun he => by simp_all⟩
    · obtain ⟨D,hD,hrows,_⟩ := arithmetic_bank_at_return q want inp 2 compareCount (block_cmp q) j V
        (by decide) (by decide) hf hb
      have hK : Protected B D := hi.trans (fun p _ _ _ _ => by rw [hrows,count_comparison_preserves])
      change resume (driver q want) inp 2 t a = _ at hres
      rw [hD,cmp_dispatch] at hres
      split at hres
      · contradiction
      · injection hres with he₁ he₂
        subst p'
        exact ⟨j,D,he₂.symm,hK,fun he => by simp_all,fun he => by simp_all⟩
    · obtain ⟨D,hD,_,_⟩ := arithmetic_bank_at_return q want inp 3 testFound (block_flag q) j V
        (by decide) (by decide) hf hb
      change resume (driver q want) inp 3 t a = _ at hres
      rw [hD,flag_dispatch] at hres
      split at hres <;> contradiction
  · intro p x t v a hi hf hb hres
    obtain ⟨j,V,rfl,hi,_,_⟩ := hi
    fin_cases p
    · obtain ⟨D,hD,_,_⟩ := arithmetic_bank_at_return q want inp 0 decrementIndex (block_dec q) j V
        (by decide) (by decide) hf hb
      change resume (driver q want) inp 0 t a = _ at hres
      rw [hD,dec_dispatch] at hres
      contradiction
    · -- No exit label from the inclusion site can dispatch to accept.
      change resume (driver q want) inp 1 t a=Result.accept at hres
      rcases t with (_ | (_ | ⟨c,ii,jj,t⟩))
      · simp [resume] at hres
      · simp [resume] at hres
      · simp only [resume] at hres
        split at hres
        · contradiction
        · have hh (g : Fin 2) : (driver q want).branch 1 g (readInput inp ii) (t jj) a = .next 0 .stay .right := rfl
          rw [hh] at hres
          split at hres
          · split at hres <;> contradiction
          · contradiction
          · contradiction
    · obtain ⟨D,hD,_,_⟩ := arithmetic_bank_at_return q want inp 2 compareCount (block_cmp q) j V
        (by decide) (by decide) hf hb
      change resume (driver q want) inp 2 t a = _ at hres
      rw [hD,cmp_dispatch] at hres
      split at hres <;> contradiction
    · obtain ⟨D,hD,_,hcols⟩ := arithmetic_bank_at_return q want inp 3 testFound (block_flag q) j V
        (by decide) (by decide) hf hb
      have hK : Protected B D := hi.trans (fun p _ _ hz _ => hcols p hz)
      exact ⟨j,D,by rw [hD]; rfl,hK⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
