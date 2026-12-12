import P11.TwoTrackSurveyEdge

/-! A reusable command contract for the census bank. In particular,
the literal equality test observes the selected ordinal and queried
ordinal without destroying either, and leaves a control flag. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

def censusArithStart {n : ℕ} (op : Wide.Command slots) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) : Config (Wide.size slots) n :=
  Wide.active (Wide.ready op.src op.flag) i (2*(b+1)) t

def censusArithResult {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) : Config (Wide.size slots) n :=
  Wide.active (Wide.done f) i (2*b+1) t

/-- Execute one arithmetic scan, exposing its result as a reusable
live bank. The command may overwrite its destination but not the
even zero and dimension columns. -/
theorem census_arithmetic_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (op : Wide.Command slots)
    (hzero : ev zero≠op.dst) (hdim : ev dim≠op.dst) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤4*(slots*W)+3 ∧
      FirstExit op.macro inp (Wide.exit (C:=slots)) (censusArithStart op i b B.tape) w
        (censusArithResult (op.effect B.rows).1 i b V.tape) ∧
      BoundedTrace op.macro inp (2*(b+1+C*W)) (censusArithStart op i b B.tape) w ∧
      V.rows=(op.effect B.rows).2 ∧
      (∀ p, p≠op.dst → column p V.rows=column p B.rows) := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (L : ℕ) : 2*b+1+1+slots*L=2*(b+1+C*L) := by
    change 2*b+1+1+(2*C)*L=2*(b+1+C*L)
    ring
  obtain ⟨w,u,hcost,hfirst,hbound,hrows,houtside⟩ := Wide.bank_first_exit
    op.mode op.src op.dst op.flag (0 : Fin 2)
    inp i (2*b+1) B.tape B.rows B.leftPartner (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  rw [hpos] at hfirst hbound hrows
  rw [←hpos,hend,B.width] at hbound
  rw [B.width] at hcost houtside
  let ws := (op.effect B.rows).2
  have hW : ws.length=W := (Wide.eval_length ..).trans B.width
  have hkeep (p : Fin slots) (h : p≠op.dst) :
      column p ws=column p B.rows := Wide.other_column op.mode op.src op.dst p op.flag B.rows h
  let V : Bank N b W := by
    refine ⟨u,ws,hW,?_,?_,hrows,?_,?_,?_⟩
    · rw [houtside _ (.inl (by omega))]; exact B.left
    · rw [houtside _ (.inl le_rfl)]; exact B.leftPartner
    · rw [hW,houtside _ (.inr ?_)]
      · simpa only [B.width] using B.right
      · rw [←hend]
        omega
    · rw [hkeep _ hzero,B.zeroed]
    · rw [hkeep _ hdim,B.dimension]
  exact ⟨w,V,by omega,hfirst,hbound,rfl,hkeep⟩

theorem census_arithmetic_blind {n : ℕ} (inp : Fin n → Bool) (op : Wide.Command slots)
    (p : Config (Wide.size slots) n) (a d : Fin 2) :
    step op.macro inp p a=step op.macro inp p d := by
  rcases p with _ | (_ | ⟨p,i,j,t⟩) <;> rfl

theorem census_arithmetic_first_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (op : Wide.Command slots)
    (hzero : ev zero≠op.dst) (hdim : ev dim≠op.dst)
    {w : List (Fin 2)} {p : Config (Wide.size slots) n}
    (h : FirstExit op.macro inp (Wide.exit (C:=slots)) (censusArithStart op i b B.tape) w p) :
    ∃ V : Bank N b W, p=censusArithResult (op.effect B.rows).1 i b V.tape ∧
      V.rows=(op.effect B.rows).2 ∧
      (∀ p, p≠op.dst → column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,h',_,hr,hc⟩ := census_arithmetic_replay inp i B op hzero hdim
  exact ⟨V,h.same_result (census_arithmetic_blind inp op) h',hr,hc⟩

private theorem value_eq_word (xs ys : List Bool) (hl : xs.length=ys.length)
    (h : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hl' : xs.length=ys.length := by simpa using hl
      cases x <;> cases y <;> simp only [value,if_false,if_true,Bool.false_eq_true,Nat.zero_add] at h
      · rw [ih ys hl' (by omega)]
      · omega
      · omega
      · rw [ih ys hl' (by omega)]

def compareQuery : Wide.Command slots := ⟨.compare,indexSlot,querySlot,false⟩

theorem compare_query_flag (ws : List (Row slots)) :
    (compareQuery.effect ws).1 =
      ! (value (column indexSlot ws) == value (column querySlot ws)) := by
  have h : (compareQuery.effect ws).1=false ↔
      value (column indexSlot ws)=value (column querySlot ws) := by
    change (Wide.evaluate .compare indexSlot querySlot false ws).1=false ↔ _
    rw [Wide.compare_flag]
    simp only [true_and]
    exact ⟨congrArg value,value_eq_word _ _ (by simp [column])⟩
  cases hf : (compareQuery.effect ws).1 <;> simp_all

theorem compare_query_columns (ws : List (Row slots)) (p : Fin slots) :
    column p (compareQuery.effect ws).2=column p ws := by
  by_cases h : p=querySlot
  · subst p
    change column querySlot (Wide.evaluate .compare indexSlot querySlot false ws).2=_
    rw [Wide.eval_destination,Register.compare_preserves,Wide.right_pair]
  · exact Wide.other_column _ _ _ _ _ _ h

/-- The physical equality command returns with the complement of
the equality bit (the ALU convention) and preserves every column. -/
theorem census_equality_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (x y : Fin N)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤4*(slots*W)+3 ∧
      FirstExit compareQuery.macro inp (Wide.exit (C:=slots)) (censusArithStart compareQuery i b B.tape) w
        (censusArithResult (!(x==y)) i b V.tape) ∧
      BoundedTrace compareQuery.macro inp (2*(b+1+C*W)) (censusArithStart compareQuery i b B.tape) w ∧
      (∀ p, column p V.rows=column p B.rows) := by
  obtain ⟨w,V,hl,hf,hs,hV,_⟩ := census_arithmetic_replay inp i B compareQuery (by decide) (by decide)
  have h : (x.val==y.val)=(x==y) := by
    by_cases hh : x=y
    · subst y; simp
    · have hv : x.val≠y.val := fun h' => hh (Fin.ext h')
      simp [hh,hv]
  rw [compare_query_flag,hx,hy,h] at hf
  exact ⟨w,V,hl,hf,hs,fun p => by rw [hV,compare_query_columns]⟩

theorem census_equality_first_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (x y : Fin N)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val)
    {w : List (Fin 2)} {p : Config (Wide.size slots) n}
    (h : FirstExit compareQuery.macro inp (Wide.exit (C:=slots)) (censusArithStart compareQuery i b B.tape) w p) :
    ∃ V : Bank N b W, p=censusArithResult (!(x==y)) i b V.tape ∧
      (∀ p, column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,h',_,hc⟩ := census_equality_replay inp i B x y hx hy
  exact ⟨V,h.same_result (census_arithmetic_blind inp compareQuery) h',hc⟩

/-- Subtracting a column from itself with the incoming borrow set
writes all ones. It is a width-independent, idempotent "set true".
No interpretation of the old destination value is required. -/
def setFound : Wide.Command slots := ⟨.subtract,flagSlot,flagSlot,true⟩

theorem set_found_value (ws : List (Row slots)) :
    (setFound.effect ws).1=true ∧ value (column flagSlot (setFound.effect ws).2)+1=2^ws.length := by
  have hh := Wide.subtract_value flagSlot flagSlot true ws
  change value (column flagSlot (setFound.effect ws).2)+value (column flagSlot ws)+
    Register.bit true = value (column flagSlot ws)+2^ws.length*Register.bit (setFound.effect ws).1 at hh
  cases hf : (setFound.effect ws).1 with
  | false => simp [hf,Register.bit] at hh; omega
  | true =>
    refine ⟨rfl,?_⟩
    simp [hf,Register.bit] at hh
    omega

theorem set_found_positive {N b W : ℕ} (B : Bank N b W) (hW : 0<W) :
    0<value (column flagSlot (setFound.effect B.rows).2) := by
  have h := (set_found_value B.rows).2
  rw [B.width] at h
  have hp : 1<2^W := Nat.one_lt_pow (by omega) (by decide)
  omega

/-- Exact physical first returns of the persistent flag write. -/
theorem census_set_found_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (hW : 0<W) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤4*(slots*W)+3 ∧
      FirstExit setFound.macro inp (Wide.exit (C:=slots)) (censusArithStart setFound i b B.tape) w
        (censusArithResult true i b V.tape) ∧
      BoundedTrace setFound.macro inp (2*(b+1+C*W)) (censusArithStart setFound i b B.tape) w ∧
      0<value (column flagSlot V.rows) ∧
      (∀ p, p≠flagSlot → column p V.rows=column p B.rows) := by
  obtain ⟨w,V,hl,hf,hs,hV,hc⟩ := census_arithmetic_replay inp i B setFound (by decide) (by decide)
  rw [(set_found_value B.rows).1] at hf
  exact ⟨w,V,hl,hf,hs,by rw [hV]; exact set_found_positive B hW,hc⟩

theorem census_set_found_first_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (hW : 0<W)
    {w : List (Fin 2)} {p : Config (Wide.size slots) n}
    (h : FirstExit setFound.macro inp (Wide.exit (C:=slots)) (censusArithStart setFound i b B.tape) w p) :
    ∃ V : Bank N b W, p=censusArithResult true i b V.tape ∧
      0<value (column flagSlot V.rows) ∧
      (∀ p, p≠flagSlot → column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,h',_,hv,hc⟩ := census_set_found_replay inp i B hW
  exact ⟨V,h.same_result (census_arithmetic_blind inp setFound) h',hv,hc⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
