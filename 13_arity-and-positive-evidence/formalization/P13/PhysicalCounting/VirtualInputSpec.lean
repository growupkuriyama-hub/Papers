import P13.Proposition92Core
import Mathlib.Data.Nat.Log

/-! A virtual input is supplied by rerunning a total deterministic
writer while counting its emissions and retaining only one requested
bit. This file proves the data contract and the logarithmic size of
the counters. It does not yet compile the rerun to tape instructions. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack.WriteOnlyOutput

/-- No output prefix is a component of the cursor state. -/
structure Cursor where
  count : ℕ
  hit : Option Bool
  deriving DecidableEq, Repr

def Cursor.empty : Cursor := ⟨0,none⟩

def Cursor.observe (target : ℕ) (s : Cursor) : Option Bool→Cursor
  | none => s
  | some bit => ⟨s.count+1,if target=s.count then some bit else s.hit⟩

def foldCursor {C D : Type*} (step : C→D→C) (emit : C→D→Option Bool)
    (target : ℕ) (c : C) (s : Cursor) : List D→Cursor
  | [] => s
  | a::as => foldCursor step emit target (step c a) (s.observe target (emit c a)) as

def Cursor.matches (s : Cursor) (target : ℕ) (pref : List Bool) : Prop :=
  s.count=pref.length ∧ s.hit=pref[target]?

private theorem observe_matches {s : Cursor} {target : ℕ} {pref : List Bool}
    (h : s.matches target pref) (a : Option Bool) :
    (s.observe target a).matches target (pref++a.toList) := by
  cases a with
  | none => simpa [Cursor.observe] using h
  | some v =>
    obtain ⟨hc,hh⟩ := h
    refine ⟨by simp [Cursor.observe,hc],?_⟩
    change (if target=s.count then some v else s.hit)=(pref++[v])[target]?
    rw [hc,hh]
    by_cases hl : target<pref.length
    · rw [if_neg (by omega),List.getElem?_append_left hl]
    · rw [List.getElem?_append_right (by omega)]
      rw [List.getElem?_eq_none (by omega : pref.length≤target)]
      by_cases he : target=pref.length
      · simp [he]
      · have hpos : 1≤target-pref.length := by omega
        rw [if_neg he,List.getElem?_eq_none (by simpa only [List.length_singleton] using hpos)]

theorem fold_cursor_matches {C D : Type*} (step : C→D→C) (emit : C→D→Option Bool)
    (target : ℕ) (c : C) (s : Cursor) (pref : List Bool) (as : List D)
    (h : s.matches target pref) :
    (foldCursor step emit target c s as).matches target (pref++emission step emit c as) := by
  induction as generalizing c s pref with
  | nil => simpa [foldCursor,emission] using h
  | cons a as ih =>
    simpa only [foldCursor,emission,List.append_assoc] using
      ih (step c a) (s.observe target (emit c a)) (pref++(emit c a).toList)
        (observe_matches h (emit c a))

theorem fold_cursor_exact {C D : Type*} (step : C→D→C) (emit : C→D→Option Bool)
    (target : ℕ) (c : C) (as : List D) :
    (foldCursor step emit target c .empty as).matches target (emission step emit c as) := by
  simpa only [List.nil_append] using fold_cursor_matches step emit target c .empty [] as ⟨rfl,rfl⟩

def Cursor.inputSymbol (s : Cursor) (head : ℕ) : InputSymbol :=
  if head=0 then .leftEnd else if head≤s.count then .bit (s.hit.getD false) else .rightEnd

/-- One-based machine positions become zero-based output addresses;
the left end wins for position zero, even when the output is empty. -/
theorem cursor_input_of_matches {s : Cursor} {out : List Bool} (i : Fin (out.length+2))
    (h : s.matches (i.val-1) out) :
    s.inputSymbol i.val=readInput (listInput out) i := by
  obtain ⟨hc,hh⟩ := h
  unfold Cursor.inputSymbol readInput
  by_cases hz : i.val=0
  · simp [hz]
  · rw [if_neg hz,dif_neg hz,hc]
    by_cases hl : i.val≤out.length
    · rw [if_pos hl,dif_pos hl,hh]
      rfl
    · rw [if_neg hl,dif_neg hl]

theorem emission_length_le {C D : Type*} (step : C→D→C) (emit : C→D→Option Bool)
    (c : C) (as : List D) : (emission step emit c as).length≤as.length := by
  induction as generalizing c with
  | nil => simp [emission]
  | cons a as ih =>
    simp only [emission,List.length_append,List.length_cons]
    have h : (emit c a).toList.length≤1 := by cases emit c a <;> simp
    have h' := ih (step c a)
    omega

/-- The extra bit allows the right end as well as all emitted-bit
addresses to be stored without wraparound. -/
def replayWidth (control slope shift N : ℕ) : ℕ :=
  control+inputBits N+2*(slope*inputBits N+(shift+1))+3

theorem size_lt_replayCapacity (q slope shift N : ℕ) :
    size q N (slope*inputBits N+shift) < 2^(replayWidth q slope shift N) := by
  have hq : q≤2^q := Nat.le_of_lt (Nat.lt_two_pow_self (n:=q))
  have h := size_bit_bound q N (slope*inputBits N+shift) (inputBits N) slope (shift+1) q
    hq (inputBits_covers N) (by omega)
  unfold replayWidth
  rw [show q+inputBits N+2*(slope*inputBits N+(shift+1))+3 =
    (q+inputBits N+2*(slope*inputBits N+(shift+1))+2)+1 by omega,pow_succ]
  have hp : 0 < (2:ℕ)^(q+inputBits N+2*(slope*inputBits N+(shift+1))+2) := by positivity
  omega

theorem deterministic_total_output {q slope shift N : ℕ} (W : BinaryWriter q 1) (x : Fin N→Bool)
    (hB : ∀ as, Within W.machine x (slope*inputBits N+shift) (unboundedStart W.machine) as)
    (hT : ∃ as, read (unboundedStep W.machine x) (unboundedStart W.machine) as=none) :
    ∃ a out,
      read (unboundedStep W.machine x) (unboundedStart W.machine) a=none ∧
      emission (unboundedStep W.machine x) (W.outputAt x) (unboundedStart W.machine) a=out ∧
      a.length+1≤size q N (slope*inputBits N+shift) ∧
      out.length+1 < 2^(replayWidth q slope shift N) ∧
      (∀ b, read (unboundedStep W.machine x) (unboundedStart W.machine) b=none →
        emission (unboundedStep W.machine x) (W.outputAt x) (unboundedStart W.machine) b=out) := by
  obtain ⟨b,hb⟩ := hT
  obtain ⟨a,hL,_,ha,hout⟩ := deterministic_short_output W x (hB b) hb rfl
  refine ⟨a,_,ha,hout,hL,?_,?_⟩
  · have hE := emission_length_le (unboundedStep W.machine x) (W.outputAt x) (unboundedStart W.machine) a
    rw [hout] at hE
    exact (Nat.succ_le_succ hE).trans_lt (hL.trans_lt (size_lt_replayCapacity q slope shift N))
  · intro b hb
    exact (deterministic_success_output_unique W x _ b a hb ha).trans hout

theorem downstream_inputBits_bound {N len q slope shift : ℕ}
    (hl : len+1 < 2^(replayWidth q slope shift N)) :
    inputBits len ≤ replayWidth q slope shift N := by
  exact Nat.succ_le_of_lt ((Nat.log2_lt (by omega : len+1≠0)).mpr hl)

theorem replay_width_affine (q slope shift N : ℕ) :
    replayWidth q slope shift N = (2*slope+1)*inputBits N+(q+2*shift+5) := by
  unfold replayWidth
  ring


theorem prefix_cursor_capacity {C D : Type*} (step : C→D→C) (emit : C→D→Option Bool)
    (target : ℕ) (c : C) (a b : List D) {W : ℕ}
    (h : (emission step emit c (a++b)).length+1<2^W) :
    (foldCursor step emit target c .empty a).count+1<2^W := by
  have hc := (fold_cursor_exact step emit target c a).1
  rw [emission_append,List.length_append] at h
  omega

/-- The common interface for either kind of downstream machine.
Its input, every requested ordinal, and its own declared work
capacity have affine-logarithmic counters on the original input.
The output is characterized by a single successful trace, though
the cursor never stores the emitted prefix. -/
theorem transducer_feeder_capacity {P Q : List Bool→Prop} (h : FixedLogspaceTransducer P Q) :
    ∃ q slope shift : ℕ, ∃ W : BinaryWriter q 1,
      ∀ input : List Bool, ∃ a out,
        let x := listInput input
        let k := slope*inputBits input.length+shift
        let init := unboundedStart W.machine
        (∀ bs, Within W.machine x k init bs) ∧
        read (unboundedStep W.machine x) init a=none ∧
        a.length+1≤size q input.length k ∧
        emission (unboundedStep W.machine x) (W.outputAt x) init a=out ∧
        (Q out ↔ P input) ∧
        out.length+1 < 2^(replayWidth q slope shift input.length) ∧
        (∀ i : Fin (out.length+2),
          (foldCursor (unboundedStep W.machine x) (W.outputAt x) (i.val-1) init .empty a).inputSymbol i.val
            = readInput (listInput out) i) ∧
        (∀ a' b, a=a'++b → ∀ z,
          (foldCursor (unboundedStep W.machine x) (W.outputAt x) z init .empty a').count+1
            < 2^(replayWidth q slope shift input.length)) ∧
        (∀ d e : ℕ, d*inputBits out.length+e ≤
          (d*(2*slope+1))*inputBits input.length+(d*(q+2*shift+5)+e)) := by
  obtain ⟨q,slope,shift,W,hW⟩ := h
  refine ⟨q,slope,shift,W,?_⟩
  intro input
  obtain ⟨a,out,hA,hE,hL,hBound,_⟩ := deterministic_total_output W (listInput input) (hW input).1 (hW input).2.1
  refine ⟨a,out,(hW input).1,hA,hL,hE,?_,hBound,?_,?_,?_⟩
  · rw [←hE]; exact (hW input).2.2 a hA
  · intro i
    have he := fold_cursor_exact (unboundedStep W.machine (listInput input))
      (W.outputAt (listInput input)) (i.val-1) (unboundedStart W.machine) a
    rw [hE] at he
    exact cursor_input_of_matches i he
  · intro a' b he z
    rw [he] at hE
    exact prefix_cursor_capacity _ _ z _ a' b (by rwa [hE])
  · intro d e
    calc
      d*inputBits out.length+e ≤ d*replayWidth q slope shift input.length+e :=
        Nat.add_le_add_right (Nat.mul_le_mul_left d (downstream_inputBits_bound hBound)) e
      _ = _ := by rw [replay_width_affine]; ring

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
