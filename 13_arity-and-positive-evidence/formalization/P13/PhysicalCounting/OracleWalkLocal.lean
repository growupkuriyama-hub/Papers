import P13.PhysicalCounting.OracleWalkController
import P13.PhysicalCounting.TwoTrackCommandRefinement

/-! Recover bounded unpadded command traces from the padded walk
dispatcher. Deterministic calls have their exhibited first exit
for every choice stream, and cannot accept directly. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def blockAt {q n : ℕ} (M : Source q 2) (b : ℕ) (t : ℕ→Symbol) : Config q n :=
  alignedAt M.initial 0 (b+1) t

def oracleWalkAt {C n : ℕ} (L : OracleWalkLayout C) (p : Fin 4) (b : ℕ)
    (t : ℕ→Symbol) : Config L.control n :=
  blockAt ((oracleWalkDriver L).cmd p) b t

theorem blockAt_pad {q Q n : ℕ} (M : Source q 2) (h : q≤Q) (b : ℕ) (t : ℕ→Symbol) :
    blockAt (pad h M) b t = mapConfig (Fin.castLE h) (blockAt M b t : Config q n) := rfl

theorem walk_call_unpack {C n cap : ℕ} (L : OracleWalkLayout C) (x : Fin n→Bool)
    (p : Fin 4) (b : ℕ) (t : ℕ→Symbol) (r : Result 4 L.control n) (cost : ℕ)
    (h : Call (oracleWalkDriver L) x cap p (oracleWalkAt L p b t) r cost) :
    ∃ v w a, FirstExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t) w v ∧
      BoundedTrace (L.block p).source x cap (blockAt (L.block p).source b t) w ∧
      CommandLoop.resume (oracleWalkDriver L) x p (mapConfig (Fin.castLE (L.block_fits p)) v) a=r := by
  obtain ⟨u,w,a,hE,hB,hR,_⟩ := h
  let B := L.block p
  let fits := L.block_fits p
  change BoundedTrace (pad fits B.source) x cap (mapConfig (Fin.castLE fits) (blockAt B.source b t)) w at hB
  have he : (oracleWalkDriver L).exit p=padExit B.exit := by
    funext q
    exact pad_returned_isSome _ q
  rw [he] at hE
  change FirstExit (pad fits B.source) x (padExit B.exit)
    (mapConfig (Fin.castLE fits) (blockAt B.source b t)) w u at hE
  obtain ⟨v,rfl,hv⟩ := pad_first_inverse fits B.source x B.exit _ _ _ hE
  exact ⟨v,w,a,hv,(pad_bounded_iff fits B.source x _ _).mp hB,hR⟩

theorem walk_call_pack {C n cap : ℕ} (L : OracleWalkLayout C) (x : Fin n→Bool)
    (p : Fin 4) (b : ℕ) (t : ℕ→Symbol) (v : Config (L.block p).controls n) (w : List (Fin 2))
    (a : Fin 2)
    (hE : FirstExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t) w v)
    (hB : BoundedTrace (L.block p).source x cap (blockAt (L.block p).source b t) w) :
    Call (oracleWalkDriver L) x cap p (oracleWalkAt L p b t)
      (CommandLoop.resume (oracleWalkDriver L) x p (mapConfig (Fin.castLE (L.block_fits p)) v) a)
      (w.length+1) := by
  let B := L.block p
  let fits := L.block_fits p
  refine ⟨mapConfig (Fin.castLE fits) v,w,a,?_,?_,rfl,rfl⟩
  · have he : (oracleWalkDriver L).exit p=padExit B.exit := by
      funext q
      exact pad_returned_isSome _ q
    rw [he]
    exact pad_first fits B.source x B.exit hE
  · exact (pad_bounded_iff fits B.source x _ _).mpr hB

theorem walk_before_unpack {C n : ℕ} (L : OracleWalkLayout C) (x : Fin n→Bool)
    (p : Fin 4) (b : ℕ) (t : ℕ→Symbol) (w : List (Fin 2))
    (h : BeforeExit ((oracleWalkDriver L).cmd p) x ((oracleWalkDriver L).exit p)
      (oracleWalkAt L p b t) w none) :
    BeforeExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t) w none := by
  let B := L.block p
  let fits := L.block_fits p
  have he : (oracleWalkDriver L).exit p=padExit B.exit := by
    funext q
    exact pad_returned_isSome _ q
  rw [he] at h
  change BeforeExit (pad fits B.source) x (padExit B.exit)
    (mapConfig (Fin.castLE fits) (blockAt B.source b t)) w none at h
  generalize hz : blockAt B.source b t = s at h ⊢
  clear hz
  induction w generalizing s with
  | nil =>
    rcases s with _|(_|⟨_,_,_,_⟩)
    · exact .nil _
    · cases h
    · cases h
  | cons a w ih =>
    cases h with
    | cons hf hh =>
      rw [pad_step] at hh
      exact .cons (by simpa only [pad_atExit] using hf) (ih _ hh)

def compareBlock {C : ℕ} (a d : Fin C) : Block 2 2 :=
  arithmeticBlock ⟨.compare,a,d,false⟩

def compareAtEnd {C n : ℕ} (f : Bool) (b : ℕ) (t : ℕ→Symbol) :
    Config (Wide.size C) n :=
  Wide.active (Wide.done f) 0 b t

theorem compare_block_returned {C : ℕ} (a d : Fin C) (f : Bool) :
    (compareBlock a d).returned ((Wide.codec C).symm (Wide.done f))=some (flagLabel f) := by
  change (Wide.doneFlag ((Wide.codec C).symm (Wide.done f))).map flagLabel=_
  rw [Wide.flag_done]
  rfl

theorem compare_block_trace {C n : ℕ} (a d : Fin C) (x : Fin n→Bool) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let B := compareBlock a d
    let flag := decide (value (column a ws)≠value (column d ws))
    ∃ w, w.length≤4*(C*ws.length)+2 ∧
      FirstExit B.source x B.exit (blockAt B.source b t) w (compareAtEnd flag b t) ∧
      BoundedTrace B.source x (b+1+C*ws.length) (blockAt B.source b t) w := by
  obtain ⟨as,hLen,hBound,hExit⟩ := register_equal_first a d x 0 b t ws hl hw hr
  obtain ⟨he,hB⟩ := hExit.singleChoice hBound (0 : Fin 2)
  have hStop : (compareBlock a d).exit=Wide.exit := by
    funext pc
    unfold Block.exit
    change ((Wide.doneFlag pc).map flagLabel).isSome=(Wide.doneFlag pc).isSome
    cases Wide.doneFlag pc <;> rfl
  rw [←hStop] at he
  exact ⟨List.replicate as.length 0,by simpa using hLen,he,hB⟩

theorem compare_block_blind {C n : ℕ} (a d : Fin C) (x : Fin n→Bool)
    (p : Config (compareBlock a d).controls n) (v w : Fin 2) :
    TwoTrack.step (compareBlock a d).source x p v=TwoTrack.step (compareBlock a d).source x p w := by
  rcases p with _|(_|⟨_,_,_,_⟩) <;> rfl

theorem tick_block_blind {C n : ℕ} (L : OracleWalkLayout C) (x : Fin n→Bool)
    (p : Config L.tickBlock.controls n) (v w : Fin 2) :
    TwoTrack.step L.tickBlock.source x p v=TwoTrack.step L.tickBlock.source x p w := by
  rcases p with _|(_|⟨_,_,_,_⟩) <;> rfl

theorem tick_block_exit {C : ℕ} (L : OracleWalkLayout C) : L.tickBlock.exit=L.tick.stop := by
  funext pc
  change (if L.tick.stop pc then some (0 : Fin 2) else none).isSome=L.tick.stop pc
  cases L.tick.stop pc <;> rfl

end P13.Diagnostics.Indexed.PhysicalAdapter
