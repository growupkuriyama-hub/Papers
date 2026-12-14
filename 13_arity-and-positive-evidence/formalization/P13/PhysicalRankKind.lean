import P13.PhysicalHeadEquality
import P13.PackedOrdinalStep

/-! Recognize the reserved accepting and rejecting ordinals on the
physical tape without destroying the register. This determines
whether an active-ordinal unpacking call is legal. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

inductive RankKind where
  | accepting
  | rejecting
  | active
  deriving DecidableEq, Inhabited

def ordinalKind (v : ℕ) : RankKind :=
  if v=0 then .accepting else if v=1 then .rejecting else .active

def caseKind (f g : Bool) : RankKind :=
  if f then (if g then .active else .rejecting) else .accepting

def decodedKind {q n k : ℕ} (p : Packed q n k) : RankKind :=
  match p with
  | none => .accepting
  | some none => .rejecting
  | some (some _) => .active

theorem packed_ordinal_kind {q n k : ℕ} (p : Fin (size q n k)) :
    ordinalKind p.val=decodedKind (packedCodec q n k p) := by
  by_cases h₀ : p.val=0
  · have he : p=acceptingRank q n k := Fin.ext h₀
    rw [he,acceptingRank_decode]
    rfl
  by_cases h₁ : p.val=1
  · have he : p=rejectingRank q n k := Fin.ext h₁
    rw [he,rejectingRank_decode]
    rfl
  simp only [ordinalKind,h₀,h₁,if_false]
  rcases he : packedCodec q n k p with _|(_|z)
  · have h := (packedCodec q n k).injective (he.trans (acceptingRank_decode q n k).symm)
    exact (h₀ (congrArg Fin.val h)).elim
  · have h := (packedCodec q n k).injective (he.trans (rejectingRank_decode q n k).symm)
    exact (h₁ (congrArg Fin.val h)).elim
  · rfl

def compareRankKind {C : ℕ} (zero one raw : Fin C) : Source (HeadEqualSize C) 1 :=
  compareHeadPair zero raw one raw

def rankKindPC {C : ℕ} (p : Fin (HeadEqualSize C)) : RankKind :=
  match finSumFinEquiv.symm p with
  | .inl _ => .rejecting
  | .inr u =>
    let (f,k) := (finProdFinEquiv (m:=2) (n:=CompareTailSize C)).symm u
    match finSumFinEquiv.symm k with
    | .inl _ => .rejecting
    | .inr z => caseKind (finTwoEquiv f) ((doneFlag z).getD true)

def rankKindConfig {C n : ℕ} (p : Config (HeadEqualSize C) n) : RankKind :=
  match p with
  | none => .accepting
  | some none => .rejecting
  | some (some (pc,_,_,_)) => rankKindPC pc

theorem rank_kind_return {C n : ℕ} (f g : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    rankKindConfig (compareHeadOutcome (C:=C) f g i b t)=caseKind f g := by
  simp [rankKindConfig,compareHeadOutcome,mapConfig,framePC,rankKindPC,rightPC,Wide.active]

theorem rank_kind_first {C n : ℕ} (zero one raw : Fin C) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hOne : value (column one ws)=1)
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let n := value (column raw ws)
    let P := compareRankKind zero one raw
    let start := mapConfig leftPC (Wide.active (ready zero false) i (b+1) t)
    ∃ (as : List (Fin 1)) (z : Config (HeadEqualSize C) _),
      as.length≤2*(4*(C*ws.length)+2)+3 ∧
      BoundedTrace P x (b+1+C*ws.length) start as ∧
      FirstExit P x compareHeadExit start as z ∧ rankKindConfig z=ordinalKind n := by
  obtain ⟨as,hT,hS,hE⟩ := compare_head_first zero raw one raw x i b t ws hl hRows hr
  refine ⟨as,_,hT,hS,hE,?_⟩
  rw [rank_kind_return,hZ,hOne]
  by_cases h₀ : value (column raw ws)=0
  · rw [h₀]; decide
  by_cases h₁ : value (column raw ws)=1
  · rw [h₁]; decide
  simp [caseKind,ordinalKind,h₀,h₁,Ne.symm h₀,Ne.symm h₁]

end P13.Diagnostics.Indexed.PhysicalAdapter
