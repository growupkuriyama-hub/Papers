import P13.FactorialPower
import P13.ShortChangeContext
import P13.WindowRank
import P13.ImageReturn
import P11.LocalPeriodSamePhase

/-! The safe algebraic part of the diagonal estimate: a collected
idempotent strictly below the base type must be in the minimal
ideal. The separate geometry must actually prove strictness. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N S : Type*} [Semigroup S] {G : BinaryCFG N A}
variable {X : N} {p : Parse G X}

theorem proper_collected_type_minimal (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s)
    {e k : S} (he : e*e=e) (h : ProperBelow e k) :
    k∈K.carrier := by
  by_contra hk
  have hComm := hF k h.1 hk
  exact h.2.1 (idempotent_eq_of_absorption s onto e k he h.1 h.2.2.2 hComm)

theorem no_same_type_shorter_factor {M : Type*} [Monoid M] (s : FreeMonoid A →* M)
    (hBest : p.typedShortest s) (d : ParseChange p l r) {T : ℕ} (short : ShortChoice G T)
    (hlr : l≤r) (hr : r≤p.yield.length)
    (ht : s (FreeMonoid.ofList d.factor)=s (FreeMonoid.ofList (ParseChange.unchanged p l r).factor))
    (hShort : d.factor.length<r-l) : False := by
  obtain ⟨q,hq⟩ := d.derives short
  have hOriginal := (ParseChange.unchanged p l r).result_split hlr
  change p.yield=p.yield.take l++(ParseChange.unchanged p l r).factor++p.yield.drop r at hOriginal
  have hNew := hq.trans (d.result_split hlr)
  have hType : s (FreeMonoid.ofList q.yield)=s (FreeMonoid.ofList p.yield) := by
    conv => rhs; rw [hOriginal]
    rw [hNew]
    simp only [FreeMonoid.ofList_append,map_mul,ht]
  have hMin := hBest q hType
  rw [hNew,List.length_append,List.length_append,List.length_drop,List.length_take,
    Nat.min_eq_left (hlr.trans hr)] at hMin
  omega


/-- A strictly shorter actual graft with collected idempotent
type k cannot keep the old type e. Together with absorption,
this puts k in the minimum ideal, even if the semantic word
used for exchanges is not itself the literal graft. -/
theorem collected_type_of_strict_graft (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s)
    (hBest : p.typedShortest (extendTyping s)) {T l r : ℕ} (short : ShortChoice G T)
    (d : ParseChange p l r) (hlr : l≤r) (hr : r≤p.yield.length)
    {e k : S} (he : e*e=e) (hk : k*k=k) (hl : e*k=k) (hRight : k*e=k)
    (hOld : extendTyping s (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)=(e : WithOne S))
    (hNew : extendTyping s (FreeMonoid.ofList d.factor)=(k : WithOne S))
    (hLen : d.factor.length<r-l) :
    k∈K.carrier := by
  have hne : k≠e := by
    intro h
    exact no_same_type_shorter_factor (extendTyping s) hBest d short hlr hr
      (hNew.trans (h ▸ hOld.symm)) hLen
  exact proper_collected_type_minimal K s onto hF he ⟨hk,hne,hl,hRight⟩

theorem display_minimum_rank [Fintype S] (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (z : PosWord A) (hZ : s z∈K.carrier) {lo hi cap : ℕ} (w : WindowChange p lo hi cap) :
    (ImageReturn.image (s z : WithOne S)).ncard≤w.imageRank s :=
  ImageReturn.minimal_image_le K hZ (s w.word)

end P13.OneHole
