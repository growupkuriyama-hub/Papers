import P13.IndependentClassGrowth
import P13.PowerTransfer
import P11.GuardedBlocks

/-! The marker test and literal two-occurrence examples of Section 3. -/
namespace P13.Examples.Marker
open P11.FixedTyping P13.Observation

local instance markerSemigroup : Semigroup Bool where
  mul := or
  mul_assoc := Bool.or_assoc

private def spelling (w : PosWord (Fin 3)) : List (Fin 3) := w.val.toList

def typing : PosWord (Fin 3) →ₙ* Bool where
  toFun w := (spelling w).any (fun a => a==2)
  map_mul' u v := by
    change (u.val*v.val).toList.any _ = _
    rw [FreeMonoid.toList_mul,List.any_append]
    rfl

theorem typing_onto : Function.Surjective typing := by
  intro b
  cases b
  · exact ⟨letter 0,rfl⟩
  · exact ⟨letter 2,rfl⟩

def requireMarker : Tests Bool := {{true}}
def forbidMarker : Tests Bool := {{false}}

private theorem marked_absorbs (p q : WithOne Bool) :
    p*(true : WithOne Bool)*q=(true : WithOne Bool) := by
  induction p using WithOne.recOneCoe with
  | one =>
    induction q using WithOne.recOneCoe with
    | one => rfl
    | coe a => cases a <;> rfl
  | coe b =>
    induction q using WithOne.recOneCoe with
    | one => cases b <;> rfl
    | coe a => cases a <;> cases b <;> rfl

private theorem no_lower_marked (k : Bool) : ¬ProperBelow true k := by
  cases k
  · intro h
    have hbad := h.2.2.1
    change true=false at hbad
    contradiction
  · exact fun h => h.2.1 rfl

theorem requiring_exposes_none (e : Bool) : ¬Exposed requireMarker e := by
  rintro ⟨_,k,hk,P,hP,p,q,_,hNo⟩
  have hP' : P=({true} : Set Bool) := Set.mem_singleton_iff.mp hP
  subst P
  cases e
  · cases k
    · exact hk.2.1 rfl
    · apply hNo
      change p*(true : WithOne Bool)*q∈_
      rw [marked_absorbs]
      exact Set.mem_image_of_mem _ (Set.mem_singleton _)
  · exact no_lower_marked _ hk

theorem forbidding_exposes_identity : Exposed forbidMarker false :=
  ⟨rfl,true,⟨rfl,by decide,rfl,rfl⟩,{false},Set.mem_singleton _,1,1,
    passes_empty.mpr (Set.mem_singleton _),fun h => by simpa using passes_empty.mp h⟩

theorem direction_changes_condition :
    RestrictedFibreCondition requireMarker typing ∧ ¬RestrictedFibreCondition forbidMarker typing := by
  refine ⟨fun e he => (requiring_exposes_none e he).elim,?_⟩
  intro h
  have he := h false forbidding_exposes_identity (letter 0) (letter 1) rfl rfl
  exact (by decide : [(0 : Fin 3),1]≠[1,0]) (congrArg FreeMonoid.toList he)

theorem direction_changes_one_hole_growth {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    (s : PosWord (Fin 3) →ₙ* S) :
    PolynomialClasses 1 s typing requireMarker ∧ ¬PolynomialClasses 1 s typing forbidMarker := by
  obtain ⟨hp,hn⟩ := direction_changes_condition
  have hR := restricted_classes_poly_iff s typing requireMarker typing_onto Nat.zero_lt_one
  have hF := restricted_classes_poly_iff s typing forbidMarker typing_onto Nat.zero_lt_one
  exact ⟨hR.mpr (.inr hp),fun h => hn ((hF.mp h).resolve_left (by decide))⟩

end P13.Examples.Marker

namespace P13.Examples.TwoOccurrences
open P11.FixedTyping

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

def trivialTyping : PosWord Char →ₙ* Unit where
  toFun := fun _ => ()
  map_mul' _ _ := rfl

private def cut : LoopCut Char :=
  ⟨letter 'p',letter 'a',FreeMonoid.of 'b',letter 'q'⟩

def pabaq : Word Char := FreeMonoid.ofList "pabaq".toList
def pababaq : Word Char := FreeMonoid.ofList "pababaq".toList
def paq : Word Char := FreeMonoid.ofList "paq".toList

theorem literal_transfer {L : Set (Word Char)} (hL : SubTwo L trivialTyping) (X : Word Char) :
    WordDist L (pabaq*X*pabaq) (pababaq*X*paq) :=
  cut.transfer_power trivialTyping ⟨rfl,rfl⟩ 0 X hL

end P13.Examples.TwoOccurrences
