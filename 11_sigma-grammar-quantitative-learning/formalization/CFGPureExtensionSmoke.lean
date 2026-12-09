import P11.CFGAlignedOutsideBound
import P11.CFGSliceRepresentativeTransport

namespace P11.PureExtensionSmoke

open FreeMonoid
open P11.FixedTyping P11.FixedTyping.BinaryCFG
open P11.FixedTyping.BinaryCFG.LiteralExtension

private def G : BinaryCFG Unit Unit where
  initial := Set.univ
  terminal _ _ := True
  single _ _ := False
  pair _ _ _ := True

private def derive : (w : List Unit) → w≠[] → G.Parse ()
  | [], hn => (hn rfl).elim
  | [a], _ => .leaf (a:=a) trivial
  | a::b::w, _ => .fork trivial (.leaf (a:=a) (X:=()) trivial) (derive (b::w) (by simp))

private theorem derive_yield (w : List Unit) (hn : w≠[]) : (derive w hn).yield=w := by
  induction w with
  | nil => exact (hn rfl).elim
  | cons a w ih =>
    cases w
    · rfl
    · simp [derive,Parse.yield,ih]

private theorem accepts (w : FreeMonoid Unit) : w ∈ G.lang ↔ w≠1 := by
  constructor
  · rintro ⟨X,hX,p,rfl⟩ h
    exact p.yield_ne_nil (congrArg toList h)
  · intro h
    have hn : w.toList≠[] := fun hh => h (toList.injective hh)
    exact ⟨(),Set.mem_univ _,derive w.toList hn,by rw [derive_yield,ofList_toList]⟩

local instance : Monoid Unit where
  mul _ _ := ()
  one := ()
  mul_assoc _ _ _ := rfl
  mul_one x := Subsingleton.elim _ x
  one_mul x := Subsingleton.elim _ x

private def obs : FreeMonoid Unit →* Unit := 1
private def R : Rules Unit Unit := pureRules (fun _ _ => some 2)

-- A genuine length change: the new literal has two letters, and
-- its restoring derivation has one. Full distributions coincide.
private theorem safeR : Safe G obs R := by
  rintro X w ⟨a,j,hj,_,rfl⟩ _
  have h : 2=j := Option.some.inj hj
  subst j
  refine ⟨.leaf (a:=a) trivial,?_,Subsingleton.elim _ _,?_⟩
  · intro l r
    rw [accepts,accepts]
    have hn (v : List Unit) (h : 0<v.length) : l*ofList v*r≠1 := by
      intro h'
      have ht := congrArg FreeMonoid.length h'
      simp only [length_mul,length_one] at ht
      change l.length+v.length+r.length=0 at ht
      omega
    exact iff_of_true (hn [a] (by simp)) (hn (List.replicate 2 a) (by simp))
  · intro b hb c hc
    exact Subsingleton.elim c b

example : language G R=G.lang := language_eq obs safeR

example : (∃ p : Deriv G R (), p.Pure ()) ↔ ∃ q : G.Parse (), q.Pure () :=
  pure_yield_iff obs safeR ()

-- Negative control: adding a length-two literal to the singleton
-- language is not safe, even though the observer types agree.
private def singletonG : BinaryCFG Unit Unit where
  initial := Set.univ
  terminal _ _ := True
  single _ _ := False
  pair _ _ _ := False

example : ¬Safe singletonG obs R := by
  intro h
  have hR : R () [(),()] := ⟨(),2,rfl,by decide,rfl⟩
  let hp : Deriv singletonG R () := .lit hR (by decide)
  have hw : ofList [(),()] ∈ singletonG.lang := by
    rw [← language_eq obs h]
    exact ⟨(),Set.mem_univ _,hp,rfl⟩
  obtain ⟨X,hX,p,he⟩ := hw
  cases p with
  | leaf h =>
    have hlen := congrArg FreeMonoid.length he
    change 1=2 at hlen
    omega
  | unit h _ => exact h.elim
  | fork h _ _ => exact h.elim

-- Only the middle cut is strictly inside the designated interval.
example : cutsIn {2,5,8} 2 6 = {5} := by decide

-- Factorization prefix stopping at one multiway node. This
-- exercises the wide-node branch independently of forest existence.
example : Nonempty (PieceCover (fun _ : Unit => True) [(),(),(),()] 2) := by
  let J : Unit → Prop := fun _ => False
  have hJ : IdealPred J := ⟨fun h => h,fun h => h⟩
  have hF : PureFibre obs J (fun _ => True) := by
    intro w hn hJ he
    exact ⟨(),trivial,fun a ha => Subsingleton.elim _ _⟩
  have hw : ForestPrefix obs 1 [(),(),(),()] := by
    exact .wide 0 [[()],[(),()],[()]] () (by decide) rfl (by simp [wordValue])
  exact forest_piece_cover obs hJ hF hw (by simp [J])

end P11.PureExtensionSmoke
