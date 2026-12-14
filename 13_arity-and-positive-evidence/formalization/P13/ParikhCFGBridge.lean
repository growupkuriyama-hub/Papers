import P13.ParikhFiniteLinear

/-! Use the ordinary grammar's finite binary normalization before
enumerating the Parikh linear codes. The finite roster belongs to
the actual normalization labels, including suffix labels. -/
namespace P13.Parikh
open P11.FixedTyping

variable {N A W : Type*} [DecidableEq N] [DecidableEq A] [AddCommMonoid W]
variable (G : GeneralCFG N A) [Fintype N] [Fintype A]
variable (ls : Roster G.Label A) (w : A→W)

local instance : ∀ X, Decidable (G.binary.empty X) :=
  fun X => inferInstanceAs (Decidable (X∈G.binaryTable.empty))
local instance : ∀ X a, Decidable (G.binary.terminal X a) :=
  fun X a => inferInstanceAs (Decidable ((X,a)∈G.binaryTable.letter))
local instance : ∀ X Y, Decidable (G.binary.single X Y) :=
  fun X Y => inferInstanceAs (Decidable ((X,Y)∈G.binaryTable.unit))
local instance : ∀ X Y Z, Decidable (G.binary.pair X Y Z) :=
  fun X Y Z => by
    change Decidable ((X,(Y,Z))∈G.binaryTable.pair)
    letI d : DecidableEq G.Label := inferInstance
    exact @Finset.decidableMem _ (@instDecidableEqProd _ _ d (@instDecidableEqProd _ _ d d)) (X,Y,Z) G.binaryTable.pair
local instance : ∀ X, Decidable (G.binary.initial X) :=
  fun X => inferInstanceAs (Decidable (X∈G.binaryTable.initial))

def cfgCodes : List (LinearCode W) :=
  (ls.nts.filter (fun X => decide (G.binary.initial X))).flatMap (linearCodes G.binary w ls)

theorem cfg_codes_exact (v : W) :
    (∃ z∈G.lang,wordMass w z.toList=v) ↔ ∃ c∈cfgCodes G ls w,c.accepts v := by
  rw [←G.binary_lang]
  constructor
  · rintro ⟨_,⟨X,hX,p,rfl⟩,hv⟩
    have hP : mass w p=v := by simpa only [mass,FreeMonoid.toList_ofList] using hv
    obtain ⟨c,hC,ha⟩ := (linear_codes_exact G.binary w ls X v).mp ⟨p,hP⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨X,List.mem_filter.mpr ⟨ls.nts_all X,decide_eq_true hX⟩,hC⟩,ha⟩
  · rintro ⟨c,hC,hA⟩
    obtain ⟨X,hX,hc⟩ := List.mem_flatMap.mp hC
    have hp := of_decide_eq_true (List.mem_filter.mp hX).2
    obtain ⟨p,hP⟩ := (linear_codes_exact G.binary w ls X v).mpr ⟨c,hc,hA⟩
    exact ⟨FreeMonoid.ofList p.yield,⟨X,hp,p,rfl⟩,by
      simpa only [mass,FreeMonoid.toList_ofList] using hP⟩

end P13.Parikh
