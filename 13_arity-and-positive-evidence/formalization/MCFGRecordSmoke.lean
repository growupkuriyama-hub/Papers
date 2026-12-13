import P13.MCFGRecordCore
import P13.MCFGRunGather

open P13 P13.MCFG.Record P11.FixedTyping

private def b (x : Bool) : PosWord Bool :=
  ⟨FreeMonoid.ofList [x],by intro h; exact List.cons_ne_nil x [] (FreeMonoid.ofList.injective h)⟩

private def donors : List (Donor Bool) :=
  [⟨FreeMonoid.ofList [true],0,2⟩,⟨1,0,1⟩]

example : (donorLine (b false).val true donors).toList =
    [true,false,false,false,false,false] := by decide

example : (donorLine (b false).val false donors).toList = [true,false,false] := by decide

example : (((b false).val^4)*(b true).val*donorLine (b false).val false donors).length = 8 := by decide

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def blind : PosWord Bool →ₙ* Unit :=
  ⟨fun _ => (),fun _ _ => rfl⟩

example (L : Set (Word Bool)) (hL : SubTwo L blind)
    (ho : ∃ l r : Word Bool, l*(b false).val^4*r ∈ L) :
    WordDist L ((b false).val*(b true).val*donorLine (b false).val true donors)
      ((b false).val^4*(b true).val*donorLine (b false).val false donors) :=
  gather_donors hL (b false) rfl ho (b true) 0 donors

private def layout : Layout Bool 2 1 :=
  ⟨[],fun _ => ⟨[.hole 0],by simp⟩,[]⟩

-- A single residue forms the unchanged, positive gap between heads.
example :
    ((layout.context (fun _ => b true)).fill
      (heads (fun _ => b false) (fun i => if i=0 then 2 else 1))).toList =
    [false,false,false,true,false,false] := by decide
