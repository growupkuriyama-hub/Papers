import P13.LoopMove

open P13 P11.FixedTyping

private def single (a : Char) : PosWord Char :=
  ⟨FreeMonoid.ofList [a],by intro h; exact List.cons_ne_nil a [] (FreeMonoid.ofList.injective h)⟩

private def cut : LoopCut Char where
  pre := single 'p'
  anchor := single 'a'
  middle := FreeMonoid.ofList ['b']
  post := single 'q'

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def blind : PosWord Char →ₙ* Unit where
  toFun _ := ()
  map_mul' _ _ := rfl

example : (cut.z 1).toList="pabaq".toList := by decide
example : (cut.z 0).toList="paq".toList := by decide
example : (cut.z 2).toList="pababaq".toList := by decide

example (L : Set (Word Char)) (hL : SubTwo L blind) (X Y : Word Char) :
    WordDist L (cut.z 1*X*cut.z 1*Y*cut.z 1) (cut.z 0*X*cut.z 2*Y*cut.z 1) :=
  cut.backward_with_spare blind ⟨rfl,rfl⟩ X Y L hL
