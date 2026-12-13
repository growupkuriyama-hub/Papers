import P13.PowerTransfer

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

example : (cut.z 3 * FreeMonoid.ofList ['x'] * cut.z 1).toList =
    "pabababaqxpabaq".toList := by decide
example : (cut.z 4 * FreeMonoid.ofList ['x'] * cut.z 0).toList =
    "pababababaqxpaq".toList := by decide
example (L : Set (Word Char)) (hL : SubTwo L blind) (X : Word Char) :
    WordDist L (cut.z 3 * X * cut.z 1) (cut.z 4 * X * cut.z 0) :=
  cut.transfer_power blind ⟨rfl,rfl⟩ 2 X hL

example (L : Set (Word Char)) (hL : SubTwo L blind) (Y : PosWord Char)
    (h : ∃ l r : Word Char, l * (single 'a').val^4 * r ∈ L) :
    WordDist L ((single 'a').val * Y.val * (single 'a').val^2)
      ((single 'a').val^2 * Y.val * (single 'a').val) :=
  move_idempotent_powers hL (single 'a') rfl h Y
