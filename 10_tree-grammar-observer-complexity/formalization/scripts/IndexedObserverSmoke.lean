import P10.IndexedObserverEnumeration

open P10

def fin2Layout : ObserverLayout (semigroupSignature (Fin 2)) (Fin 2) :=
  ObserverLayout.ofAddress ((finSuccEquiv 2).symm.trans (finCongr (by
    change 3 = Fintype.card (Option (Fin 2))
    simp))) (finCongr (by simp))

#guard indexedTwoValueAccepts
  (namedBinaryObserver (fun x y : Fin 2 => if x=1 ∧ y=1 then 1 else 0)) fin2Layout
#guard !indexedTwoValueAccepts
  (namedBinaryObserver (fun x y : Fin 2 => x+y)) fin2Layout

#guard arrayTwoValueSearch
  (namedBinaryObserver (fun x y : Fin 2 => if x=1 ∧ y=1 then 1 else 0)) fin2Layout
#guard !arrayTwoValueSearch
  (namedBinaryObserver (fun x y : Fin 2 => x+y)) fin2Layout
