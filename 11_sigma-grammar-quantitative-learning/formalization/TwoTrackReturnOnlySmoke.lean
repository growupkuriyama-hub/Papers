import P11.TwoTrackReturnOnly

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

private def toy : Source 2 2 where
  initial := 0
  action p _ t a :=
    if p=1 then .next 1 t .stay .stay
    else if a=0 then .accept else .next 1 t .stay .right

private def inp : Fin 0 → Bool := Fin.elim0

example : step toy inp (initial toy) 0=none := by rfl
example : step (returnOnly toy) inp (initial toy) 0=some none := by rfl

private def returning := step toy inp (initial toy) (1 : Fin 2)

example : returning=step (returnOnly toy) inp (initial toy) 1 := by rfl
example : atExit (· == 1) returning=true := by rfl

example : FirstExit (returnOnly toy) inp (· == 1) (initial toy) [1] returning := by
  exact (return_only_first_exit_iff (k:=1) toy inp (· == 1) (initial toy) returning [1]).mpr
    ⟨.more rfl (.done rfl),.cons (by decide) (.nil (by decide))⟩ |>.1
