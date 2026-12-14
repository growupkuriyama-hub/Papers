import P13.PhysicalCounting.VirtualInputFeeder

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

private def tinyWriter : BinaryWriter 1 1 :=
  ⟨⟨0,fun _ _ _ _ => .accept⟩,fun _ _ _ _ => some true⟩

private def emptyInput : Fin 0→Bool := Fin.elim0

private theorem space_after_accept (as : List (Fin 1)) :
    Within tinyWriter.machine emptyInput 0 none as := by
  induction as with
  | nil => exact .nil trivial
  | cons a as ih => exact .cons trivial ih

private theorem writer_space (as : List (Fin 1)) :
    Within tinyWriter.machine emptyInput 0 (unboundedStart tinyWriter.machine) as := by
  cases as with
  | nil => exact .nil (show (0:ℕ)<1 by decide)
  | cons a as => exact .cons (show (0:ℕ)<1 by decide) (space_after_accept as)

example {b W : ℕ} (t : ℕ→Symbol) (ws : List (Wide.Row 128)) (i : Fin 3)
    (hReady : Ready b W t ws) (hMeta : FeederFields 0 0 ws)
    (hHead : bankNumbers ws (simInput true)=i.val)
    (hFit : 1≤W) (hCap : replayWidth 1 0 0 0≤W) (hSize : 4≤2^W) :
    RunBank (feedVirtual tinyWriter) emptyInput 0 b W t (fun out =>
      bankNumbers out observedVirtualSymbol=(Counter.symbolPC (readInput (listInput [true]) i)).val ∧
      bankNumbers out replayCursor.count=1 ∧
      ∀ j,FeederKeeps j → bankNumbers out j=bankNumbers ws j) :=
  feed_virtual_first (slope:=0) (shift:=0) tinyWriter emptyInput t ws [true] i hReady
    (by simpa only [Nat.zero_mul,Nat.zero_add] using hMeta) hHead
    (by simpa only [Nat.zero_mul,Nat.zero_add] using hFit) hCap hSize
    (by simpa only [Nat.zero_mul,Nat.zero_add] using writer_space) [0] rfl rfl

#check @feed_virtual_first
