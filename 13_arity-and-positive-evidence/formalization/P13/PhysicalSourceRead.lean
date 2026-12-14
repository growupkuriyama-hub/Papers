import P13.PackedArcRead
import P13.PhysicalInputRead.TwoTrackInputSeek

/-! Replace the source edge adapter's read primitive by a literal
binary work-tape command with a delimited address register. The
endpoint and caller-frame preservation are exact. This is not a
compilation of the packed successor arithmetic or the outer controller. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Counter

def tagSymbol (x : Fin 4) : InputSymbol :=
  if x=0 then .leftEnd else if x=1 then .bit false else if x=2 then .bit true else .rightEnd

theorem tagSymbol_roundtrip (x : InputSymbol) : tagSymbol (symbolPC x)=x := by
  cases x with
  | leftEnd => decide
  | bit b => cases b <;> decide
  | rightEnd => decide

/-- Native source-edge read: starting anywhere on the original input,
the command rewinds, reads exactly the bookmarked symbol (end markers
included), and returns in a known control state without overwriting
any other register. A single observation determines all source choices. -/
theorem compiled_arc_observation {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool)
    (p z : Fin (size q n k)) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (w : List Bool)
    (ha : value w=(inputAddress (packedCodec q n k p)).val)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    let goal := inputAddress (packedCodec q n k p)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (tag : Fin 4),
      as.length≤4*(i.val+2+(goal.val+1)*(2*w.length+3)) ∧
      read (unboundedStep (compile absoluteSeek) x)
        (encode (mapConfig leftPC (rewindConfig 0 i (b+1) t))) as =
      encode (mapConfig (@rightPC 2 (5+4)) (some (some (@rightPC 5 4 tag,goal,b,u)) :
        Config (5+4) n)) ∧
      localArc M (tagSymbol tag) p z=packedArcBit M x p z ∧
      (∀ j,j≤b ∨ b+w.length<j→u j=t j) := by
  dsimp only
  let goal := inputAddress (packedCodec q n k p)
  obtain ⟨as,u,hLen,hRun,hFrame⟩ := compiled_absolute_seek x b i goal t w ha hl hw hr
  refine ⟨as,u,symbolPC (readInput x goal),?_ ,hRun,?_,hFrame⟩
  · rwa [ha] at hLen
  · rw [tagSymbol_roundtrip]
    exact localArc_exact M x p z

end P13.Diagnostics.Indexed.PhysicalAdapter
