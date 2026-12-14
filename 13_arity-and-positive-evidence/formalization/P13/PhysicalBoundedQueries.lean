import P13.PhysicalSeekSpace
import P13.TransitionTapeRows

/-! Sound, bounded binary-tape observations for both kinds of original
input needed by Proposition 9.1. The table header and the controller
that computes the successive addresses are still separate. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Counter

def absoluteEntry {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize (2+(5+4))) n :=
  encode (mapConfig leftPC (rewindConfig 0 i (b+1) t))

def absoluteObserved {n : ℕ} (tag : Fin 4) (goal : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize (2+(5+4))) n :=
  encode (mapConfig (@rightPC 2 (5+4)) (some (some (@rightPC 5 4 tag,goal,b,t)) :
    Config (5+4) n))

theorem absolute_observe_bounded {n : ℕ} (x : Fin n→Bool) (i goal : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (w : List Bool)
    (ha : value w=goal.val) (hl : t b=marker) (hw : Bits t (b+1) w)
    (hr : t (b+1+w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (tag : Fin 4),
      as.length≤4*(i.val+2+(goal.val+1)*(2*w.length+3)) ∧
      Within (compile absoluteSeek) x (2*(b+1+w.length)+1) (absoluteEntry i b t) as ∧
      read (unboundedStep (compile absoluteSeek) x) (absoluteEntry i b t) as =
        absoluteObserved tag goal b u ∧
      tagSymbol tag=readInput x goal ∧
      (∀ j, j≤b ∨ b+w.length<j → u j=t j) := by
  obtain ⟨as,u,hLen,hRun,hFrame⟩ := compiled_absolute_seek x b i goal t w ha hl hw hr
  refine ⟨as,u,symbolPC (readInput x goal),?_,?_,hRun,tagSymbol_roundtrip _,hFrame⟩
  · rwa [ha] at hLen
  · exact absolute_binary_bounded x i t (by omega) hr as

theorem sourceArc_bounded_observation {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool)
    (p z : Fin (size q n k)) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (w : List Bool)
    (ha : value w=(inputAddress (packedCodec q n k p)).val)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    let goal := inputAddress (packedCodec q n k p)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (tag : Fin 4),
      as.length≤4*(i.val+2+(goal.val+1)*(2*w.length+3)) ∧
      Within (compile absoluteSeek) x (2*(b+1+w.length)+1) (absoluteEntry i b t) as ∧
      read (unboundedStep (compile absoluteSeek) x) (absoluteEntry i b t) as =
        absoluteObserved tag goal b u ∧
      localArc M (tagSymbol tag) p z=packedArcBit M x p z ∧
      (∀ j, j≤b ∨ b+w.length<j → u j=t j) := by
  let goal := inputAddress (packedCodec q n k p)
  obtain ⟨as,u,tag,hLen,hSpace,hRun,hTag,hFrame⟩ :=
    absolute_observe_bounded x i goal b t w ha hl hw hr
  refine ⟨as,u,tag,hLen,hSpace,hRun,?_,hFrame⟩
  rw [hTag]
  exact localArc_exact M x p z

open P13.Diagnostics.Indexed.TransitionTape

theorem tableBit_bounded_observation {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p : Fin n) (a : Fin m) (j : Fin w) (i : Fin (n*(m*w)+2))
    (b : ℕ) (t : ℕ→Symbol) (bits : List Bool)
    (ha : value bits=(inputIndex (address p a j)).val) (hl : t b=marker)
    (hw : Bits t (b+1) bits) (hr : t (b+1+bits.length)=marker) :
    let goal := inputIndex (address p a j)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (tag : Fin 4),
      as.length≤4*(i.val+2+(goal.val+1)*(2*bits.length+3)) ∧
      Within (compile absoluteSeek) (raw h d) (2*(b+1+bits.length)+1) (absoluteEntry i b t) as ∧
      read (unboundedStep (compile absoluteSeek) (raw h d)) (absoluteEntry i b t) as =
        absoluteObserved tag goal b u ∧
      tagSymbol tag=.bit ((d p a).val.testBit j.val) ∧
      (∀ k, k≤b ∨ b+bits.length<k → u k=t k) := by
  let goal := inputIndex (address p a j)
  obtain ⟨as,u,tag,hLen,hSpace,hRun,hTag,hFrame⟩ :=
    absolute_observe_bounded (raw h d) i goal b t bits ha hl hw hr
  exact ⟨as,u,tag,hLen,hSpace,hRun,
    hTag.trans (by dsimp [goal]; rw [read_inner,raw_address]),hFrame⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
