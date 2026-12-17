import P11.TwoTrackParameterHeader
import P11.TwoTrackWideAbsolute

/-! After the blank-to-bank initializer, position the input head at
the first data symbol and the work head at the first payload cell.
The number of columns is a fixed control parameter, not an index
held in the work tape. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (rewindInput rewindExit rewindConfig)

def walkHeader (C : ℕ) : Source (C+2) 1 where
  initial := 0
  action p x t _ :=
    if h : p.val<C then
      let q : Fin (C+2) := ⟨p.val+1,by omega⟩
      if p.val=0 then
        if x=.leftEnd then .next q t .right .right else .reject
      else .next q t .stay .right
    else .next ⟨C+1,by omega⟩ t .stay .stay

def walkExit {C : ℕ} (p : Fin (C+2)) : Bool := decide (p.val=C+1)
def walkAt {C n : ℕ} (p : Fin (C+2)) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (C+2) n := some (some (p,i,j,t))
def walkEnd (C : ℕ) : Fin (C+2) := ⟨C+1,by omega⟩

private theorem walk_positive {C n k : ℕ} (input : Fin n → Bool) (t : ℕ → Symbol)
    (hk : C≤k) (p : Fin (C+2)) (r : ℕ) (hp : 0<p.val) (hr : p.val+r=C) :
    FirstExit (walkHeader C) input walkExit
      (walkAt p 1 p.val t) (List.replicate (r+1) 0) (walkAt (walkEnd C) 1 C t) ∧
    BoundedTrace (walkHeader C) input k (walkAt p 1 p.val t) (List.replicate (r+1) 0) := by
  induction r generalizing p with
  | zero =>
    have he : p.val=C := by omega
    have hx : atExit walkExit (walkAt (n:=n) p 1 p.val t)=false := by
      simp [atExit,walkAt,walkExit,he]
    have hs : step (walkHeader C) input (walkAt p 1 p.val t) 0=walkAt (walkEnd C) 1 C t := by
      simp [step,walkHeader,walkAt,walkEnd,he,move,moveNat,Counter.put_same]
    simp only [List.replicate_succ,List.replicate_zero]
    refine ⟨.more hx ?_,.cons (by change p.val≤k; omega) ?_⟩ <;> rw [hs]
    · exact .done (by simp [walkAt,walkExit,walkEnd,atExit])
    · exact .nil hk
  | succ r ih =>
    have he : p.val<C := by omega
    let q : Fin (C+2) := ⟨p.val+1,by omega⟩
    have hx : atExit walkExit (walkAt (n:=n) p 1 p.val t)=false := by
      simp [atExit,walkAt,walkExit,show p.val≠C+1 by omega]
    have hs : step (walkHeader C) input (walkAt p 1 p.val t) 0=walkAt q 1 q.val t := by
      simp [step,walkHeader,walkAt,q,he,show p≠0 by intro hh; subst p; simp at hp,move,moveNat,Counter.put_same]
    obtain ⟨ha,hb⟩ := ih q (by dsimp [q]; omega) (by dsimp [q]; omega)
    simp only [List.replicate_succ]
    exact ⟨.more hx (by rw [hs]; exact ha),.cons (by change p.val≤k; omega)
      (by rw [hs]; exact hb)⟩

private theorem walk_start {C n k : ℕ} (input : Fin n → Bool) (t : ℕ → Symbol) (hc : 0<C) (hk : C≤k) :
    FirstExit (walkHeader C) input walkExit
      (walkAt (0 : Fin (C+2)) 0 0 t) (List.replicate (C+1) 0) (walkAt (walkEnd C) 1 C t) ∧
    BoundedTrace (walkHeader C) input k (walkAt (0 : Fin (C+2)) 0 0 t) (List.replicate (C+1) 0) := by
  have hp : (1 : Fin (C+2)).val=1 := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 1<C+2)]
  have hs : step (walkHeader C) input (walkAt (0 : Fin (C+2)) 0 0 t) 0=walkAt (1 : Fin (C+2)) 1 1 t := by
    simp [step,walkHeader,walkAt,readInput,hc,move,moveNat,Counter.put_same,
      show 1<n+2 by omega,show 1<C+2 by omega,Fin.val_natCast]
  obtain ⟨ha,hb⟩ := walk_positive input t hk (1 : Fin (C+2)) (C-1)
    (by rw [hp]; omega) (by rw [hp]; omega)
  rw [hp] at ha hb
  rw [show C+1=(C-1+1)+1 by omega,List.replicate_succ]
  exact ⟨.more (by simp [atExit,walkAt,walkExit]) (by rw [hs]; exact ha),
    .cons (Nat.zero_le _) (by rw [hs]; exact hb)⟩

def positionHeader (C : ℕ) : Source (2+(C+2)) 1 :=
  link rewindInput (walkHeader C) rewindExit (fun _ => (walkHeader C).initial)

def positionExit {C : ℕ} : Fin (2+(C+2)) → Bool := finalExit (walkExit (C:=C))

def positionStart {C n : ℕ} (i : Fin (n+2)) (t : ℕ → Symbol) : Config (2+(C+2)) n :=
  mapConfig leftPC (rewindConfig 0 i 0 t)

def positionEnd {C n : ℕ} (t : ℕ → Symbol) : Config (2+(C+2)) n :=
  mapConfig rightPC (walkAt (walkEnd C) 1 C t)

theorem position_first_exit {C n k : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (t : ℕ → Symbol) (hc : 0<C) (hk : C≤k) :
    ∃ as : List (Fin 1), as.length=i.val+C+3 ∧
      FirstExit (positionHeader C) input positionExit (positionStart (C:=C) i t) as (positionEnd (C:=C) t) ∧
      BoundedTrace (positionHeader C) input k (positionStart (C:=C) i t) as := by
  have h := Counter.rewind_first_exit input i 0 t
  have hk₁ := rewind_bound input (rewindConfig 0 i 0 t) (Nat.zero_le k) (List.replicate (i.val+1) 0)
  obtain ⟨hw,hs⟩ := walk_start input t hc hk
  obtain ⟨he,hv⟩ := h.sequential rewindInput (walkHeader C) rewindExit walkExit
    (fun _ => (walkHeader C).initial) input (0 : Fin 1) hw hk₁ hs
  refine ⟨List.replicate (i.val+1) 0++0::List.replicate (C+1) 0,?_,he,hv⟩
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

end P11.Complexity.WorkTape.TwoTrack.Wide
