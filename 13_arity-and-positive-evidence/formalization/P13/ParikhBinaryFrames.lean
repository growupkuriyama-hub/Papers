import P11.GeneralCFG
import Mathlib.Data.Fintype.Card

/-! Finite binary derivations and their single-hole frames.
This file is the additive layer for an effective Parikh proof;
it does not assume that the grammar is epsilon- or cycle-free. -/
namespace P13.Parikh
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

variable {N A W : Type*} {G : NullableBinaryCFG N A}

def height : ∀ {X}, G.Parse X→ℕ
  | _, .empty _ | _, .leaf _ => 1
  | _, .unit _ p => height p+1
  | _, .fork _ p q => max (height p) (height q)+1

def nodes : ∀ {X}, G.Parse X→ℕ
  | _, .empty _ | _, .leaf _ => 1
  | _, .unit _ p => nodes p+1
  | _, .fork _ p q => nodes p+nodes q+1

def support [DecidableEq N] : ∀ {X}, G.Parse X→Finset N
  | X, .empty _ | X, .leaf _ => {X}
  | X, .unit _ p => insert X (support p)
  | X, .fork _ p q => insert X (support p ∪ support q)

theorem head_in_support [DecidableEq N] {X} (p : G.Parse X) : X∈support p := by
  cases p <;> simp [support]

def wordMass [AddCommMonoid W] (weight : A→W) (w : List A) : W := (w.map weight).sum

def mass [AddCommMonoid W] (weight : A→W) {X} (p : G.Parse X) : W := wordMass weight p.yield

theorem mass_unit [AddCommMonoid W] (weight : A→W) {X Y}
    (r : G.single X Y) (p : G.Parse Y) : mass weight (.unit r p)=mass weight p := rfl

theorem mass_fork [AddCommMonoid W] (weight : A→W) {X Y Z} (r : G.pair X Y Z)
    (p : G.Parse Y) (q : G.Parse Z) : mass weight (.fork r p q)=mass weight p+mass weight q := by
  simp only [mass,Parse.yield,wordMass,List.map_append,List.sum_append]

inductive Frame (G : NullableBinaryCFG N A) (H : N) : N→Type _
  | hole : Frame G H H
  | unit {X Y} : G.single X Y → Frame G H Y → Frame G H X
  | left {X Y Z} : G.pair X Y Z → Frame G H Y → G.Parse Z → Frame G H X
  | right {X Y Z} : G.pair X Y Z → G.Parse Y → Frame G H Z → Frame G H X

namespace Frame
variable {H X : N}

def fill : ∀ {X}, Frame G H X → G.Parse H → G.Parse X
  | _, .hole, p => p
  | _, .unit r c, p => .unit r (c.fill p)
  | _, .left r c q, p => .fork r (c.fill p) q
  | _, .right r q c, p => .fork r q (c.fill p)

def frameHeight : ∀ {X}, Frame G H X→ℕ
  | _, .hole => 1
  | _, .unit _ c => c.frameHeight+1
  | _, .left _ c q => max c.frameHeight (height q)+1
  | _, .right _ q c => max (height q) c.frameHeight+1

def frameNodes : ∀ {X}, Frame G H X→ℕ
  | _, .hole => 0
  | _, .unit _ c => c.frameNodes+1
  | _, .left _ c q => c.frameNodes+nodes q+1
  | _, .right _ q c => nodes q+c.frameNodes+1

def frameSupport [DecidableEq N] : ∀ {X}, Frame G H X→Finset N
  | _, .hole => {H}
  | X, .unit _ c => insert X c.frameSupport
  | X, .left _ c q => insert X (c.frameSupport ∪ support q)
  | X, .right _ q c => insert X (support q ∪ c.frameSupport)

def frameMass [AddCommMonoid W] (w : A→W) : ∀ {X}, Frame G H X→W
  | _, .hole => 0
  | _, .unit _ c => c.frameMass w
  | _, .left _ c q => c.frameMass w+mass w q
  | _, .right _ q c => mass w q+c.frameMass w

theorem height_pos {X} (p : G.Parse X) : 0<height p := by cases p <;> simp [height]

theorem height_fill_le (c : Frame G H X) (p : G.Parse H) : c.frameHeight ≤ height (c.fill p) := by
  induction c with
  | hole => exact height_pos p
  | unit _ _ ih => exact Nat.add_le_add_right ih _
  | left _ _ _ ih => exact Nat.add_le_add_right (max_le_max_right _ ih) _
  | right _ _ _ ih => exact Nat.add_le_add_right (max_le_max_left _ ih) _

theorem nodes_fill (c : Frame G H X) (p : G.Parse H) : nodes (c.fill p)=c.frameNodes+nodes p := by
  induction c with
  | hole => simp [fill,frameNodes]
  | unit _ _ ih => simp only [fill,frameNodes,nodes,ih]; omega
  | left _ _ _ ih => simp only [fill,frameNodes,nodes,ih]; omega
  | right _ _ _ ih => simp only [fill,frameNodes,nodes,ih]; omega

theorem mass_fill [AddCommMonoid W] (w : A→W) (c : Frame G H X) (p : G.Parse H) :
    mass w (c.fill p)=c.frameMass w+mass w p := by
  induction c with
  | hole => simp [fill,frameMass]
  | unit _ _ ih => simpa only [fill,mass_unit,frameMass] using ih
  | left _ _ _ ih => simp [fill,mass_fork,ih,frameMass,add_right_comm]
  | right _ _ _ ih => simp [fill,mass_fork,ih,frameMass,add_assoc]

theorem support_fill [DecidableEq N] (c : Frame G H X) (p : G.Parse H) :
    support (c.fill p)=c.frameSupport ∪ support p := by
  induction c with
  | hole =>
    simp only [fill,frameSupport]
    exact (Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr (head_in_support p))).symm
  | unit _ _ ih =>
    simp [fill,frameSupport,support,ih,Finset.insert_union]
  | left _ _ _ ih =>
    simp [fill,frameSupport,support,ih,Finset.insert_union,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
  | right _ _ _ ih =>
    simp [fill,frameSupport,support,ih,Finset.insert_union,Finset.union_assoc]

end Frame
end P13.Parikh
