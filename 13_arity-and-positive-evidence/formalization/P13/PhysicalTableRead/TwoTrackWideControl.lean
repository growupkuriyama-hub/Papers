import P13.PhysicalTableRead.TwoTrackWideValue
import P13.PhysicalTableRead.TwoTrackBoundedLink

/-! The cursor is a column number in fixed finite control, never a
tape address. A forward pass reads both operands, a backward pass
locates the destination, and a forward pass resumes the next row. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker payload)

abbrev Stage (C : ℕ) :=
  (Fin C × Bool × Bool × Bool) ⊕ ((Fin C × Bool × Bool) ⊕ ((Fin C × Bool) ⊕ (Bool ⊕ Bool)))

def size (C : ℕ) := C*(2*(2*2))+(C*(2*2)+(C*2+(2+2)))

private def sumE {a b : ℕ} {X Y : Type*} (x : Fin a ≃ X) (y : Fin b ≃ Y) :
    Fin (a+b) ≃ X ⊕ Y := finSumFinEquiv.symm.trans (x.sumCongr y)

private def prodE {a b : ℕ} {X Y : Type*} (x : Fin a ≃ X) (y : Fin b ≃ Y) :
    Fin (a*b) ≃ X × Y := finProdFinEquiv.symm.trans (x.prodCongr y)

def codec (C : ℕ) : Fin (size C) ≃ Stage C :=
  let b := finTwoEquiv
  sumE (prodE (.refl _) (prodE b (prodE b b)))
    (sumE (prodE (.refl _) (prodE b b)) (sumE (prodE (.refl _) b) (sumE b b)))

def first {C : ℕ} (p : Fin C) : Fin C := ⟨0,Nat.zero_lt_of_lt p.isLt⟩
def gather {C : ℕ} (p : Fin C) (f a b : Bool) : Stage C := .inl (p,f,a,b)
def place {C : ℕ} (p : Fin C) (f b : Bool) : Stage C := .inr (.inl (p,f,b))
def advance {C : ℕ} (p : Fin C) (f : Bool) : Stage C := .inr (.inr (.inl (p,f)))
def rewind {C : ℕ} (f : Bool) : Stage C := .inr (.inr (.inr (.inl f)))
def done {C : ℕ} (f : Bool) : Stage C := .inr (.inr (.inr (.inr f)))
def ready {C : ℕ} (p : Fin C) (f : Bool) : Stage C := gather (first p) f false false

def action {C : ℕ} (mode : Register.Mode) (src dst : Fin C) (s : Stage C) (x : Symbol) :
    Option (Stage C × Symbol × Direction) :=
  match s with
  | .inl (p,f,a,b) =>
    if x.1 then
      let a' := if p=src then x.2 else a
      let b' := if p=dst then x.2 else b
      if h : p.val+1<C then some (gather ⟨p.val+1,h⟩ f a' b',x,.right)
      else
        let res := Register.cell mode f a' b'
        some (place p res.1 res.2,x,.stay)
    else if x=marker ∧ p.val=0 then some (rewind f,x,.left)
    else none
  | .inr (.inl (p,f,b)) =>
    if x.1 then
      if p=dst then some (advance p f,payload b,.stay)
      else if 0<p.val then
        some (place ⟨p.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ f b,x,.left)
      else none
    else none
  | .inr (.inr (.inl (p,f))) =>
    if x.1 then
      if h : p.val+1<C then some (advance ⟨p.val+1,h⟩ f,x,.right)
      else some (ready src f,x,.right)
    else none
  | .inr (.inr (.inr (.inl f))) =>
    if x.1 then some (rewind f,x,.left)
    else if x=marker then some (done f,x,.stay)
    else none
  | .inr (.inr (.inr (.inr f))) => some (done f,x,.stay)

def program {C c : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool) : Source (size C) c where
  initial := (codec C).symm (ready src f)
  action p _ x _ :=
    match action mode src dst (codec C p) x with
    | some (q,out,d) => .next ((codec C).symm q) out .stay d
    | none => .reject

def active {C n : ℕ} (s : Stage C) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (size C) n := some (some ((codec C).symm s,i,j,t))

theorem local_step {C c n : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool)
    (input : Fin n → Bool) (i : Fin (n+2)) (a : Fin c)
    {s u : Stage C} {t : ℕ → Symbol} {j p : ℕ} {b : Symbol} {d : Direction}
    (h : action mode src dst s (t j)=some (u,b,d)) (hm : moveNat d j=some p) :
    step (program mode src dst f) input (active s i j t) a=active u i p (put t j b) := by
  simp only [step,active,program,Equiv.apply_symm_apply,h,hm,move]

theorem local_same {C c n : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool)
    (input : Fin n → Bool) (i : Fin (n+2)) (a : Fin c)
    {s u : Stage C} {t : ℕ → Symbol} {j p : ℕ} {d : Direction}
    (h : action mode src dst s (t j)=some (u,t j,d)) (hm : moveNat d j=some p) :
    step (program mode src dst f) input (active s i j t) a=active u i p t := by
  rw [local_step mode src dst f input i a h hm,Counter.put_same]

structure Replay {q c n : ℕ} (m : Source q c) (input : Fin n → Bool) (k : ℕ) (a : Fin c)
    (f : ℕ) (p u : Config q n) : Prop where
  exec : read (step m input) p (List.replicate f a)=u
  space : BoundedTrace m input k p (List.replicate f a)

theorem Replay.push {q c n k f : ℕ} {m : Source q c} {input : Fin n → Bool} {a : Fin c}
    {s t u : Config q n} (hs : head s≤k) (h : step m input s a=t)
    (hr : Replay m input k a f t u) : Replay m input k a (f+1) s u := by
  constructor
  · rw [List.replicate_succ,read_cons,h,hr.exec]
  · rw [List.replicate_succ]
    exact .cons hs (h ▸ hr.space)

theorem Replay.stop {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool} {a : Fin c}
    {s : Config q n} (h : head s≤k) : Replay m input k a 0 s s :=
  ⟨rfl,.nil h⟩

theorem Replay.join {q c n k f g : ℕ} {m : Source q c} {input : Fin n → Bool} {a : Fin c}
    {s t u : Config q n} (hx : Replay m input k a f s t) (hy : Replay m input k a g t u) :
    Replay m input k a (f+g) s u := by
  constructor
  · rw [List.replicate_add,read_append,hx.exec,hy.exec]
  · rw [List.replicate_add]
    exact hx.space.append (hx.exec.symm ▸ hy.space)

end P11.Complexity.WorkTape.TwoTrack.Wide
