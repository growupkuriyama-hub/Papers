import P13.PhysicalBankReturn
import P13.PhysicalLookupFirstExit
import P13.PhysicalControlFrames

/-! The actual original-input observation is carried in the finite
control while the work head returns to a different bank. No copy of
the input or observation register is needed on the work tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker symbolPC)

abbrev LookupSize (C : ℕ) := Wide.size C+(2+(2+(Wide.size C+4)))
abbrev ObservedReturnSize := 4*3
abbrev LookBackSize (C : ℕ) := LookupSize C+ObservedReturnSize

def lookupTag {C : ℕ} (p : Fin (LookupSize C)) : Fin 4 :=
  match finSumFinEquiv.symm p with
  | .inl _ => 0
  | .inr p =>
    match finSumFinEquiv.symm p with
    | .inl _ => 0
    | .inr p =>
      match finSumFinEquiv.symm p with
      | .inl _ => 0
      | .inr p =>
        match finSumFinEquiv.symm p with
        | .inl _ => 0
        | .inr u => u

def taggedReturn : Source ObservedReturnSize 1 :=
  frameSource (fun _ => returnAcross) (0 : Fin 4)

def lookBackResume {C : ℕ} (p : Fin (LookupSize C)) : Fin ObservedReturnSize :=
  framePC (lookupTag p) returnAcross.initial

def lookBack {C : ℕ} (zero addr scratch : Fin C) : Source (LookBackSize C) 1 :=
  link (lookup zero addr scratch) taggedReturn lookupExit lookBackResume

def lookBackExit {C : ℕ} : Fin (LookBackSize C)→Bool :=
  secondExit (frameExit (fun _ => returnExit))

theorem lookBack_resume {C n : ℕ} (obs : InputSymbol) (goal : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (lookBackResume (C:=C))
      (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed obs goal b t)))) =
      mapConfig (framePC (symbolPC obs)) (returnAt 0 goal b t) := by
  simp [resumeConfig,lookBackResume,mapConfig,lookupTag,rightPC,observed,returnAt,returnAcross]

theorem observed_bank_return_first {C D n : ℕ} (zero addr scratch : Fin C) (hzs : zero≠scratch)
    (x : Fin n→Bool) (goal i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (left : List (Row D)) (right : List (Row C))
    (hz : value (column zero right)=0) (ha : value (column addr right)=goal.val)
    (hl : t b=marker) (hLeft : Rows t (b+1) left)
    (hm : t (b+1+D*left.length)=marker)
    (hRight : Rows t (b+1+D*left.length+1) right)
    (hr : t (b+1+D*left.length+1+C*right.length)=marker) :
    let L := D*left.length
    let R := C*right.length
    let mid := b+1+L
    let cap := mid+1+R
    let start := mapConfig leftPC (lookupStart addr i (mid+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤4*R+i.val+7+(goal.val+1)*(4*R+3)+1+(L+2) ∧
      BoundedTrace (lookBack zero addr scratch) x cap start as ∧
      FirstExit (lookBack zero addr scratch) x lookBackExit start as
        (mapConfig rightPC (mapConfig (framePC (symbolPC (readInput x goal))) (returnAt 2 goal (b+1) u))) ∧
      Rows u (b+1) left ∧ Rows u (mid+1) out ∧ out.length=right.length ∧
      (∀ p,p≠scratch → column p out=column p right) ∧
      (∀ p,p≤mid ∨ mid+R<p → u p=t p) := by
  let mid := b+1+D*left.length
  let cap := mid+1+C*right.length
  obtain ⟨as,u,out,hT,hS,hFirst,hOut,hLen,hKeep,hFrame⟩ :=
    lookup_first zero addr scratch hzs x goal i mid t right hz ha hm hRight hr
  have hl' := (hFrame b (.inl (by dsimp [mid]; omega))).trans hl
  have hm' := (hFrame mid (.inl le_rfl)).trans hm
  have hLeft' : Rows u (b+1) left := hLeft.congr
    (fun p _ hp => hFrame p (.inl (by dsimp [mid]; omega)))
  obtain ⟨hReturn,hReturnS⟩ := bank_return_first x goal b u left hl' hLeft' hm'
  let tag := symbolPC (readInput x goal)
  have hB := hReturnS.mono (l:=cap) (by dsimp [mid,cap]; omega)
  have hRS := frameBounded (fun _ : Fin 4 => returnAcross) (0 : Fin 4) tag x hB
  have hRE := frameFirstExit (fun _ : Fin 4 => returnAcross) (0 : Fin 4) tag x
    (fun _ => returnExit) hReturn
  have hRes := lookBack_resume (C:=C) (readInput x goal) goal mid u
  obtain ⟨hAll,_⟩ := hFirst.chain_bounded (lookup zero addr scratch) taggedReturn lookupExit
    lookBackResume x (0 : Fin 1) hS (hRes.symm ▸ hRS)
  have hExact := linked_first_exit (lookup zero addr scratch) taggedReturn lookupExit
    (frameExit (fun _ => returnExit)) lookBackResume x (0 : Fin 1) hFirst (hRes.symm ▸ hRE)
  refine ⟨as++0::List.replicate (D*left.length+2) 0,u,out,?_,hAll,hExact,hLeft',hOut,hLen,hKeep,hFrame⟩
  rw [List.length_append,List.length_cons,List.length_replicate]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
