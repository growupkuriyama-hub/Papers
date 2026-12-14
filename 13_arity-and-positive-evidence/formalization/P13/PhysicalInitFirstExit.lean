import P13.PhysicalLengthBank

/-! Exact callable exit of the initializer. A widened register
packet can only signal an exit at a macro-instruction boundary,
never while writing the padding or realigning the work head. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack

def widthExit {q : ℕ} (g : Fin q→Bool) (p : Fin (RowStride.size q)) : Bool :=
  match RowStride.codec q p with
  | .inl s => g s
  | .inr _ => false

theorem widthExit_encode {q n : ℕ} (g : Fin q→Bool) (s : Config q n) :
    atExit (widthExit g) (RowStride.encode s)=atExit g s := by
  rcases s with _|(_|⟨p,i,j,t⟩) <;> simp [atExit,widthExit,RowStride.encode,RowStride.active,RowStride.entry]

private theorem widthPhase_intermediate {q c n : ℕ} (m : Source q c) (x : Fin n→Bool)
    (g : Fin q→Bool) (u : Config q n) (a : Fin c) :
    let F := TwoTrack.step (RowStride.widen m) x
    let z := RowStride.encode u
    atExit (widthExit g) (F z a)=false ∧
      atExit (widthExit g) (F (F z a) a)=false ∧
      atExit (widthExit g) (F (F (F z a) a) a)=false := by
  rcases u with _|(_|⟨p,i,j,t⟩)
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  let F := TwoTrack.step (RowStride.widen m) x
  let Z := RowStride.encode (some (some (p,i,j,t)))
  change atExit (widthExit g) (F Z a)=false ∧ atExit (widthExit g) (F (F Z a) a)=false ∧
    atExit (widthExit g) (F (F (F Z a) a) a)=false
  have he : F Z a =
      match m.action p (readInput x i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next u b di dj =>
        match move di i with
        | none => some none
        | some i' => RowStride.active (RowStride.shadow u b dj) i' (2*j+1)
            (put (RowStride.spread t) (2*j) b) := by
    simp only [F,Z,TwoTrack.step,RowStride.widen,RowStride.encode,RowStride.active,
      Equiv.apply_symm_apply,RowStride.action,RowStride.entry,RowStride.spread_first]
    cases h : m.action p (readInput x i) (t j) a with
    | accept => rfl
    | reject => rfl
    | next u b di dj => cases hm : move di i <;> simp [hm,moveNat]
  rw [he]
  cases h : m.action p (readInput x i) (t j) a with
  | accept => exact ⟨rfl,rfl,rfl⟩
  | reject => exact ⟨rfl,rfl,rfl⟩
  | next p' b di dj =>
    cases hm : move di i with
    | none => simp only [hm]; exact ⟨rfl,rfl,rfl⟩
    | some i' =>
      simp only [hm]
      have hz : 2*j+1≠0 := by omega
      have hShadow (d : Direction) (r : Symbol) (v : InputSymbol) :
          RowStride.action m (RowStride.shadow p' b d) v r a=
            .next ((RowStride.codec q).symm (RowStride.retreat p' d)) (RowStride.padding b)
              .stay (if d=.right then .right else .left) := by
        cases d <;> rfl
      have hNext (d : Direction) :
          F (RowStride.active (RowStride.shadow p' b d) i' (2*j+1)
              (put (RowStride.spread t) (2*j) b)) a =
            RowStride.active (RowStride.retreat p' d) i'
              (if d=.right then 2*j+1+1 else 2*j)
              (put (put (RowStride.spread t) (2*j) b) (2*j+1) (RowStride.padding b)) := by
        simp only [F,TwoTrack.step,RowStride.widen,RowStride.active,Equiv.apply_symm_apply,hShadow]
        cases d <;> simp [move,moveNat,hz]
      rw [hNext]
      refine ⟨?_,?_,?_⟩
      · simp [atExit,widthExit,RowStride.active,RowStride.shadow]
      · simp [atExit,widthExit,RowStride.active,RowStride.retreat]
      · cases dj <;> by_cases hj : j=0 <;>
          simp [F,TwoTrack.step,RowStride.widen,RowStride.active,RowStride.action,
            RowStride.retreat,RowStride.realign,RowStride.retreatMove,move,moveNat,atExit,widthExit,hj]

theorem widen_first_exit {q c n : ℕ} (m : Source q c) (x : Fin n→Bool)
    (g : Fin q→Bool) {u v : Config q n} {as : List (Fin c)}
    (h : FirstExit m x g u as v) :
    FirstExit (RowStride.widen m) x (widthExit g) (RowStride.encode u) (expand as) (RowStride.encode v) := by
  induction h with
  | @done p hp => exact .done ((widthExit_encode g p).trans hp)
  | @more p a ws v hp _ ih =>
    have hP := (widthExit_encode g p).trans hp
    obtain ⟨h₁,h₂,h₃⟩ := widthPhase_intermediate m x g p a
    refine .more hP (.more h₁ (.more h₂ (.more h₃ ?_)))
    have hFour := RowStride.four_steps m x p a a a a
    simp only [read_cons,read_nil] at hFour
    rw [hFour]
    exact ih

def lengthExit : (r : ℕ) → Fin (RowStride.sizeN r 7)→Bool
  | 0,p => p.val=6
  | r+1,p => widthExit (lengthExit r) p

theorem serial_length_first_exit {n : ℕ} (x : Fin n→Bool)
    (p u : Config 7 n) (as : List (Fin 1)) (h : read (TwoTrack.step Length.program x) p as=u)
    (hu : atExit (lengthExit 0) u=true) :
    ∃ bs, bs.length≤as.length ∧ FirstExit Length.program x (lengthExit 0) p bs u ∧
      ∀ bound, BoundedTrace Length.program x bound p as → BoundedTrace Length.program x bound p bs := by
  have hSticky : ∀ s : Config 7 n, atExit (lengthExit 0) s=true →
      ∀ a : Fin 1,TwoTrack.step Length.program x s a=s := by
    intro s hs a
    rcases s with _|(_|⟨j,i,k,t⟩)
    · contradiction
    · contradiction
    · have hj : j=6 := Fin.ext (by simpa [lengthExit,atExit] using hs)
      subst j
      simp [TwoTrack.step,Length.program,Length.action,move,moveNat,Counter.put_same,
        show (6 : Fin 7).val=6 by decide]
  induction as generalizing p with
  | nil =>
    change p=u at h
    subst u
    exact ⟨[],le_rfl,.done hu,fun _ ht => ht⟩
  | cons a as ih =>
    cases he : atExit (lengthExit 0) p with
    | false =>
      rw [read_cons] at h
      obtain ⟨bs,hB,hE,hS⟩ := ih _ h
      refine ⟨a::bs,by simp only [List.length_cons]; omega,.more he hE,?_⟩
      intro bound hT
      cases hT with
      | cons hStart hTail => exact .cons hStart (hS _ hTail)
    | true =>
      have heq : read (TwoTrack.step Length.program x) p (a::as)=p := by
        generalize a::as=cs
        induction cs with
        | nil => rfl
        | cons d ds ih => rw [read_cons,hSticky p he d,ih]
      have hpu : p=u := heq.symm.trans h
      rw [←hpu]
      exact ⟨[],Nat.zero_le _,.done he,fun _ ht => .nil ht.initial_head_le⟩

theorem widened_length_first_exit {n : ℕ} (x : Fin n→Bool) (r : ℕ)
    (p u : Config 7 n) (as : List (Fin 1))
    (h : FirstExit Length.program x (lengthExit 0) p as u) :
    FirstExit (RowStride.widenN Length.program r) x (lengthExit r) (RowStride.encodeN p r)
      (RowStride.expandN as r) (RowStride.encodeN u r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    simpa only [RowStride.widenN,RowStride.encodeN,RowStride.expandN,lengthExit] using
      widen_first_exit _ x (lengthExit r) ih

end P13.Diagnostics.Indexed.PhysicalAdapter
