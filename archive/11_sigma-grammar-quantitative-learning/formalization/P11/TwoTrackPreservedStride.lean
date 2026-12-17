import P11.TwoTrackRowStride
import P11.TwoTrackCounter
import P11.TwoTrackSequence

/-! A live two-lane tape, unlike the initialization-only zero-padding
stride. The subroutine touches only the even lane. In the intervening
odd cell the original symbol is rewritten unchanged; caller data in
that lane survives. Each source transition costs two virtual steps. -/
namespace P11.Complexity.WorkTape.TwoTrack.PreservedStride

open P11.FixedTyping.LabelledGraph
open RowStride (Stage entry retreat)

def weave (t a : ℕ → Symbol) (p : ℕ) : Symbol := if p%2=0 then t (p/2) else a (p/2)

@[simp] theorem weave_even (t a : ℕ → Symbol) (j : ℕ) : weave t a (2*j)=t j := by
  simp [weave,show 2*j%2=0 by omega,show (2*j)/2=j by omega]

@[simp] theorem weave_odd (t a : ℕ → Symbol) (j : ℕ) : weave t a (2*j+1)=a j := by
  simp [weave,show (2*j+1)%2≠0 by omega,show (2*j+1)/2=j by omega]

theorem weave_put (t a : ℕ → Symbol) (j : ℕ) (v : Symbol) :
    put (weave t a) (2*j) v=weave (put t j v) a := by
  funext p
  by_cases h : p=2*j
  · simp [h,put]
  · by_cases he : p%2=0
    · have hn : p/2≠j := by omega
      simp [weave,put,h,he,hn]
    · simp [weave,put,h,he]

@[simp] theorem weave_odd_put (t a : ℕ → Symbol) (j : ℕ) :
    put (weave t a) (2*j+1) (a j)=weave t a := by
  rw [←weave_odd t a j,Counter.put_same]

private def firstMove : Direction → Direction
  | .left => .left
  | _ => .right

private def secondMove : Direction → Direction
  | .right => .right
  | _ => .left

def action {q c : ℕ} (m : Source q c) (s : Stage q) (x : InputSymbol)
    (b : Symbol) (a : Fin c) : Op (RowStride.size q) :=
  let next := fun s b di dj => Op.next ((RowStride.codec q).symm s) b di dj
  match s with
  | .inl p =>
    match m.action p x b a with
    | .accept => .accept
    | .reject => .reject
    | .next u z di dj => next (retreat u dj) z di (firstMove dj)
  | .inr (.inr (.inl (u,d))) => next (entry u) b .stay (secondMove d)
  | _ => .reject

def program {q c : ℕ} (m : Source q c) : Source (RowStride.size q) c where
  initial := (RowStride.codec q).symm (entry m.initial)
  action p := action m (RowStride.codec q p)

def encode {q n : ℕ} (aux : ℕ → Symbol) : Config q n → Config (RowStride.size q) n
  | none => none
  | some none => some none
  | some (some (p,i,j,t)) => RowStride.active (entry p) i (2*j) (weave t aux)

def exit {q : ℕ} (e : Fin q → Bool) (p : Fin (RowStride.size q)) : Bool :=
  match RowStride.codec q p with
  | .inl u => e u
  | _ => false

@[simp] theorem at_exit {q n : ℕ} (e : Fin q → Bool) (aux : ℕ → Symbol) (u : Config q n) :
    atExit (exit e) (encode aux u)=atExit e u := by
  rcases u with _ | (_ | ⟨p,i,j,t⟩) <;> simp [encode,atExit,exit,RowStride.active,entry]

@[simp] theorem head_encoded {q n : ℕ} (aux : ℕ → Symbol) (u : Config q n) :
    head (encode aux u)=2*head u := by
  rcases u with _ | (_ | ⟨s,i,j,t⟩) <;> rfl

private theorem micro {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (s : Stage q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (a : Fin c) :
    step (program m) input (RowStride.active s i j t) a =
      match action m s (readInput input i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next u z di dj =>
        match move di i,moveNat dj j with
        | some i',some j' => some (some (u,i',j',put t j z))
        | _,_ => some none := by
  simp only [step,program,RowStride.active,Equiv.apply_symm_apply]
  cases action m s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next u z di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]

/-- The second choice is ignored, and all odd cells survive. -/
theorem two_steps {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (aux : ℕ → Symbol) (s : Config q n) (a d : Fin c) :
    read (step (program m) input) (encode aux s) [a,d]=encode aux (step m input s a) := by
  rcases s with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  change read (step (program m) input) (RowStride.active (entry p) i (2*j) (weave t aux)) [a,d]=_
  rw [read_cons,micro]
  simp only [action,entry,weave_even,step]
  cases h : m.action p (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next u z di dj =>
    cases hi : move di i with
    | none => simp [hi,read_cons,read_nil,encode,step]
    | some i' =>
      cases dj with
      | right =>
        simp only [hi,firstMove,moveNat]
        change read (step (program m) input) (RowStride.active (retreat u .right) i' (2*j+1)
          (put (weave t aux) (2*j) z)) [d]=_
        rw [read_cons,micro]
        simp [action,retreat,secondMove,move,moveNat,Counter.put_same,read_nil,weave_put,encode,RowStride.active,
          show 2*j+1+1=2*(j+1) by omega]
      | stay =>
        simp only [hi,firstMove,moveNat]
        change read (step (program m) input) (RowStride.active (retreat u .stay) i' (2*j+1)
          (put (weave t aux) (2*j) z)) [d]=_
        rw [read_cons,micro]
        simp [action,retreat,secondMove,move,moveNat,Counter.put_same,read_nil,weave_put,encode,RowStride.active,
          show 2*j+1≠0 by omega]
      | left =>
        by_cases hj : j=0
        · subst j; simp [hi,firstMove,moveNat,read_cons,read_nil,encode,step]
        · have hfirst : moveNat .left (2*j)=some (2*j-1) := by simp [moveNat,show 2*j≠0 by omega]
          simp only [hi,firstMove,hfirst,moveNat,if_neg hj,if_neg (show 2*j≠0 by omega)]
          change read (step (program m) input) (RowStride.active (retreat u .left) i' (2*j-1)
            (put (weave t aux) (2*j) z)) [d]=_
          rw [read_cons,micro]
          simp [action,retreat,secondMove,move,moveNat,Counter.put_same,read_nil,weave_put,encode,RowStride.active,
            show 2*j-1≠0 by omega,show 2*j-1-1=2*(j-1) by omega]

def pairs {c : ℕ} : List (Fin c) → List (Fin c)
  | [] => []
  | a::w => a::a::pairs w

@[simp] theorem pairs_length {c : ℕ} (w : List (Fin c)) : (pairs w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [pairs,ih]; omega

theorem packed_replay {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (aux : ℕ → Symbol) (s : Config q n) (w : List (Fin c)) :
    read (step (program m) input) (encode aux s) (pairs w)=encode aux (read (step m input) s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change read (step (program m) input) (encode aux s) ([a,a]++pairs w)=_
    rw [read_append,two_steps,ih,read_cons]

theorem middle_not_exit {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (e : Fin q → Bool) (aux : ℕ → Symbol) (s : Config q n) (a : Fin c) :
    atExit (exit e) (step (program m) input (encode aux s) a)=false := by
  rcases s with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  change atExit _ (step (program m) input (RowStride.active (entry p) i (2*j) (weave t aux)) a)=false
  rw [micro]
  simp only [action,entry,weave_even]
  cases m.action p (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next u v di dj =>
    cases hi : move di i <;> cases hj : moveNat (firstMove dj) (2*j) <;>
      simp [hi,hj,atExit,exit,retreat]

private theorem middle_bound {q c n k : ℕ} (m : Source q c) (input : Fin n → Bool)
    (aux : ℕ → Symbol) (u : Config q n) (a : Fin c) (h : head u≤k) :
    head (step (program m) input (encode aux u) a)≤2*k+1 := by
  rcases u with _ | (_ | ⟨p,i,j,t⟩)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  change j≤k at h
  change head (step (program m) input (RowStride.active (entry p) i (2*j) (weave t aux)) a)≤_
  rw [micro]
  simp only [action,entry,weave_even]
  cases m.action p (readInput input i) (t j) a with
  | accept => exact Nat.zero_le _
  | reject => exact Nat.zero_le _
  | next u v di dj =>
    cases hi : move di i
    · simp [hi,head]
    · cases dj with
      | stay => simpa [hi,firstMove,moveNat,head] using h
      | right => simpa [hi,firstMove,moveNat,head] using h
      | left =>
        by_cases hj : j=0
        · simp [hi,firstMove,moveNat,head,hj]
        · simp [hi,firstMove,moveNat,head,hj]; omega

theorem bounded_pairs {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    (aux : ℕ → Symbol) {s : Config q n} {w : List (Fin c)} (h : BoundedTrace m input k s w) :
    BoundedTrace (program m) input (2*k+1) (encode aux s) (pairs w) := by
  induction h with
  | nil h => exact .nil (by rw [head_encoded]; omega)
  | @cons s a w hs _ ih =>
    have he := two_steps m input aux s a a
    simp only [read_cons,read_nil] at he
    refine .cons (by rw [head_encoded]; omega) (.cons (middle_bound m input aux s a hs) ?_)
    rwa [he]

theorem first_pairs {q c n : ℕ} {m : Source q c} {input : Fin n → Bool}
    (e : Fin q → Bool) (aux : ℕ → Symbol) {s u : Config q n} {w : List (Fin c)}
    (h : FirstExit m input e s w u) :
    FirstExit (program m) input (exit e) (encode aux s) (pairs w) (encode aux u) := by
  induction h with
  | done h => exact .done (by simpa only [at_exit] using h)
  | @more s a w u hf _ ih =>
    have he := two_steps m input aux s a a
    simp only [read_cons,read_nil] at he
    refine .more (by simpa only [at_exit] using hf) (.more (middle_not_exit m input e aux s a) ?_)
    rwa [he]


/-- Conversely, arbitrary first-return choices have an even number
of steps; every second choice is ignored, and the returned odd lane
is identical to the caller's original lane. -/
theorem first_inverse {q c n k : ℕ} (m : Source q c) (input : Fin n → Bool) (e : Fin q → Bool)
    (aux : ℕ → Symbol) (s : Config q n) (v : Config (RowStride.size q) n) (w : List (Fin c))
    (h : FirstExit (program m) input (exit e) (encode aux s) w v)
    (hs : BoundedTrace (program m) input (2*k+1) (encode aux s) w) :
    ∃ u z, v=encode aux u ∧ w.length=2*z.length ∧ FirstExit m input e s z u ∧
      BoundedTrace m input k s z := by
  match w with
  | [] =>
    cases h with
    | done he =>
      exact ⟨s,[],rfl,rfl,.done (by simpa only [at_exit] using he),
        .nil (by have hh := hs.initial_head_le; rw [head_encoded] at hh; omega)⟩
  | a::[] =>
    cases h with
    | more _ h =>
      cases h with
      | done he => rw [middle_not_exit] at he; cases he
  | a::d::w =>
    cases h with
    | more he h =>
      cases h with
      | more _ h =>
        cases hs with
        | cons hb hs =>
          cases hs with
          | cons _ hs =>
            have hx := two_steps m input aux s a d
            simp only [read_cons,read_nil] at hx
            rw [hx] at h hs
            obtain ⟨u,z,rfl,hz,h₁,h₂⟩ := first_inverse m input e aux _ _ w h hs
            refine ⟨u,a::z,rfl,by simp only [List.length_cons]; omega,
              .more (by simpa only [at_exit] using he) h₁,.cons ?_ h₂⟩
            rw [head_encoded] at hb
            omega
  termination_by w.length


/-- Two lane steps per source step and four binary steps per lane
step. Auxiliary symbols at all odd virtual cells are unchanged. -/
theorem compiled_framed {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    (aux : ℕ → Symbol) {s : Config q n} {w : List (Fin c)} (h : BoundedTrace m input k s w) :
    let z := TwoTrack.expand (pairs w)
    let M := compile (program m)
    z.length=8*w.length ∧ Within M input (4*k+3) (TwoTrack.encode (encode aux s)) z ∧
      read (unboundedStep M input) (TwoTrack.encode (encode aux s)) z=
        TwoTrack.encode (encode aux (read (step m input) s w)) := by
  refine ⟨?_,?_,?_⟩
  · rw [Counter.expand_length,pairs_length]; omega
  · have hb := (bounded_pairs aux h).expand
    simpa only [show 2*(2*k+1)+1=4*k+3 by omega] using hb
  · rw [read_expand,packed_replay]

end P11.Complexity.WorkTape.TwoTrack.PreservedStride
