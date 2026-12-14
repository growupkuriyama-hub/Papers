import P13.PhysicalTableRead.TwoTrackDriverFirstExit

/-! Bounded recorded-head motion, including boundary rejection,
on the actual register bank. The right-hand limit is supplied as
a stored ordinal; overflow at word width is not used as a
surrogate for crossing the source tape's boundary. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def headDriver {C : ℕ} (d : Direction) (one addr scratch limit : Fin C) : Driver C 5 1 where
  entry := 0
  cmd p :=
    if p=0 then
      match d with
      | .stay => ⟨.copy,addr,addr,false⟩
      | .left => ⟨.subtract,one,addr,false⟩
      | .right => ⟨.add,one,addr,false⟩
    else if p=1 then ⟨.copy,addr,scratch,false⟩
    else if p=2 then ⟨.subtract,limit,scratch,false⟩
    else ⟨.copy,addr,addr,false⟩
  branch p f _ _ :=
    if p=0 then
      match d with
      | .stay => .next 3 .stay
      | .left => .next (if f then 4 else 3) .stay
      | .right => .next (if f then 4 else 1) .stay
    else if p=1 then .next 2 .stay
    else if p=2 then .next (if f then 3 else 4) .stay
    else .accept

def headDone (p : Fin 5) : Bool := 3≤p.val

def moveTag {lim : ℕ} (res : Option (Fin lim)) : Fin 5 :=
  if res.isSome then 3 else 4

private theorem column_bound {C : ℕ} (j : Fin C) (w : List (Row C)) :
    value (column j w)<2^w.length := by
  simpa only [column,List.length_map] using TwoTrack.Counter.value_lt (column j w)

private theorem subtraction_flag {C : ℕ} (src dst : Fin C) (w : List (Row C)) :
    (evaluate .subtract src dst false w).1=true ↔ value (column dst w)<value (column src w) := by
  have h := subtract_value src dst false w
  have hb := column_bound dst (evaluate .subtract src dst false w).2
  rw [eval_length] at hb
  cases hs : (evaluate .subtract src dst false w).1
  · simp only [hs,Register.bit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] at h ⊢
    exact ⟨False.elim,fun hlt => by omega⟩
  · rw [hs,show Register.bit false=0 by decide,show Register.bit true=1 by decide,Nat.add_zero,Nat.mul_one] at h
    exact ⟨fun _ => by omega,fun _ => rfl⟩

private theorem add_no_overflow {C : ℕ} (src dst : Fin C) (w : List (Row C))
    (hFit : value (column dst w)+value (column src w)<2^w.length) :
    let z := evaluate .add src dst false w
    z.1=false ∧ value (column dst z.2)=value (column dst w)+value (column src w) := by
  dsimp only
  have h := add_value src dst false w
  cases hs : (evaluate .add src dst false w).1 <;> simp [hs,Register.bit] at h ⊢ <;> omega

theorem head_move_until {C n lim : ℕ} (d : Direction) (one addr scratch limit : Fin C)
    (hLS : limit≠scratch) (hAS : addr≠scratch)
    (x : Fin n→Bool) (i : Fin (n+2)) (w : List (Row C)) (j : Fin lim)
    (hOne : value (column one w)=1) (hAddr : value (column addr w)=j.val) (hLim : value (column limit w)=lim) :
    ∃ (out : List (Row C)) (steps : ℕ), steps≤3 ∧
      Until (headDriver d one addr scratch limit) x headDone ⟨0,i,w⟩
        (List.replicate steps 0) ⟨moveTag (move d j),i,out⟩ ∧
      (∀ j',move d j=some j' → value (column addr out)=j'.val) ∧
      (∀ k,k≠addr → k≠scratch → column k out=column k w) := by
  cases d with
  | stay =>
    let z := (evaluate .copy addr addr false w).2
    have hStep : nextLive (headDriver .stay one addr scratch limit) x ⟨0,i,w⟩ 0=some ⟨3,i,z⟩ := by
      simp [nextLive,headDriver,Command.effect,move,z]
    refine ⟨z,1,by decide,?_,?_,fun k hk _ => other_column .copy addr addr k false w hk⟩
    · exact .more rfl hStep (.done rfl)
    · intro j' hj
      have he := Option.some.inj hj
      subst j'
      change value (column addr (evaluate .copy addr addr false w).2)=j.val
      rw [copy_destination,hAddr]
  | left =>
    let z := evaluate .subtract one addr false w
    have hFlag : z.1=true ↔ j.val=0 := by
      have h := subtraction_flag one addr w
      rw [hOne,hAddr] at h
      exact h.trans (by omega)
    let stop : Fin 5 := if z.1 then 4 else 3
    have hStep : nextLive (headDriver .left one addr scratch limit) x ⟨0,i,w⟩ 0=some ⟨stop,i,z.2⟩ := by
      simp [nextLive,headDriver,Command.effect,move,z,stop]
    have hDone : headDone stop=true := by cases hz : z.1 <;> simp [headDone,stop,hz] <;> decide
    have hTag : moveTag (move .left j)=stop := by
      by_cases hj : j.val=0
      · simp [move,moveTag,hj,stop,hFlag.mpr hj]
      · have hF : z.1=false := Bool.eq_false_of_not_eq_true (fun he => hj (hFlag.mp he))
        simp [move,moveTag,hj,stop,hF]
    refine ⟨z.2,1,by decide,?_,?_,fun k hk _ => other_column .subtract one addr k false w hk⟩
    · rw [hTag]
      exact .more rfl hStep (.done hDone)
    · intro j' hJ
      by_cases hj : j.val=0
      · simp [move,hj] at hJ
      · have hf : z.1=false := Bool.eq_false_of_not_eq_true (fun h => hj (hFlag.mp h))
        have h := subtract_value one addr false w
        change value (column addr z.2)+value (column one w)+Register.bit false=
          value (column addr w)+2^w.length*Register.bit z.1 at h
        rw [hOne,hAddr,hf,show Register.bit false=0 by decide,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at h
        simp only [move,hj,if_false,Option.some.injEq] at hJ
        subst j'
        exact Nat.eq_sub_of_add_eq h
  | right =>
    let z := evaluate .add one addr false w
    let y := (evaluate .copy addr scratch false z.2).2
    let u := evaluate .subtract limit scratch false y
    have hj := j.isLt
    have hL := column_bound limit w
    rw [hLim] at hL
    have hFit : value (column addr w)+value (column one w)<2^w.length := by rw [hAddr,hOne]; omega
    have ⟨hZ,hV⟩ := add_no_overflow one addr w hFit
    change z.1=false at hZ
    change value (column addr z.2)=_ at hV
    rw [hAddr,hOne] at hV
    have hLimZ : value (column limit z.2)=lim := by
      have hn : limit≠addr := fun h => by rw [h] at hLim; omega
      exact (congrArg value (other_column .add one addr limit false w hn)).trans hLim
    have hY : value (column scratch y)=j.val+1 := (congrArg value (copy_destination addr scratch false z.2)).trans hV
    have hLimitY : value (column limit y)=lim :=
      (congrArg value (other_column .copy addr scratch limit false z.2 hLS)).trans hLimZ
    have hFlag : u.1=true ↔ j.val+1 < lim := by
      have h := subtraction_flag limit scratch y
      rwa [hY,hLimitY] at h
    let stop : Fin 5 := if u.1 then 3 else 4
    have hT0 : nextLive (headDriver .right one addr scratch limit) x ⟨0,i,w⟩ 0=some ⟨1,i,z.2⟩ := by
      simp [nextLive,headDriver,Command.effect,move,z,←show z=evaluate .add one addr false w from rfl,hZ]
    have hT1 : nextLive (headDriver .right one addr scratch limit) x ⟨1,i,z.2⟩ 0=some ⟨2,i,y⟩ := by
      simp [nextLive,headDriver,Command.effect,move,y]
    have hT2 : nextLive (headDriver .right one addr scratch limit) x ⟨2,i,y⟩ 0=some ⟨stop,i,u.2⟩ := by
      simp [nextLive,headDriver,Command.effect,move,u,stop]
    have hDone : headDone stop=true := by cases hz : u.1 <;> simp [headDone,stop,hz] <;> decide
    have hTag : moveTag (move .right j)=stop := by
      by_cases h : j.val+1 < lim
      · simp [move,moveTag,h,stop,hFlag.mpr h]
      · have hf : u.1=false := Bool.eq_false_of_not_eq_true (fun H => h (hFlag.mp H))
        simp [move,moveTag,h,stop,hf]
    refine ⟨u.2,3,le_rfl,?_,?_,?_⟩
    · rw [hTag]
      exact .more rfl hT0 (.more rfl hT1 (.more rfl hT2 (.done hDone)))
    · intro k hk
      by_cases h : j.val+1 < lim
      · have he : (⟨j.val+1,h⟩ : Fin lim)=k := by simpa [move,h] using hk
        subst k
        exact (congrArg value ((other_column .subtract limit scratch addr false y hAS).trans
          (other_column .copy addr scratch addr false z.2 hAS))).trans hV
      · simp [move,h] at hk
    · intro k hka hks
      exact (other_column .subtract limit scratch k false y hks).trans
        ((other_column .copy addr scratch k false z.2 hks).trans (other_column .add one addr k false w hka))

theorem compiled_head_move {C n lim : ℕ} (d : Direction) (one addr scratch limit : Fin C)
    (hLS : limit≠scratch) (hAS : addr≠scratch) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (w : List (Row C)) (j : Fin lim)
    (hOne : value (column one w)=1) (hAddr : value (column addr w)=j.val) (hLim : value (column limit w)=lim)
    (hl : t b=marker) (hw : Rows t (b+1) w) (hr : t (b+1+C*w.length)=marker) :
    let D := headDriver d one addr scratch limit
    let start := encode (driveStart D 0 i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤12*(4*(C*w.length)+3) ∧
      Within (compile (drive D)) x (2*(b+1+C*w.length)+1) start as ∧
      read (unboundedStep (compile (drive D)) x) start as =
        encode (driveStart D (moveTag (move d j)) i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=w.length ∧
      (∀ j',move d j=some j' → value (column addr out)=j'.val) ∧
      (∀ k,k≠addr → k≠scratch → column k out=column k w) ∧
      (∀ k,k≤b ∨ b+C*w.length<k → u k=t k) := by
  obtain ⟨out,steps,hSteps,hExec,hMove,hKeep⟩ := head_move_until d one addr scratch limit hLS hAS
    x i w j hOne hAddr hLim
  obtain ⟨as,u,hL,hSp,hR,hRows,hFrame⟩ := hExec.live.replay b t hl hw hr
  refine ⟨expand as,u,out,?_,hSp.expand,?_,hRows,hExec.live.width,hMove,hKeep,hFrame⟩
  · rw [Counter.expand_length]
    have H := Nat.mul_le_mul_left 4 ((by simpa only [List.length_replicate] using hL :
      as.length≤steps*(4*(C*w.length)+3)).trans (Nat.mul_le_mul_right _ hSteps))
    simpa only [←Nat.mul_assoc] using H
  · rw [read_expand,hR]

end P13.Diagnostics.Indexed.PhysicalAdapter
