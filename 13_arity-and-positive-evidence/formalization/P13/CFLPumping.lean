import P13.CrossingPumping
import P13.ParikhSmallCut

/-! A literal, rather than additive, repeated-label cut in binary CFGs.
Nullable and unit rules are allowed: a node-minimal parse of the same
word forbids a cut that deletes zero terminal symbols. -/
namespace P13.CFGPumping
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.Parikh

variable {N A : Type*} {G : NullableBinaryCFG N A}

def Frame.sides {H : N} : ∀ {X}, Frame G H X→List A×List A
  | _, .hole => ([],[])
  | _, .unit _ c => sides c
  | _, .left _ c q => ((sides c).1,(sides c).2++q.yield)
  | _, .right _ q c => (q.yield++(sides c).1,(sides c).2)

theorem frame_yield {H X : N} (c : Frame G H X) (p : G.Parse H) :
    (c.fill p).yield=(Frame.sides c).1++p.yield++(Frame.sides c).2 := by
  induction c with
  | hole => simp [Frame.fill,Frame.sides]
  | unit _ _ ih => simpa only [Frame.fill,Frame.sides,Parse.yield] using ih
  | left _ _ _ ih => simp only [Frame.fill,Frame.sides,Parse.yield,ih,List.append_assoc]
  | right _ _ _ ih => simp only [Frame.fill,Frame.sides,Parse.yield,ih,List.append_assoc]

theorem yield_le_exp_height {X : N} (p : G.Parse X) : p.yield.length≤2^(height p) := by
  induction p with
  | empty _ => simp [Parse.yield,height]
  | leaf _ => simp [Parse.yield,height]
  | unit _ p ih =>
    exact ih.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  | fork _ p q ihp ihq =>
    have hp := ihp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (height p) (height q)))
    have hq := ihq.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (height p) (height q)))
    simp only [Parse.yield,List.length_append,height,pow_succ]
    omega

/-- Pick a deepest subtree with a repeated label. Its children are
simple, so the entire pumped window, not only the frame, is short. -/
theorem literal_small_cut [DecidableEq N] [Fintype N] {X : N}
    (p : G.Parse X) (h : ¬Simple p) :
    ∃ (Y : N) (outer : Frame G Y X) (inner : Frame G Y Y) (t : G.Parse Y),
      p=outer.fill (inner.fill t) ∧ 0 < inner.frameNodes ∧
      height (inner.fill t)≤Fintype.card N+1 := by
  classical
  have bd {X : N} (p : G.Parse X) (h : Simple p) : height p≤Fintype.card N :=
    (simple_height p h).trans (Finset.card_le_univ _)
  induction p with
  | empty _ => exact (h trivial).elim
  | leaf _ => exact (h trivial).elim
  | @unit X Y r p ih =>
    by_cases hs : Simple p
    · have hx : X∈support p := by
        by_contra hh
        exact h ⟨hh,hs⟩
      obtain ⟨c,t,rfl⟩ := locate p hx
      exact ⟨X,.hole,.unit r c,t,rfl,by simp [Frame.frameNodes],Nat.add_le_add_right (bd _ hs) 1⟩
    · obtain ⟨Z,o,i,t,he,hn,hh⟩ := ih hs
      exact ⟨Z,.unit r o,i,t,by simp [Frame.fill,he],hn,hh⟩
  | @fork X Y Z r p q ihp ihq =>
    by_cases hp : Simple p
    · by_cases hq : Simple q
      · have hh := Nat.add_le_add_right (max_le (bd p hp) (bd q hq)) 1
        by_cases hl : X∈support p
        · obtain ⟨c,t,rfl⟩ := locate p hl
          exact ⟨X,.hole,.left r c q,t,rfl,by simp [Frame.frameNodes],hh⟩
        · have hr : X∈support q := by
            by_contra hr
            exact h ⟨hl,hr,hp,hq⟩
          obtain ⟨c,t,rfl⟩ := locate q hr
          exact ⟨X,.hole,.right r p c,t,rfl,by simp [Frame.frameNodes],hh⟩
      · obtain ⟨H,o,i,t,he,hn,hh⟩ := ihq hq
        exact ⟨H,.right r p o,i,t,by simp [Frame.fill,he],hn,hh⟩
    · obtain ⟨H,o,i,t,he,hn,hh⟩ := ihp hp
      exact ⟨H,.left r o q,i,t,by simp [Frame.fill,he],hn,hh⟩

def iterateFill {X : N} (c : Frame G X X) (p : G.Parse X) : ℕ→G.Parse X
  | 0 => p
  | n+1 => c.fill (iterateFill c p n)

theorem iterate_yield {X : N} (c : Frame G X X) (p : G.Parse X) (n : ℕ) :
    (iterateFill c p n).yield =
      (List.replicate n (Frame.sides c).1).flatten++p.yield++
        (List.replicate n (Frame.sides c).2).flatten := by
  induction n with
  | zero => simp [iterateFill]
  | succ n ih =>
    simp only [iterateFill,frame_yield,ih,List.append_assoc]
    rw [show List.replicate (n+1) (Frame.sides c).1 =
      (Frame.sides c).1::List.replicate n (Frame.sides c).1 by rfl]
    rw [show List.replicate (n+1) (Frame.sides c).2 =
      List.replicate n (Frame.sides c).2++[(Frame.sides c).2] by
        rw [List.replicate_add]; rfl]
    simp [List.append_assoc]

/-- Fixed binary grammars with arbitrary empty and unit rules satisfy
the full CFL pumping conclusion, with an explicit window bound. -/
theorem nullable_binary_pumping [Fintype N] (X : N) (w : List A)
    (hw : ∃ p : G.Parse X,p.yield=w) (hl : 2^(Fintype.card N+1)≤w.length) :
    ∃ u v x y z : List A, w=u++(v++x++y)++z ∧
      (v++x++y).length≤2^(Fintype.card N+1) ∧ v++y≠[] ∧
      ∀ n : ℕ, ∃ p : G.Parse X,p.yield=u++(List.replicate n v).flatten++x++
        (List.replicate n y).flatten++z := by
  classical
  have ex : ∃ k, ∃ p : G.Parse X,p.yield=w ∧ nodes p=k := by
    obtain ⟨p,he⟩ := hw
    exact ⟨_,p,he,rfl⟩
  obtain ⟨p,hp,hn⟩ := Nat.find_spec ex
  have hnS : ¬Simple p := by
    intro hs
    have hH := (simple_height p hs).trans (Finset.card_le_univ _)
    have h := (yield_le_exp_height p).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hH)
    rw [hp] at h
    simp only [pow_succ] at hl
    have hpw : 0<2^(Fintype.card N) := Nat.pow_pos (by decide)
    omega
  obtain ⟨Y,o,i,t,rfl,hNodes,hWindow⟩ := literal_small_cut p hnS
  refine ⟨(Frame.sides o).1,(Frame.sides i).1,t.yield,(Frame.sides i).2,(Frame.sides o).2,
    ?_,?_,?_,?_⟩
  · rw [←hp,frame_yield o,frame_yield i]
  · rw [←frame_yield i]
    exact (yield_le_exp_height _).trans (Nat.pow_le_pow_right (by decide) hWindow)
  · intro he
    have hp' : (o.fill t).yield=w := by
      rw [←hp,frame_yield o,frame_yield o,frame_yield i]
      have ha := List.append_eq_nil_iff.mp he
      simp [ha.1,ha.2]
    have hmin := Nat.find_min' ex ⟨o.fill t,hp',rfl⟩
    rw [←hn,o.nodes_fill,o.nodes_fill,i.nodes_fill] at hmin
    omega
  · intro n
    exact ⟨o.fill (iterateFill i t n),by rw [frame_yield o,iterate_yield]; simp [List.append_assoc]⟩

/-- The finite binary compiler transports literal words in both
directions, so the result applies to arbitrary finite RHSs. -/
theorem finite_cfg_pumping [Fintype N] [Fintype A] (C : GeneralCFG N A) :
    ∃ r>0, ∀ w : List A, FreeMonoid.ofList w∈C.lang → r≤w.length →
      ∃ u v x y z : List A, w=u++(v++x++y)++z ∧ (v++x++y).length≤r ∧
        v++y≠[] ∧ ∀ n : ℕ, FreeMonoid.ofList
          (u++(List.replicate n v).flatten++x++(List.replicate n y).flatten++z)∈C.lang := by
  classical
  let r := 2^(Fintype.card C.Label+1)
  refine ⟨r,Nat.pow_pos (by decide),?_⟩
  intro w hw hL
  obtain ⟨X,hX,y,hParse,he⟩ := hw
  have hy : y=w := congrArg FreeMonoid.toList he
  subst y
  have hB : ∃ p : C.binary.Parse (.inl X), p.yield=w :=
    C.encode_old hParse
  obtain ⟨u,v,x,y,z,hW,hWindow,hDel,hP⟩ := nullable_binary_pumping (.inl X) w hB hL
  refine ⟨u,v,x,y,z,hW,hWindow,hDel,?_⟩
  intro n
  obtain ⟨p,hp⟩ := hP n
  exact ⟨X,hX,p.yield,C.decode p,congrArg FreeMonoid.ofList hp⟩

/-- No ordinary finite CFG generates the crossing example, without
taking the CFL pumping property as an external hypothesis. -/
theorem crossing_not_generated_by_cfg [Fintype N] (C : GeneralCFG N P13.Examples.Crossing.Letter) :
    ¬∀ w : List P13.Examples.Crossing.Letter,
      FreeMonoid.ofList w∈C.lang ↔ P13.Examples.Crossing.wellFormed w := by
  intro hL
  apply P13.Examples.Crossing.crossing_not_pumping_down
  obtain ⟨r,hr,hP⟩ := finite_cfg_pumping C
  refine ⟨r,hr,?_⟩
  intro w hw hW
  obtain ⟨u,v,x,y,z,hE,hShort,hDel,hKeep⟩ := hP w ((hL w).mpr hw) hW
  refine ⟨u,v,x,y,z,hE,hShort,hDel,(hL _).mp ?_⟩
  simpa using hKeep 0

end P13.CFGPumping
