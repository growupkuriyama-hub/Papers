import P11.OutsideFactorPieces

/-! Locate the pure pieces by offsets in the literal yield. In the
grammar, at any depth only as many subtrees as there are cuts can
cross a cut. Positions exactly at the edge do not count. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

variable {N A : Type*} {G : BinaryCFG N A} {R : Rules N A} {X : N}

def boundaries : ℕ → List (List A) → List ℕ
  | _, [] => []
  | off, p::ps => (off+p.length)::boundaries (off+p.length) ps

@[simp] theorem boundaries_length (off : ℕ) (ps : List (List A)) :
    (boundaries off ps).length=ps.length := by
  induction ps generalizing off with
  | nil => rfl
  | cons x xs ih => simp [boundaries,ih]

/-- A nonempty interval containing no strictly internal end-of-piece
position is entirely contained in a single piece. -/
theorem inside_piece (ps : List (List A)) (base u n : ℕ)
    (hb : base≤u) (hn : 0<n) (hfull : u+n≤base+ps.flatten.length)
    (hcuts : ∀ j ∈ boundaries base ps, ¬(u<j ∧ j<u+n)) :
    ∃ w ∈ ps, ∃ l r, w=l++(ps.flatten.drop (u-base)).take n++r := by
  induction ps generalizing base with
  | nil => simp at hfull; omega
  | cons w ps ih =>
    have hfull' : u+n≤base+(w.length+ps.flatten.length) := by simpa using hfull
    by_cases hu : u<base+w.length
    · have hf : u+n≤base+w.length := by
        have hc := hcuts (base+w.length) (by simp [boundaries])
        omega
      have h₁ : u-base≤w.length := by omega
      have h₂ : n≤(w.drop (u-base)).length := by rw [List.length_drop]; omega
      refine ⟨w,List.mem_cons_self,w.take (u-base),(w.drop (u-base)).drop n,?_⟩
      rw [List.flatten_cons,List.drop_append_of_le_length h₁,List.take_append_of_le_length h₂]
      simp only [List.append_assoc,List.take_append_drop]
    · have hu' : base+w.length≤u := Nat.le_of_not_gt hu
      obtain ⟨t,ht,l,r,hr⟩ := ih (base+w.length) hu' (by omega) (fun j hj =>
        hcuts _ (by simp [boundaries,hj]))
      refine ⟨t,List.mem_cons_of_mem _ ht,l,r,?_⟩
      rw [List.flatten_cons,show u-base=w.length+(u-(base+w.length)) by omega,List.drop_append]
      exact hr

def cutsIn (cuts : Finset ℕ) (off len : ℕ) : Finset ℕ :=
  cuts.filter (fun i => off < i ∧ i < off+len)

theorem cutsIn_child_count (cuts : Finset ℕ) (off l r : ℕ) :
    (cutsIn cuts off l).card+(cutsIn cuts (off+l) r).card≤(cutsIn cuts off (l+r)).card := by
  have hd : Disjoint (cutsIn cuts off l) (cutsIn cuts (off+l) r) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [cutsIn,Finset.mem_filter] at hi hj
    omega
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_union,cutsIn,Finset.mem_filter] at hi ⊢
  rcases hi with ⟨hi,h₁,h₂⟩ | ⟨hi,h₁,h₂⟩ <;> exact ⟨hi,by omega,by omega⟩

def LeafBound (C : ℕ) : {X : N} → Deriv G R X → Prop
  | _, .leaf _ => 1≤C
  | _, .lit (w:=w) _ _ => w.length≤C
  | _, .unit _ p => LeafBound C p
  | _, .fork _ p q => LeafBound C p ∧ LeafBound C q

/-- We charge large subtrees to literal cut positions. Any subtree
with no interior cut is short, and literal leaves are short even
if they cross a cut. -/
theorem length_le_cuts (cuts : Finset ℕ) (C : ℕ) (p : Deriv G R X) (off : ℕ)
    (hL : LeafBound C p)
    (hsmall : ∀ Y (q : Deriv G R Y) (c : Context G R Y X), c.plug q=p →
      cutsIn cuts (off+c.leftWord.length) q.yield.length=∅ → q.yield.length≤C) :
    p.yield.length≤(1+2*(cutsIn cuts off p.yield.length).card*p.height)*C := by
  by_cases hc : cutsIn cuts off p.yield.length=∅
  · have hs := hsmall X p .hole rfl (by simpa [Context.leftWord] using hc)
    exact hs.trans (Nat.le_mul_of_pos_left _ (by omega))
  induction p generalizing off with
  | leaf => exact (show 1≤C from hL).trans (Nat.le_mul_of_pos_left _ (by omega))
  | lit => exact hL.trans (Nat.le_mul_of_pos_left _ (by omega))
  | @unit X Y h p ih =>
    have hsmall' : ∀ Z (q : Deriv G R Z) (c : Context G R Z Y), c.plug q=p →
        cutsIn cuts (off+c.leftWord.length) q.yield.length=∅ → q.yield.length≤C := by
      intro Z q c he hc'
      exact hsmall Z q (.unit h c) (by simp [Context.plug,he]) hc'
    have hh := ih off hL hsmall' hc
    exact hh.trans (Nat.mul_le_mul_right _ (by
      simp only [Deriv.yield,Deriv.height,Nat.mul_add]
      omega))
  | @fork X Y Z h p q ihp ihq =>
    have hsmall₁ : ∀ V (r : Deriv G R V) (c : Context G R V Y), c.plug r=p →
        cutsIn cuts (off+c.leftWord.length) r.yield.length=∅ → r.yield.length≤C :=
      fun V r c he hc' => hsmall V r (.left h c q) (by simp [Context.plug,he]) hc'
    have hsmall₂ : ∀ V (r : Deriv G R V) (c : Context G R V Z), c.plug r=q →
        cutsIn cuts (off+p.yield.length+c.leftWord.length) r.yield.length=∅ → r.yield.length≤C := by
      intro V r c he hc'
      apply hsmall V r (.right h p c)
      · simp [Context.plug,he]
      · simpa only [Context.leftWord,List.length_append,Nat.add_assoc] using hc'
    have hn (q : Deriv G R Z) (off : ℕ)
        (ha : cutsIn cuts off q.yield.length=∅ → q.yield.length≤C)
        (hb : cutsIn cuts off q.yield.length≠∅ →
          q.yield.length≤(1+2*(cutsIn cuts off q.yield.length).card*q.height)*C) :
        q.yield.length≤(1+2*(cutsIn cuts off q.yield.length).card*q.height)*C := by
      by_cases he : cutsIn cuts off q.yield.length=∅
      · exact (ha he).trans (Nat.le_mul_of_pos_left _ (by omega))
      · exact hb he
    have hh₁ : p.yield.length≤(1+2*(cutsIn cuts off p.yield.length).card*p.height)*C := by
      by_cases he : cutsIn cuts off p.yield.length=∅
      · have hs := hsmall₁ Y p .hole rfl (by simpa [Context.leftWord] using he)
        exact hs.trans (Nat.le_mul_of_pos_left _ (by omega))
      · exact ihp off hL.1 hsmall₁ he
    have hh₂ := hn q (off+p.yield.length)
      (fun he => hsmall₂ Z q .hole rfl (by simpa [Context.leftWord] using he))
      (ihq (off+p.yield.length) hL.2 hsmall₂)
    let n := (cutsIn cuts off (p.yield.length+q.yield.length)).card
    let l := (cutsIn cuts off p.yield.length).card
    let r := (cutsIn cuts (off+p.yield.length) q.yield.length).card
    let H := max p.height q.height
    have hsum : l+r≤n := cutsIn_child_count _ _ _ _
    simp only [Deriv.yield,List.length_append,Deriv.height] at hc ⊢
    have hpos : 0<n := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hc)
    change p.yield.length≤(1+2*l*p.height)*C at hh₁
    change q.yield.length≤(1+2*r*q.height)*C at hh₂
    change p.yield.length+q.yield.length≤(1+2*n*(H+1))*C
    have hpH := Nat.mul_le_mul_left (2*l) (Nat.le_max_left p.height q.height)
    have hqH := Nat.mul_le_mul_left (2*r) (Nat.le_max_right p.height q.height)
    have hmul : 2*l*H+2*r*H≤2*n*H := by
      rw [← Nat.add_mul,← Nat.mul_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum)
    refine (Nat.add_le_add hh₁ hh₂).trans ?_
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_add,Nat.mul_one]
    have hA := (Nat.add_le_add hpH hqH).trans hmul
    have hB : 2≤1+2*n := by omega
    calc
      _ = 2+(2*l*p.height+2*r*q.height) := by omega
      _ ≤ (1+2*n)+2*n*H := Nat.add_le_add hB hA
      _ = _ := by ac_rfl

end P11.FixedTyping.BinaryCFG.LiteralExtension
