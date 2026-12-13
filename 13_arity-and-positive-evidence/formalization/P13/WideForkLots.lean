import P13.WideForkCount
import P11.CFGCertifiedTiles

/-! Lift all counted branches of the maximal interval cover to a
single list of actual subtrees of the original parse. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG CutFrontier

variable {A N : Type*} {G : BinaryCFG N A}

theorem join_plug {X Y Z : N} (C : ParseContext G Y X) (D : ParseContext G Z Y)
    (p : Parse G Z) : (C.compose D).plug p=C.plug (D.plug p) := by
  induction C <;> simp [ParseContext.compose,ParseContext.plug, *]

theorem join_prefix {X Y Z : N} (C : ParseContext G Y X) (D : ParseContext G Z Y) :
    (C.compose D).prefixWord=C.prefixWord++D.prefixWord := by
  induction C <;> simp [ParseContext.compose,ParseContext.prefixWord,List.append_assoc, *]

def WideFork.extend {X Y : N} {p : Parse G X} {q : Parse G Y} {J : ℕ}
    (C : ParseContext G Y X) (hC : C.plug q=p) (w : WideFork q J) : WideFork p J :=
  ⟨w.label,w.focus,C.compose w.ctx,by rw [join_plug,w.original,hC],w.branch,w.wide⟩

theorem WideFork.extend_start {X Y : N} {p : Parse G X} {q : Parse G Y} {J : ℕ}
    (C : ParseContext G Y X) (hC : C.plug q=p) (w : WideFork q J) :
    (w.extend C hC).start=C.prefixWord.length+w.start := by
  simp only [WideFork.extend,WideFork.start,join_prefix,List.length_append]

private theorem sum_attach_map {B : Type*} (f : B→ℕ) (xs : List B) :
    (xs.attach.map (fun x => f x.val)).sum=(xs.map f).sum := by
  rw [List.attach_map_val]

/-- A list of wide branches of the original parse, comprising every
wide branch in its maximal whole-subtree cover of the interval. -/
theorem wide_forks_in_interval {X : N} (p : Parse G X) {T J l r : ℕ}
    (short : ShortChoice G T) (hJ : 1<J) (hlr : l<r) (hr : r≤p.yield.length) :
    ∃ rows : List (WideFork p J),
      (∀ w∈rows, l≤w.start ∧ w.stop≤r) ∧ rows.Pairwise WideFork.beforeOrAbove ∧
      r-l < (rows.length+2*p.height+1)*J := by
  classical
  obtain ⟨ts,hTile,hCtx,hN⟩ := interval_wide_fork_count p short hJ hlr hr
  let C (x : {x // x∈ts}) : ParseContext G x.val.2.1 X := Classical.choose (hCtx x.val x.property)
  have hC (x : {x // x∈ts}) : (C x).plug x.val.2.2.before=p ∧ x.val.1=(C x).prefixWord.length :=
    Classical.choose_spec (hCtx x.val x.property)
  let rowsFor (x : {x // x∈ts}) :=
    (wideForks J x.val.2.2.before).map (fun w => w.extend (C x) (hC x).1)
  let rows := ts.attach.flatMap rowsFor
  have hInside (x : {x // x∈ts}) (w : WideFork p J) (hw : w∈rowsFor x) :
      x.val.1≤w.start ∧ w.stop≤x.val.1+x.val.width := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    have hEnd := v.stop_le
    have hOff := (hC x).2
    constructor
    · rw [WideFork.extend_start,←hOff]; omega
    · change (v.extend (C x) (hC x).1).start+v.width≤_
      rw [WideFork.extend_start,←hOff]
      change v.start+v.width≤x.val.width at hEnd
      omega
  refine ⟨rows,?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨hl,hr⟩ := hTile.mem x.property
    obtain ⟨hs,he⟩ := hInside x w hm
    exact ⟨hl.trans hs,he.trans hr⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr ((wideForks_pairwise x.val.2.2.before J).imp ?_)
      intro u v huv
      unfold WideFork.beforeOrAbove WideFork.stop at *
      rw [WideFork.extend_start,WideFork.extend_start]
      change (C x).prefixWord.length+u.start+u.width≤(C x).prefixWord.length+v.start ∨
        (C x).prefixWord.length+u.start≤(C x).prefixWord.length+v.start ∧
        (C x).prefixWord.length+v.start+v.width≤(C x).prefixWord.length+u.start+u.width ∧
        v.width<u.width
      change u.start+u.width≤v.start ∨ u.start≤v.start ∧
        v.start+v.width≤u.start+u.width ∧ v.width<u.width at huv
      omega
    · have hAttach : ts.attach.Pairwise (fun x y => x.val.1+x.val.width≤y.val.1) := by
        have hh : (ts.attach.map (fun x => x.val)).Pairwise (fun x y : Located G => x.1+x.width≤y.1) := by
          have hm : ts.attach.map (fun x => x.val)=ts := (List.attach_map_val (l:=ts) (f:=id)).trans (List.map_id ts)
          rw [hm]
          exact hTile.ordered
        exact List.pairwise_map.mp hh
      exact hAttach.imp (fun h _ hw _ hv => ((hInside _ _ hw).2.trans (h.trans (hInside _ _ hv).1) |> Or.inl))
  · have hLen : rows.length=(ts.map fun x => wideForkCount J x.2.2.before).sum := by
      simp only [rows,List.length_flatMap,rowsFor,List.length_map,wideForks_count]
      exact sum_attach_map (fun x : Located G => wideForkCount J x.2.2.before) ts
    rw [hLen]
    exact hN

end P13.OneHole
