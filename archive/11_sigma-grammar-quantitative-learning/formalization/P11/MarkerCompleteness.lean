import P11.MarkerBounds

namespace P11.GroundTrees.MarkerDecoder

open MarkerSearch

abbrev Placement := List (Marker × Address)

/- Record markers at their undecorated addresses, retaining outer-to-inner
    order when one edge carries several markers. -/
mutual
  def record (p : Address) : Marked → Placement
    | .term _ ts => recordForest p ts 0
    | .param _ => []
    | .entry i t => (.entry i,p) :: record p t
    | .exit i j t => (.exit i j,p) :: record p t
  def recordForest (p : Address) : List Marked → Nat → Placement
    | [], _ => []
    | t :: ts, i => record (p ++ [i]) t ++ recordForest p ts (i+1)
end

mutual
  theorem record_address : ∀ (s : Marked) (p : Address) (x : Marker × Address),
      x ∈ record p s → ∃ q u, x.2 = p ++ q ∧ atAddress (erase s) q = some u
    | .param _, _, _, h => by simp [record] at h
    | .entry i s, p, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨[], erase s, by simp, rfl⟩
      · exact record_address s p x h
    | .exit i j s, p, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨[], erase s, by simp, rfl⟩
      · exact record_address s p x h
    | .term f ts, p, x, h => by
      obtain ⟨j,q,s,u,_,hx,hs,hu⟩ := recordForest_address ts p 0 x h
      simp only [Nat.sub_zero] at hs
      exact ⟨j::q,u,hx,by simpa [erase,atAddress,hs] using hu⟩
  theorem recordForest_address : ∀ (ts : List Marked) (p : Address) (i : Nat)
      (x : Marker × Address), x ∈ recordForest p ts i →
      ∃ j q s u, i ≤ j ∧ x.2 = p ++ (j::q) ∧
        (eraseForest ts)[j-i]? = some (erase s) ∧ atAddress (erase s) q = some u
    | [], _, _, _, h => by simp [recordForest] at h
    | t :: ts, p, i, x, h => by
      simp only [recordForest,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨q,u,hx,hu⟩ := record_address t (p++[i]) x h
        exact ⟨i,q,t,u,le_refl i,by simpa [List.append_assoc] using hx,
          by simp [eraseForest],hu⟩
      · obtain ⟨j,q,s,u,hj,hx,hs,hu⟩ := recordForest_address ts p (i+1) x h
        refine ⟨j,q,s,u,by omega,hx,?_ ,hu⟩
        rw [show j-i=(j-(i+1))+1 by omega]
        simpa [eraseForest] using hs
end

private def Agree (xs ys : Placement) (p : Address) : Prop :=
  ∀ q, p <+: q → stackAt xs q = stackAt ys q

mutual
  private theorem overlay_congr (xs ys : Placement) :
      ∀ (t : Tree) (p : Address), Agree xs ys p → overlay xs p t = overlay ys p t
    | .node f ts, p, h => by
      have hh := overlayForest_congr xs ys ts p 0
        (fun j _ q hq => h q ((List.prefix_append p [j]).trans hq))
      simp [overlay,hh,h p (List.prefix_rfl)]
  private theorem overlayForest_congr (xs ys : Placement) :
      ∀ (ts : List Tree) (p : Address) (i : Nat),
        (∀ j, i ≤ j → Agree xs ys (p++[j])) →
        overlayForest xs p ts i = overlayForest ys p ts i
    | [], _, _, _ => rfl
    | t :: ts, p, i, h => by
      rw [overlayForest,overlayForest,overlay_congr xs ys t _ (h i (le_refl i)),
        overlayForest_congr xs ys ts p (i+1) (fun j hj => h j (by omega))]
end

private theorem stack_append (xs ys : Placement) (p : Address) :
    stackAt (xs++ys) p = stackAt xs p ++ stackAt ys p := by
  simp [stackAt,List.filterMap_append]

private theorem stack_empty (xs : Placement) (p : Address)
    (hn : ∀ x ∈ xs, x.2 ≠ p) : stackAt xs p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he : p ≠ x.2 := (hn x List.mem_cons_self).symm
    have hh := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    cases x with
    | mk m q => simpa [stackAt,he] using hh

private theorem prefix_at_child {p q : Address} {i j : Nat}
    (hi : p ++ [i] <+: q) (hj : p ++ [j] <+: q) : i = j := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  have hh : p ++ (i::a) = p ++ (j::b) := by
    simpa [List.append_assoc] using ha.trans hb.symm
  exact (List.cons.inj (List.append_cancel_left hh)).1

private theorem stack_forest_root (p : Address) (ts : List Marked) (i : Nat) :
    stackAt (recordForest p ts i) p = [] := by
  apply stack_empty
  intro x hx he
  obtain ⟨j,q,_,_,_,ha,_,_⟩ := recordForest_address ts p i x hx
  rw [he] at ha
  have hl := congrArg List.length ha
  simp at hl

private theorem forest_head_agree (p : Address) (i : Nat) (s : Marked) (ts : List Marked) :
    Agree (recordForest p (s::ts) i) (record (p++[i]) s) (p++[i]) := by
  intro q hq
  have hz : stackAt (recordForest p ts (i+1)) q = [] := by
    apply stack_empty
    intro x hx he
    obtain ⟨j,a,_,_,hj,ha,_,_⟩ := recordForest_address ts p (i+1) x hx
    have hpre : p ++ [j] <+: q := ⟨a,by simpa [List.append_assoc] using ha.symm.trans he⟩
    have e := prefix_at_child hq hpre
    omega
  rw [recordForest,stack_append,hz,List.append_nil]

private theorem forest_tail_agree (p : Address) (i j : Nat) (s : Marked) (ts : List Marked)
    (hj : i+1 ≤ j) :
    Agree (recordForest p (s::ts) i) (recordForest p ts (i+1)) (p++[j]) := by
  intro q hq
  rw [recordForest,stack_append,stack_empty _ q ?_,List.nil_append]
  intro x hx he
  obtain ⟨a,u,ha,_⟩ := record_address s (p++[i]) x hx
  have hpre : p ++ [i] <+: q := ⟨a,ha.symm.trans he⟩
  have e := prefix_at_child hq hpre
  omega

private theorem overlay_push (xs : Placement) (p : Address) (m : Marker) (t : Tree) :
    overlay ((m,p)::xs) p t = (overlay xs p t).map (wrap [m]) := by
  cases t with
  | node f ts =>
    have h : overlayForest ((m,p)::xs) p ts 0 = overlayForest xs p ts 0 := by
      apply overlayForest_congr
      intro j _ q hq
      have hn : q ≠ p := by
        intro he
        obtain ⟨u,hu⟩ := hq
        rw [he] at hu
        have hh := congrArg List.length hu
        simp at hh
      simp [stackAt,hn]
    by_cases hf : f % 2 = 0
    · cases he : overlayForest xs p ts 0 <;> cases m <;>
        simp [overlay,hf,h,he,stackAt,wrap]
    · cases ts <;> cases m <;> simp [overlay,hf,stackAt,wrap]

mutual
  theorem overlay_record : ∀ (s : Marked) (p : Address),
      overlay (record p s) p (erase s) = some s
    | .param j, p => by
      have h : (2*j+1)/2=j := by omega
      simp [overlay,record,erase,parameter,h,stackAt,wrap]
    | .entry i s, p => by simp [record,erase,overlay_push,overlay_record s p,wrap]
    | .exit i j s, p => by simp [record,erase,overlay_push,overlay_record s p,wrap]
    | .term f ts, p => by
      have h : (2*f)/2=f := by omega
      simp [overlay,record,erase,overlayForest_record ts p 0,stack_forest_root,h,wrap]
  theorem overlayForest_record : ∀ (ss : List Marked) (p : Address) (i : Nat),
      overlayForest (recordForest p ss i) p (eraseForest ss) i = some ss
    | [], _, _ => rfl
    | s :: ss, p, i => by
      rw [eraseForest,overlayForest,
        overlay_congr _ _ _ _ (forest_head_agree p i s ss),
        overlayForest_congr _ _ _ _ _ (fun j hj => forest_tail_agree p i j s ss hj)]
      simp [overlay_record s (p++[i]),overlayForest_record ss p (i+1)]
end

end P11.GroundTrees.MarkerDecoder
