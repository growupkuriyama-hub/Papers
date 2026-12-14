import P13.DiagnosticSupport.AdjacencyDFS

/-! The first-pass ordering proof for the two-pass SCC algorithm.
Only completed DFS calls are used; there is no premise asserting the
usual finishing-time property or a valid SCC partition. -/
namespace P11.GraphDFS

open Relation
variable {V : Type*} [DecidableEq V] {adj : V → List V}

def Path (adj : V → List V) := ReflTransGen (Arc adj)

def Same (adj : V → List V) (x y : V) : Prop := Path adj x y ∧ Path adj y x

omit [DecidableEq V] in
theorem Same.refl (adj : V → List V) (x : V) : Same adj x x :=
  ⟨ReflTransGen.refl, ReflTransGen.refl⟩

omit [DecidableEq V] in
theorem Same.symm {x y : V} (h : Same adj x y) : Same adj y x := ⟨h.2,h.1⟩

omit [DecidableEq V] in
theorem Same.trans {x y z : V} (h : Same adj x y) (g : Same adj y z) : Same adj x z :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

/-- Some X-vertex exits strictly after every Y-vertex that occurs. -/
def After (X Y : Set V) (out : List V) : Prop :=
  ∃ left x right, out = left ++ x::right ∧ x ∈ X ∧ ∀ y ∈ Y, y ∉ right

omit [DecidableEq V] in
private theorem After.prepend {X Y : Set V} {out : List V} (h : After X Y out) (u : List V) :
    After X Y (u ++ out) := by
  obtain ⟨l,x,r,he,hx,hy⟩ := h
  exact ⟨u++l,x,r,by rw [he,List.append_assoc],hx,hy⟩

omit [DecidableEq V] in
private theorem After.suffixFree {X Y : Set V} {out : List V} (h : After X Y out) (u : List V)
    (hu : ∀ y ∈ Y, y ∉ u) : After X Y (out ++ u) := by
  obtain ⟨l,x,r,he,hx,hy⟩ := h
  exact ⟨l,x,r++u,by rw [he,List.append_assoc,List.cons_append],hx,
    fun y hY hR => (List.mem_append.mp hR).elim (hy y hY) (hu y hY)⟩

omit [DecidableEq V] in
private theorem after_if_suffix_free {X Y : Set V} (l r : List V) {x : V}
    (hx : x ∈ X) (hr : x ∈ r) (hy : ∀ y ∈ Y, y ∉ r) :
    After X Y (l++r) := by
  obtain ⟨a,b,he⟩ := List.append_of_mem hr
  exact ⟨l++a,x,b,by rw [he,List.append_assoc],hx,
    fun y hY hB => hy y hY (he.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hB))⟩

/-- Compare any two disjoint blocks as needed for one crossing edge.
Paths in the assumptions only need their source vertices to be in one
of the two blocks. New vertices of a completed call have closed rows. -/
theorem Run.block_order {s t : Finset V} {todo out : List V} {k : ℕ}
    (h : Run adj s todo t out k) (X Y : Set V)
    (allX : ∀ x ∈ X, ∀ y ∈ X ∪ Y,
      ReflTransGen (fun u v => u ∈ X ∪ Y ∧ Arc adj u v) x y)
    (allY : ∀ x ∈ Y, ∀ y ∈ Y,
      ReflTransGen (fun u v => u ∈ X ∪ Y ∧ Arc adj u v) x y)
    (noBack : ∀ y ∈ Y, ∀ x ∈ X, ¬ Path adj y x)
    (Xne : X.Nonempty) (avoid : ∀ x ∈ X ∪ Y, x ∉ s)
    (complete : ∀ x ∈ X ∪ Y, x ∈ t) : After X Y out := by
  induction h with
  | stop =>
    obtain ⟨x,hx⟩ := Xne
    exact (avoid x (Or.inl hx) (complete x (Or.inl hx))).elim
  | skip _ _ ih => exact ih avoid complete
  | @visit s v todo mid t left right k m fresh hl hr ihl ihr =>
    let root : Run adj s [v] mid (left++[v]) (k+1+5) := .visit fresh hl (.stop _)
    have vm := hl.monotone (Finset.mem_insert_self v s)
    have allIn {a b : V} (ha : a ∈ mid)
        (hpath : ReflTransGen (fun u v => u ∈ X ∪ Y ∧ Arc adj u v) a b) : b ∈ mid :=
      root.restrict_reachable ha (hpath.mono (fun u _ he => ⟨avoid u he.1,he.2⟩))
    have noYRight (hy : ∀ y ∈ Y, y ∈ mid) : ∀ y ∈ Y, y ∉ right :=
      fun y hyY hyR => ((hr.mem_out y).mp hyR).2 (hy y hyY)
    have useRight (hy : ∀ y ∈ Y, y ∈ mid) (hx : ∀ x ∈ X, x ∉ mid) :
        After X Y (left++v::right) := by
      obtain ⟨x,hxX⟩ := Xne
      have hxr := (hr.mem_out x).mpr ⟨complete x (Or.inl hxX),hx x hxX⟩
      simpa only [List.append_assoc,List.singleton_append] using
        after_if_suffix_free (X:=X) (Y:=Y) (left++[v]) right hxX hxr (noYRight hy)
    by_cases hx : v ∈ X
    · exact ⟨left,v,right,rfl,hx,noYRight (fun y hy => allIn vm (allX v hx y (Or.inr hy)))⟩
    · by_cases hy : v ∈ Y
      · apply useRight (fun y hy' => allIn vm (allY v hy y hy'))
        intro x hx' hm
        have hnew := (root.from_seed hm).resolve_left (avoid x (Or.inl hx'))
        obtain ⟨u,hu,hpath⟩ := hnew
        have he : u = v := List.mem_singleton.mp hu
        subst u
        exact noBack v hy x hx' hpath
      · by_cases hSomeX : ∃ x ∈ X, x ∈ mid
        · obtain ⟨x,hx',hm⟩ := hSomeX
          have allMid := fun y hY => allIn hm (allX x hx' y hY)
          have av : ∀ z ∈ X ∪ Y, z ∉ insert v s := by
            intro z hz
            have hn : z ≠ v := fun he => by
              subst z
              exact hz.elim hx hy
            simp [hn,avoid z hz]
          have hL := ihl av allMid
          exact hL.suffixFree (v::right) (fun y hyY hyMem => by
            rcases List.mem_cons.mp hyMem with he | he
            · exact hy (he ▸ hyY)
            · exact noYRight (fun z hz => allMid z (Or.inr hz)) y hyY he)
        · by_cases hSomeY : ∃ y ∈ Y, y ∈ mid
          · obtain ⟨y,hy',hm⟩ := hSomeY
            exact useRight (fun z hz => allIn hm (allY y hy' z hz))
              (fun x hx' hm => hSomeX ⟨x,hx',hm⟩)
          · have av : ∀ z ∈ X ∪ Y, z ∉ mid := by
              intro z hz hm
              rcases hz with hz | hz
              · exact hSomeX ⟨z,hz,hm⟩
              · exact hSomeY ⟨z,hz,hm⟩
            simpa only [List.append_assoc,List.singleton_append] using
              (ihr av complete).prepend (left++[v])

omit [DecidableEq V] in
/-- Any path with mutually reachable endpoints stays in their
component; each prefix vertex has a path back through the endpoint. -/
theorem Path.within {x y : V} (hp : Path adj x y) (hq : Path adj y x) :
    ReflTransGen (fun u v => Same adj x u ∧ Arc adj u v) x y := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | @tail u v hp huv ih =>
    have hu : Path adj u x := (ReflTransGen.single huv).trans hq
    exact ReflTransGen.tail (ih hu) ⟨⟨hp,hu⟩,huv⟩

/-- For a cross-component edge, the maximum finishing position of the
source component is strictly later than that of the destination. -/
theorem Run.cross_component_order {t : Finset V} {todo out : List V} {k : ℕ}
    (h : Run adj ∅ todo t out k) (all : ∀ x, x ∈ t)
    {p q : V} (hpq : Arc adj p q) (hn : ¬ Same adj p q) :
    After {x | Same adj p x} {y | Same adj q y} out := by
  let X : Set V := {x | Same adj p x}
  let Y : Set V := {y | Same adj q y}
  have subX {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
      ReflTransGen (fun u v => u ∈ X ∪ Y ∧ Arc adj u v) x y := by
    have hxy : Same adj x y := (Same.symm hx).trans hy
    exact (hxy.1.within hxy.2).mono (fun u _ he => ⟨Or.inl (Same.trans hx he.1),he.2⟩)
  have subY {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
      ReflTransGen (fun u v => u ∈ X ∪ Y ∧ Arc adj u v) x y := by
    have hxy : Same adj x y := (Same.symm hx).trans hy
    exact (hxy.1.within hxy.2).mono (fun u _ he => ⟨Or.inr (Same.trans hx he.1),he.2⟩)
  have cross : ReflTransGen (fun u v => u ∈ X ∪ Y ∧ Arc adj u v) p q :=
    ReflTransGen.single ⟨Or.inl (Same.refl _ _),hpq⟩
  have ax : ∀ x ∈ X, ∀ y ∈ X ∪ Y,
      ReflTransGen (fun u v => u ∈ X ∪ Y ∧ Arc adj u v) x y := by
    rintro x hx y (hy | hy)
    · exact subX hx hy
    · exact (subX hx (Same.refl _ _)).trans (cross.trans (subY (Same.refl _ _) hy))
  have nb : ∀ y ∈ Y, ∀ x ∈ X, ¬ Path adj y x := by
    intro y hy x hx hyx
    change Same adj q y at hy
    change Same adj p x at hx
    exact hn ⟨ReflTransGen.single hpq, hy.1.trans (hyx.trans hx.2)⟩
  exact h.block_order X Y ax (fun _ hx _ hy => subY hx hy) nb
    ⟨p,Same.refl _ _⟩ (fun _ _ => Finset.not_mem_empty _) (fun x _ => all x)

end P11.GraphDFS
