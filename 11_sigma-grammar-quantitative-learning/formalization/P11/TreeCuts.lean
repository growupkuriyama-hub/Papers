import P11.TreeChart

namespace P11.GroundTrees

abbrev Address := List Nat

def atAddress (t : Tree) : Address → Option Tree
  | [] => some t
  | j :: p =>
    match t with
    | .node _ ts => (ts[j]?).bind fun u => atAddress u p

/-- On success the indicated occurrence (not every identical subtree)
    is replaced. Invalid addresses produce none. -/
def replaceAt (t : Tree) (u : Tree) : Address → Option Tree
  | [] => some u
  | j :: p =>
    match t with
    | .node f ts => do
      let s ← ts[j]?
      let s' ← replaceAt s u p
      return .node f (ts.set j s')

mutual
  def positions : Tree → List Address
    | .node _ ts => [] :: childPositions ts 0

  def childPositions : List Tree → Nat → List Address
    | [], _ => []
    | t :: ts, i => (positions t).map (List.cons i) ++ childPositions ts (i+1)
end


mutual
  def nodeCount : Tree → Nat
    | .node _ ts => 1 + forestCount ts
  def forestCount : List Tree → Nat
    | [] => 0
    | t :: ts => nodeCount t + forestCount ts
end

mutual
  theorem position_length : ∀ t : Tree, (positions t).length = nodeCount t
    | .node _ ts => by simp [positions,nodeCount,child_position_length ts 0,Nat.add_comm]
  theorem child_position_length : ∀ (ts : List Tree) (i : Nat),
      (childPositions ts i).length = forestCount ts
    | [], _ => rfl
    | t :: ts, i => by
      simp [childPositions,forestCount,position_length t,child_position_length ts (i+1)]
end

private theorem childPositions_spec (ts : List Tree) (i j : Nat) (p : Address) :
    j :: p ∈ childPositions ts i ↔
      ∃ (a : Nat) (s : Tree), ts[a]? = some s ∧ j = i + a ∧ p ∈ positions s := by
  induction ts generalizing i with
  | nil => simp [childPositions]
  | cons s ts ih =>
    simp only [childPositions, List.mem_append, List.mem_map, List.cons.injEq, ih]
    constructor
    · rintro (⟨q, hq, e, rfl⟩ | ⟨a,t,ht,e,hp⟩)
      · exact ⟨0,s,rfl,by omega,hq⟩
      · exact ⟨a+1,t,by simpa using ht,by omega,hp⟩
    · rintro ⟨a,t,ht,e,hp⟩
      cases a with
      | zero =>
        have h : s = t := Option.some.inj ht
        subst t
        exact Or.inl ⟨p,hp,by omega,rfl⟩
      | succ a => exact Or.inr ⟨a,t,by simpa using ht,by omega,hp⟩

theorem positions_spec (p : Address) (t : Tree) :
    p ∈ positions t ↔ ∃ s, atAddress t p = some s := by
  induction p generalizing t with
  | nil => cases t; simp [positions, atAddress]
  | cons j p ih =>
    cases t with
    | node f ts =>
      simp only [positions, List.mem_cons, List.cons_ne_nil, false_or, childPositions_spec,
        Nat.zero_add, atAddress]
      constructor
      · rintro ⟨a,t,ht,rfl,hp⟩
        obtain ⟨s,hs⟩ := (ih t).mp hp
        exact ⟨s, by simp [ht,hs]⟩
      · rintro ⟨s,hs⟩
        cases ht : ts[j]? with
        | none => simp [ht] at hs
        | some t =>
          exact ⟨j,t,ht,rfl,(ih t).mpr ⟨s,by simpa [ht] using hs⟩⟩

theorem replace_defined {t s : Tree} {p : Address}
    (ho : ∃ v, atAddress t p = some v) : ∃ w, replaceAt t s p = some w := by
  induction p generalizing t with
  | nil => exact ⟨s,rfl⟩
  | cons j p ih =>
    cases t with
    | node f ts =>
      cases h : ts[j]? with
      | none => simp [atAddress,h] at ho
      | some v =>
        obtain ⟨w,hw⟩ := ih (by simpa [atAddress,h] using ho)
        exact ⟨.node f (ts.set j w), by simp [replaceAt,h,hw]⟩


theorem at_replace_same {t u w : Tree} {p : Address}
    (h : replaceAt t u p = some w) : atAddress w p = some u := by
  induction p generalizing t w with
  | nil => cases h; rfl
  | cons j p ih =>
    cases t with
    | node f ts =>
      cases ha : ts[j]? with
      | none => simp [replaceAt,ha] at h
      | some a =>
        cases hb : replaceAt a u p with
        | none => simp [replaceAt,ha,hb] at h
        | some b =>
          have he : .node f (ts.set j b) = w := by simpa [replaceAt,ha,hb] using h
          subst w
          obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp ha
          simp [atAddress,List.getElem?_set_self hj, ih hb]

theorem at_replace_separate {t u w : Tree} {p q : Address}
    (hp : ¬ p <+: q) (hq : ¬ q <+: p) (h : replaceAt t u p = some w) :
    atAddress w q = atAddress t q := by
  induction p generalizing q t w with
  | nil => exact (hp List.nil_prefix).elim
  | cons j p ih =>
    cases q with
    | nil => exact (hq List.nil_prefix).elim
    | cons l q =>
      cases t with
      | node f ts =>
        cases ha : ts[j]? with
        | none => simp [replaceAt,ha] at h
        | some a =>
          cases hb : replaceAt a u p with
          | none => simp [replaceAt,ha,hb] at h
          | some b =>
            have he : .node f (ts.set j b) = w := by simpa [replaceAt,ha,hb] using h
            subst w
            by_cases hjl : j = l
            · subst l
              obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp ha
              rw [atAddress, List.getElem?_set_self hj, atAddress,ha]
              exact ih (fun h => hp (List.cons_prefix_cons.mpr ⟨rfl,h⟩))
                (fun h => hq (List.cons_prefix_cons.mpr ⟨rfl,h⟩)) hb
            · simp [atAddress, List.getElem?_set_ne hjl]

/-- The intended syntax uses even labels for terminals and odd nullary
    labels for parameters. This coding leaves the ordinary RTG API intact. -/
def parameter (i : Nat) : Tree := .node (2*i+1) []

theorem parameter_injective : Function.Injective parameter := by
  intro i j eq
  have h := (Tree.node.inj eq).1
  omega

def cutAt (t : Tree) (mark : Address × Nat) : Option Tree :=
  replaceAt t (parameter mark.2) mark.1

def cutAll (t : Tree) : List (Address × Nat) → Option Tree
  | [] => some t
  | m :: ms => (cutAt t m).bind fun u => cutAll u ms

/-- All lists of at most k markings, enumerated without searching through
    non-realizable context shapes. A canonical enumeration can later
    filter out repeated and comparable addresses. -/
def markLists (choices : List (Address × Nat)) : Nat → List (List (Address × Nat))
  | 0 => [[]]
  | k+1 => [] :: (choices.flatMap fun m => (markLists choices k).map (List.cons m))

theorem mem_markLists (choices : List (Address × Nat)) (k : Nat)
    (ms : List (Address × Nat)) :
    ms ∈ markLists choices k ↔ ms.length ≤ k ∧ ∀ m ∈ ms, m ∈ choices := by
  induction k generalizing ms with
  | zero => cases ms <;> simp [markLists]
  | succ k ih =>
    cases ms with
    | nil => simp [markLists]
    | cons m ms =>
      simp only [markLists, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨a,ha,tail,ht,eq,rfl⟩
        subst a
        obtain ⟨hk,hall⟩ := (ih _).mp ht
        exact ⟨hk, fun m' hm => hm.elim (fun e => e.symm ▸ ha) (hall m')⟩
      · rintro ⟨hk,ha⟩
        exact ⟨m,ha m (Or.inl rfl),ms,(ih _).mpr
          ⟨hk,fun a hm => ha a (Or.inr hm)⟩,rfl,rfl⟩

def choices (t : Tree) (k : Nat) : List (Address × Nat) :=
  (positions t).flatMap fun p => (List.range k).map fun i => (p,i)

def cuts (t : Tree) (k : Nat) : List Tree :=
  (markLists (choices t k) k).filterMap (cutAll t)

theorem mem_cuts (t u : Tree) (k : Nat) :
    u ∈ cuts t k ↔ ∃ marks : List (Address × Nat), marks.length ≤ k ∧
      (∀ m ∈ marks, (∃ v, atAddress t m.1 = some v) ∧ m.2 < k) ∧
      cutAll t marks = some u := by
  simp only [cuts, List.mem_filterMap, mem_markLists]
  have h (m : Address × Nat) : m ∈ choices t k ↔
      (∃ v, atAddress t m.1 = some v) ∧ m.2 < k := by
    rcases m with ⟨p,i⟩
    simp only [choices, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨q,hq,j,hj,rfl,rfl⟩; exact ⟨(positions_spec _ _).mp hq,hj⟩
    · rintro ⟨hq,hj⟩; exact ⟨p,(positions_spec _ _).mpr hq,i,hj,rfl,rfl⟩
  exact ⟨fun ⟨m,⟨hl,hm⟩,hr⟩ => ⟨m,hl,fun x hx => (h x).mp (hm x hx),hr⟩,
    fun ⟨m,hl,hm,hr⟩ => ⟨m,⟨hl,fun x hx => (h x).mpr (hm x hx)⟩,hr⟩⟩


/-- Syntactic antichain of positions, with a distinct label for every hole. -/
def Separated (a b : Address × Nat) : Prop :=
  ¬ a.1 <+: b.1 ∧ ¬ b.1 <+: a.1 ∧ a.2 ≠ b.2

instance : DecidableRel Separated := by
  intro a b
  unfold Separated
  infer_instance


/-- No successful address can disappear while cutting incomparable positions.
    The output has the specified numbered parameter at each chosen position. -/
theorem separated_cuts_succeed {ms : List (Address × Nat)} (hs : ms.Pairwise Separated)
    {t : Tree} (ht : ∀ m ∈ ms, ∃ u, atAddress t m.1 = some u) :
    ∃ w, cutAll t ms = some w ∧ ∀ m ∈ ms, atAddress w m.1 = some (parameter m.2) := by
  induction ms generalizing t with
  | nil => exact ⟨t,rfl,by simp⟩
  | cons m ms ih =>
    obtain ⟨hall,hpair⟩ := List.pairwise_cons.mp hs
    obtain ⟨u,hu⟩ := replace_defined (s := parameter m.2) (ht _ List.mem_cons_self)
    have ht' (a) (ha : a ∈ ms) : ∃ v, atAddress u a.1 = some v := by
      rw [at_replace_separate (hall a ha).1 (hall a ha).2.1 hu]
      exact ht a (List.mem_cons_of_mem _ ha)
    obtain ⟨w,hw,hmarks⟩ := ih hpair ht'
    refine ⟨w,by simp [cutAll,cutAt,hu,hw],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with hm | ha
    · subst a
      have preserve : ∀ (ms : List (Address × Nat)) (u w : Tree),
          (∀ a ∈ ms, Separated m a) → cutAll u ms = some w →
          atAddress w m.1 = atAddress u m.1 := by
        intro ms'
        induction ms' with
        | nil => intro u w _ h; cases h; rfl
        | cons a as ih' =>
          intro u w hsep hc
          cases hcut : cutAt u a with
          | none => simp [cutAll,hcut] at hc
          | some v =>
            have hh := hsep a List.mem_cons_self
            exact (ih' v w (fun b hb => hsep b (List.mem_cons_of_mem _ hb))
              (by simpa [cutAll,hcut] using hc)).trans (at_replace_separate hh.2.1 hh.1 hcut)
      exact (preserve ms u w hall hw).trans (at_replace_same hu)
    · exact hmarks a ha

def contextCuts (t : Tree) (k : Nat) : List Tree :=
  ((markLists (choices t k) k).filter (fun ms => decide (ms.Pairwise Separated))).filterMap
    (cutAll t)

theorem mem_contextCuts (t u : Tree) (k : Nat) :
    u ∈ contextCuts t k ↔ ∃ marks : List (Address × Nat), marks.Pairwise Separated ∧
      marks ∈ markLists (choices t k) k ∧ cutAll t marks = some u := by
  simp only [contextCuts, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨m,⟨h,hm⟩,he⟩ => ⟨m,hm,h,he⟩, fun ⟨m,hm,h,he⟩ => ⟨m,⟨h,hm⟩,he⟩⟩

theorem markLists_count (cs : List (Address × Nat)) (k : Nat) :
    (markLists cs k).length ≤ (cs.length + 1)^k := by
  induction k with
  | zero => simp [markLists]
  | succ k ih =>
    simp only [markLists, List.length_cons, List.length_flatMap, List.map_map,
      Function.comp_def, List.length_map, List.map_const', List.sum_replicate_nat]
    have hp : 0 < (cs.length + 1)^k := Nat.pow_pos (by omega)
    have hm := Nat.mul_le_mul_left cs.length ih
    rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ cs.length]
    omega

theorem contextCuts_count (t : Tree) (k : Nat) :
    (contextCuts t k).length ≤ ((positions t).length * k + 1)^k := by
  have hlen : (choices t k).length = (positions t).length * k := by
    simp [choices, List.length_flatMap, List.map_const']
  rw [← hlen]
  exact (List.length_filterMap_le _ _).trans
    ((List.length_filter_le _ _).trans (markLists_count _ _))

/-- Pick the root before cutting. Positions distinguish repeated occurrences. -/
def contextCover (t : Tree) (k : Nat) : List Tree :=
  ((positions t).filterMap (atAddress t)).flatMap (fun s => contextCuts s k)

theorem mem_contextCover (t u : Tree) (k : Nat) :
    u ∈ contextCover t k ↔ ∃ p s, atAddress t p = some s ∧ u ∈ contextCuts s k := by
  simp only [contextCover, List.mem_flatMap, List.mem_filterMap]
  exact ⟨fun ⟨s,⟨p,_,hs⟩,hu⟩ => ⟨p,s,hs,hu⟩,
    fun ⟨p,s,hs,hu⟩ => ⟨s,⟨p,(positions_spec p t).mpr ⟨s,hs⟩,hs⟩,hu⟩⟩


private theorem child_count_le {t : Tree} {ts : List Tree} (ht : t ∈ ts) (i : Nat) :
    (positions t).length ≤ (childPositions ts i).length := by
  induction ts generalizing i with
  | nil => simp at ht
  | cons u us ih =>
    rw [childPositions, List.length_append, List.length_map]
    rcases List.mem_cons.mp ht with rfl | h
    · omega
    · have h' := ih h (i+1)
      omega

theorem positions_count_subtree {t s : Tree} (p : Address)
    (h : atAddress t p = some s) : (positions s).length ≤ (positions t).length := by
  induction p generalizing t with
  | nil => cases h; exact Nat.le_refl _
  | cons j p ih =>
    cases t with
    | node f ts =>
      cases hj : ts[j]? with
      | none => simp [atAddress,hj] at h
      | some u =>
        have h' := ih (by simpa [atAddress,hj] using h : atAddress u p = some s)
        have h'' := child_count_le (List.mem_of_getElem? hj) 0
        simp only [positions,List.length_cons]
        omega

private theorem flatMap_count_le {A B : Type} (xs : List A) (f : A → List B)
    (q : Nat) (h : ∀ x ∈ xs, (f x).length ≤ q) :
    (xs.flatMap f).length ≤ xs.length * q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A concrete polynomial candidate-count bound for fixed parameter
    bound k. n is the number of node occurrence addresses, not the
    number of distinct subtrees. This does not bound the full learner. -/
theorem contextCover_count (t : Tree) (k : Nat) :
    (contextCover t k).length ≤ (positions t).length * ((positions t).length * k + 1)^k := by
  unfold contextCover
  apply le_trans (flatMap_count_le _ _ _ ?_)
    (Nat.mul_le_mul_right _ (List.length_filterMap_le _ _))
  intro s hs
  obtain ⟨p,_,hp⟩ := List.mem_filterMap.mp hs
  apply le_trans (contextCuts_count s k)
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right k (positions_count_subtree p hp)) 1) k

theorem contextCover_node_bound (t : Tree) (k : Nat) :
    (contextCover t k).length ≤ nodeCount t * (nodeCount t * k + 1)^k := by
  simpa only [position_length] using contextCover_count t k


mutual
  /-- Read parameter labels and reject any odd-labelled internal constructor. -/
  def holeLabels : Tree → Option (List Nat)
    | .node f ts =>
      if f % 2 = 0 then forestLabels ts
      else if ts.isEmpty then some [f / 2] else none

  def forestLabels : List Tree → Option (List Nat)
    | [] => some []
    | t :: ts => do
      let a ← holeLabels t
      let b ← forestLabels ts
      return a ++ b
end

def hasRank (j : Nat) (c : Tree) : Bool :=
  match holeLabels c with
  | none => false
  | some labels => labels.isPerm (List.range j)

theorem hasRank_spec (c : Tree) (j : Nat) :
    hasRank j c = true ↔ ∃ labels, holeLabels c = some labels ∧ labels.Perm (List.range j) := by
  cases h : holeLabels c with
  | none => simp [hasRank,h]
  | some labels => simp [hasRank,h,List.isPerm_iff]

/-- Label-preserving rank filter: each of 0,...,j-1 occurs exactly once.
    Terminal ranked-alphabet validation is independent of this filter. -/
def contextCoverOfRank (t : Tree) (k j : Nat) : List Tree :=
  (contextCover t k).filter (hasRank j)

theorem mem_rankCover (t c : Tree) (k j : Nat) :
    c ∈ contextCoverOfRank t k j ↔ c ∈ contextCover t k ∧
      ∃ labels, holeLabels c = some labels ∧ labels.Perm (List.range j) := by
  simp only [contextCoverOfRank,List.mem_filter,hasRank_spec]

theorem rankCover_bound (t : Tree) (k j : Nat) :
    (contextCoverOfRank t k j).length ≤ nodeCount t * (nodeCount t * k + 1)^k :=
  (List.length_filter_le _ _).trans (contextCover_node_bound t k)

inductive OneHole where
  | hole
  | frame (terminal : Nat) (before : List Tree) (inner : OneHole) (after : List Tree)

namespace OneHole

def plug (x : Tree) : OneHole → Tree
  | .hole => x
  | .frame f pre c post => .node f (pre ++ c.plug x :: post)

def address : OneHole → Address
  | .hole => []
  | .frame _ pre c _ => pre.length :: c.address

theorem at_plug (c : OneHole) (x : Tree) : atAddress (c.plug x) c.address = some x := by
  induction c with
  | hole => rfl
  | frame f pre c post ih =>
    simp [atAddress, address, plug, List.getElem?_append_right (Nat.le_refl _), ih]

theorem replace_plug (c : OneHole) (x y : Tree) :
    replaceAt (c.plug x) y c.address = some (c.plug y) := by
  induction c with
  | hole => rfl
  | frame f pre c post ih =>
    simp [replaceAt, address, plug, List.getElem?_append_right (Nat.le_refl _), ih]


/-- Executable inverse of plugging at a specified occurrence. -/
def splitAddress (t : Tree) : Address → Option (OneHole × Tree)
  | [] => some (.hole,t)
  | j :: p =>
    match t with
    | .node f ts => do
      let u ← ts[j]?
      let (c,x) ← splitAddress u p
      return (.frame f (ts.take j) c (ts.drop (j+1)),x)

theorem split_plug (c : OneHole) (x : Tree) :
    splitAddress (c.plug x) c.address = some (c,x) := by
  induction c with
  | hole => rfl
  | frame f pre c post ih =>
    simp [splitAddress, plug, address, List.getElem?_append_right (Nat.le_refl _),
      List.take_append_of_le_length (Nat.le_refl _), List.drop_append, ih]

theorem split_sound {t x : Tree} {p : Address} {c : OneHole}
    (hs : splitAddress t p = some (c,x)) : c.plug x = t ∧ c.address = p := by
  induction p generalizing t c with
  | nil =>
    have he : (OneHole.hole,t) = (c,x) := Option.some.inj hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,rfl⟩
  | cons j p ih =>
    cases t with
    | node f ts =>
      cases ht : ts[j]? with
      | none => simp [splitAddress,ht] at hs
      | some u =>
        cases hc : splitAddress u p with
        | none => simp [splitAddress,ht,hc] at hs
        | some pair =>
          obtain ⟨d,y⟩ := pair
          have he : (OneHole.frame f (ts.take j) d (ts.drop (j+1)),y) = (c,x) := by
            simpa [splitAddress,ht,hc] using hs
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          obtain ⟨hp,ha⟩ := ih hc
          obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp ht
          constructor
          · simp only [plug,hp]
            congr 1
            rw [← he, List.getElem_cons_drop_succ_eq_drop, List.take_append_drop]
          · simp [address,ha,List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]

theorem split_spec (t x : Tree) (p : Address) (c : OneHole) :
    splitAddress t p = some (c,x) ↔ c.plug x = t ∧ c.address = p :=
  ⟨split_sound, fun ⟨ht,hp⟩ => ht ▸ hp ▸ c.split_plug x⟩

/-- Every genuine one-hole factor is recovered by the checked enumerator,
    including the identity context (address []). -/
theorem recovered (c : OneHole) (x : Tree) :
    c.plug (parameter 0) ∈ contextCuts (c.plug x) 1 := by
  apply (mem_contextCuts _ _ _).mpr
  refine ⟨[(c.address,0)], by simp, (mem_markLists _ _ _).mpr ⟨by simp, ?_⟩, ?_⟩
  · intro m hm
    have he : m = (c.address, 0) := List.mem_singleton.mp hm
    subst m
    exact List.mem_flatMap.mpr ⟨c.address,(positions_spec _ _).mpr ⟨x,c.at_plug x⟩,
      List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
  · simp [cutAll,cutAt,c.replace_plug]

theorem recovered_in_cover (c : OneHole) (x : Tree) {t : Tree} {p : Address}
    (ht : atAddress t p = some (c.plug x)) :
    c.plug (parameter 0) ∈ contextCover t 1 :=
  (mem_contextCover _ _ _).mpr ⟨p, _, ht, c.recovered x⟩

end OneHole

end P11.GroundTrees
