import P13.DiagnosticSupport.DFSFinishOrder

/-! Correctness of the two DFS passes with independent reverse rows.
The second pass emits each newly marked vertex under its DFS root.
Root blocks are a proof-level presentation of that same trace. -/
namespace P11.GraphDFS

open Relation
variable {V : Type*} [DecidableEq V] {adj rev : V → List V}

def Saturated (adj : V → List V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y, Same adj x y → y ∈ s

structure Blocks (adj : V → List V) (out : List V) (C : List (V × List V)) : Prop where
  grouping : (C.map Prod.snd).flatten = out
  exactClass : ∀ c ∈ C, ∀ x, x ∈ c.2 ↔ Same adj c.1 x

private theorem Run.invariant {s t : Finset V} {todo out : List V} {k : ℕ}
    (h : Run adj s todo t out k) (P : V → Prop)
    (marked : ∀ x ∈ s, P x) (seeds : ∀ x ∈ todo, P x)
    (next : ∀ x, x ∉ s → P x → ∀ y, Arc adj x y → P y) :
    ∀ x ∈ t, P x := by
  induction h with
  | stop => exact marked
  | skip _ h ih => exact ih marked (fun x hx => seeds x (List.mem_cons_of_mem _ hx)) next
  | @visit s v todo mid t left right k m hv hl hr ihl ihr =>
    have pv := seeds v (List.mem_cons_self ..)
    have hm : ∀ x ∈ mid, P x :=
      ihl (fun x hx => (Finset.mem_insert.mp hx).elim (fun he => he ▸ pv) (marked x))
        (fun y hy => next v hv pv y hy)
        (fun x hx px y hy => next x (fun h => hx (Finset.mem_insert_of_mem h)) px y hy)
    have ss : s ⊆ mid := (Finset.subset_insert v s).trans hl.monotone
    exact ihr hm (fun x hx => seeds x (List.mem_cons_of_mem _ hx))
      (fun x hx px y hy => next x (fun h => hx (ss h)) px y hy)

omit [DecidableEq V] in
private theorem same_reverse
    (H : ∀ x y, Arc rev x y ↔ Arc adj y x) (p q : V) :
    Same rev p q ↔ Same adj p q := by
  constructor
  · intro h
    exact ⟨(h.2.mono (fun x y he => (H x y).mp he)).swap,
      (h.1.mono (fun x y he => (H x y).mp he)).swap⟩
  · intro h
    exact ⟨h.2.swap.mono (fun x y he => (H x y).mpr he),
      h.1.swap.mono (fun x y he => (H x y).mpr he)⟩

omit [DecidableEq V] in
private theorem before_cut {a b c d : List V} {p x : V}
    (hn : (a ++ p::b).Nodup) (eq : a ++ p::b = c ++ x::d)
    (hp : p ∈ d) : x ∈ a := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil =>
      have he : p=x ∧ b=d := List.cons.inj eq
      exact ((List.nodup_cons.mp hn).1 (he.2 ▸ hp)).elim
    | cons v cs =>
      have he : p=v ∧ b=cs ++ x::d := List.cons.inj eq
      have hi : p ∈ b := he.2 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      exact ((List.nodup_cons.mp hn).1 hi).elim
  | cons u a ih =>
    cases c with
    | nil =>
      have he : u=x := (List.cons.inj eq).1
      exact he ▸ List.mem_cons_self ..
    | cons v c =>
      have he : a ++ p::b = c ++ x::d := (List.cons.inj eq).2
      have hi := ih (List.nodup_cons.mp hn).2 he
      exact List.mem_cons_of_mem _ hi

private theorem earlier_mark {first : List V} {t : Finset V} {roots : List V} {k : ℕ}
    (run : Run adj ∅ roots t first k) (all : ∀ x, x ∈ t)
    {used todo : List V} {s : Finset V} {p : V}
    (order : first.reverse = used ++ p::todo) (marked : ∀ x ∈ used, x ∈ s)
    (sat : Saturated adj s)
    {x y : V} (same : Same adj p x) (edge : Arc adj y x) :
    y ∈ s ∨ Same adj p y := by
  by_cases hy : Same adj p y
  · exact Or.inr hy
  · have hn : ¬ Same adj y x := fun h => hy (same.trans h.symm)
    obtain ⟨l,z,r,he,hz,hr⟩ := run.cross_component_order all edge hn
    have hpFirst := (run.mem_out p).mpr ⟨all p,Finset.not_mem_empty _⟩
    rw [he] at hpFirst
    have hpr : p ∉ r := hr p same.symm
    have hpz : p ≠ z := fun h => hy (h.symm ▸ hz.symm)
    have hpl : p ∈ l := by
      rcases List.mem_append.mp hpFirst with h | h
      · exact h
      · exact ((List.mem_cons.mp h).elim hpz hpr).elim
    have heRev : first.reverse = r.reverse ++ z::l.reverse := by
      simp [he,List.reverse_append,List.reverse_cons,List.append_assoc]
    have hd : (used ++ p::todo).Nodup := order ▸ (List.nodup_reverse.mpr run.nodup)
    have hzUsed := before_cut hd (order.symm.trans heRev) (List.mem_reverse.mpr hpl)
    exact Or.inl (sat z (marked z hzUsed) y hz.symm)

private theorem new_root_exact
    (H : ∀ x y, Arc rev x y ↔ Arc adj y x)
    {first : List V} {allSeen : Finset V} {allRoots : List V} {cost : ℕ}
    (r₁ : Run adj ∅ allRoots allSeen first cost) (all : ∀ x, x ∈ allSeen)
    {used todo : List V} {s m : Finset V} {p : V} {block : List V} {k : ℕ}
    (order : first.reverse = used ++ p::todo) (marked : ∀ x ∈ used, x ∈ s)
    (sat : Saturated adj s) (fresh : p ∉ s)
    (r₂ : Run rev s [p] m block k) :
    ∀ x, x ∈ block ↔ Same adj p x := by
  intro x
  constructor
  · intro hx
    obtain ⟨hm,hs⟩ := (r₂.mem_out x).mp hx
    have inv := r₂.invariant (fun y => y ∈ s ∨ Same adj p y)
      (fun y hy => Or.inl hy)
      (fun y hy => Or.inr ((List.mem_singleton.mp hy).symm ▸ Same.refl _ p))
      (fun y hy hg z he => earlier_mark r₁ all order marked sat
        (hg.resolve_left hy) ((H y z).mp he))
    exact (inv x hm).resolve_left hs
  · intro hx
    have none {y : V} (hy : Same adj p y) : y ∉ s :=
      fun h => fresh (sat y h p hy.symm)
    have hp := r₂.seeds p (List.mem_singleton_self _)
    have hy : Same rev p x := (same_reverse H p x).mpr hx
    have hr : ReflTransGen (fun x y => x ∉ s ∧ Arc rev x y) p x :=
      (hy.1.within hy.2).mono (fun a _ he => ⟨none ((same_reverse H p a).mp he.1),he.2⟩)
    exact (r₂.mem_out x).mpr ⟨r₂.restrict_reachable hp hr,none hx⟩

/-- Reverse DFS in descending finish order produces exactly the SCCs.
Each fresh root has its own contiguous block of the second exit trace. -/
theorem Run.component_blocks
    (H : ∀ x y, Arc rev x y ↔ Arc adj y x)
    {first : List V} {allSeen : Finset V} {allRoots : List V} {cost : ℕ}
    (r₁ : Run adj ∅ allRoots allSeen first cost) (all : ∀ x, x ∈ allSeen)
    {todo out : List V} {s t : Finset V} {k : ℕ}
    (r₂ : Run rev s todo t out k) (used : List V)
    (order : first.reverse = used ++ todo) (marked : ∀ x ∈ used, x ∈ s)
    (sat : Saturated adj s) :
    ∃ C, Blocks adj out C := by
  induction r₂ generalizing used with
  | stop =>
    exact ⟨[],⟨rfl,fun c hc => (List.not_mem_nil hc).elim⟩⟩
  | @skip s p todo t out k hp h ih =>
    apply ih (used++[p])
    · simpa only [List.append_assoc,List.singleton_append] using order
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact marked x h
      · exact (List.mem_singleton.mp h).symm ▸ hp
    · exact sat
  | @visit s p todo mid t left right k m hp hl hr ihl ihr =>
    let root : Run rev s [p] mid (left++[p]) (k+1+5) := .visit hp hl (.stop _)
    have same := new_root_exact H r₁ all order marked sat hp root
    have hpM := root.seeds p (List.mem_singleton_self _)
    have marks' : ∀ x ∈ used++[p], x ∈ mid := by
      intro x hx
      rcases List.mem_append.mp hx with hu | h
      · exact root.monotone (marked x hu)
      · exact (List.mem_singleton.mp h).symm ▸ hpM
    have sat' : Saturated adj mid := by
      intro x hx y hxy
      by_cases hs : x ∈ s
      · exact root.monotone (sat x hs y hxy)
      · have hxp := (same x).mp ((root.mem_out x).mpr ⟨hx,hs⟩)
        exact ((root.mem_out y).mp ((same y).mpr (hxp.trans hxy))).1
    obtain ⟨C,hC⟩ := ihr (used++[p])
      (by simpa only [List.append_assoc,List.singleton_append] using order) marks' sat'
    refine ⟨(p,left++[p])::C,⟨?_,?_⟩⟩
    · simp only [List.map_cons,List.flatten_cons,hC.grouping,List.append_assoc,
        List.singleton_append]
    · intro c hc
      rcases List.mem_cons.mp hc with hc | hc
      · subst c; exact same
      · exact hC.exactClass c hc

omit [DecidableEq V] in
theorem Blocks.share_iff {out : List V} {C : List (V × List V)} (B : Blocks adj out C)
    (all : ∀ x, x ∈ out) (p q : V) :
    Same adj p q ↔ ∃ c ∈ C, p ∈ c.2 ∧ q ∈ c.2 := by
  constructor
  · intro h
    have hp := all p
    rw [← B.grouping,List.mem_flatten] at hp
    obtain ⟨w,hw,hp⟩ := hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    exact ⟨c,hc,hp,(B.exactClass c hc q).mpr (((B.exactClass c hc p).mp hp).trans h)⟩
  · rintro ⟨c,hc,hp,hq⟩
    exact ((B.exactClass c hc p).mp hp).symm.trans ((B.exactClass c hc q).mp hq)

theorem two_pass_components [Fintype V]
    (H : ∀ x y, Arc rev x y ↔ Arc adj y x) (roots : List V) (complete : ∀ x, x ∈ roots) :
    ∃ t u first out k m C,
      Run adj ∅ roots t first k ∧ Run rev ∅ first.reverse u out m ∧
      Blocks adj out C ∧ (∀ x, x ∈ out) ∧
      k+m ≤ 2+2*roots.length+10*Fintype.card V+
        2*(∑ x : V, (adj x).length)+2*(∑ x : V, (rev x).length) := by
  obtain ⟨t,first,k,hr⟩ := Run.exists_on adj ∅ roots
  have ht (x : V) : x ∈ t := hr.seeds x (complete x)
  have hf (x : V) : x ∈ first := (hr.mem_out x).mpr ⟨ht x,Finset.not_mem_empty _⟩
  obtain ⟨u,out,m,hm⟩ := Run.exists_on rev ∅ first.reverse
  have hu (x : V) : x ∈ u := hm.seeds x (List.mem_reverse.mpr (hf x))
  obtain ⟨C,hC⟩ := hr.component_blocks H ht hm [] rfl (fun _ hx => (List.not_mem_nil hx).elim)
    (fun _ hx => (Finset.not_mem_empty _ hx).elim)
  have hfl : first.length ≤ Fintype.card V := by
    classical
    rw [← List.toFinset_card_of_nodup hr.nodup]
    exact Finset.card_le_univ _
  have h₁ := hr.cost_bound
  have h₂ := hm.cost_bound
  rw [List.length_reverse] at h₂
  exact ⟨t,u,first,out,k,m,C,hr,hm,hC,
    fun x => (hm.mem_out x).mpr ⟨hu x,Finset.not_mem_empty _⟩,by omega⟩

end P11.GraphDFS
