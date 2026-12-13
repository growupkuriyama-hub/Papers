import P11.CFGFrontierPartitions

/-! The bound and exact spelling of every piece of a simultaneous
cut. This exposes a literal independently editable word interface
to the cell tiling used in the local-period argument. -/

namespace P11.FixedTyping.BinaryCFG.CutFrontier

variable {N A : Type*} {G : BinaryCFG N A} {T : ℕ}

theorem endCuts_lower {base c : ℕ} {ws : List ℕ} (h : c ∈ endCuts base ws) : base≤c := by
  induction ws generalizing base with
  | nil => exact (List.not_mem_nil h).elim
  | cons w ws ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · exact (show base≤base+w by omega).trans (ih h')

theorem Parts.tiles {base : ℕ} {ws : List ℕ} {gs : List (List (Located G))}
    (h : Parts G base ws gs) : Tiles base (base+ws.sum) gs.flatten := by
  induction h with
  | nil => simp [Tiles]
  | cons ht hp ih =>
    simp only [List.sum_cons,List.flatten_cons]
    simpa only [Nat.add_assoc] using ht.append ih

theorem Parts.short_lengths {start root : ℕ} {ws : List ℕ}
    {gs : List (List (Located G))} (h : Parts G start ws gs)
    (short : ShortChoice G T) (cuts : Finset ℕ) {X : N} (p : Parse G X)
    (as : List (Located G)) (ha : Tiles root start as)
    (hloc : locations short cuts p root=as++gs.flatten)
    (prev : Finset ℕ) (hprev : ∀ c ∈ prev, c≤start) (hstart : start∈prev)
    (hcuts : cuts=prev ∪ (endCuts start ws).toFinset) :
    ∀ g ∈ gs, (spelling g true).length≤(2*p.height+1)*T := by
  induction h generalizing as prev with
  | nil => intro g hg; exact (List.not_mem_nil hg).elim
  | @cons start w ws xs ys ht hp ih =>
    intro g hg
    have hEnd : start+w ∈ cuts := by
      rw [hcuts]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
    rcases List.mem_cons.mp hg with rfl | hg
    · have hlo : start∈cuts := by rw [hcuts]; exact Finset.mem_union_left _ hstart
      have hskip : ∀ c∈cuts, c≤start ∨ start+w≤c := by
        intro c hc
        rw [hcuts] at hc
        rcases Finset.mem_union.mp hc with h₁ | h₂
        · exact Or.inl (hprev c h₁)
        · rcases List.mem_cons.mp (List.mem_toFinset.mp h₂) with rfl | h₂
          · exact Or.inr le_rfl
          · exact Or.inr (endCuts_lower h₂)
      have he : (locations short cuts p root).filter (within start (start+w))=g := by
        rw [hloc,List.flatten_cons,← List.append_assoc]
        exact filter_exact_middle ha ht hp.tiles
      simpa only [he] using bound_selected_piece short cuts p (base:=root) (by omega) hlo hEnd hskip
    · let pd := insert (start+w) prev
      have hc' : cuts=pd ∪ (endCuts (start+w) ws).toFinset := by
        rw [hcuts]
        ext c
        simp only [endCuts,List.toFinset_cons,pd,Finset.mem_union,Finset.mem_insert]
        tauto
      have hp' : ∀ c∈pd, c≤start+w := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact le_rfl
        · have := hprev c hc
          omega
      have hloc' : locations short cuts p root=(as++xs)++ys.flatten := by
        simpa only [List.flatten_cons,List.append_assoc] using hloc
      exact ih (as++xs) (ha.append ht) hloc' pd hp' (Finset.mem_insert_self _ _) hc' g hg

theorem Parts.old_lengths {start : ℕ} {ws : List ℕ}
    {gs : List (List (Located G))} (h : Parts G start ws gs) :
    (gs.map (fun x => (spelling x false).length))=ws := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    have hlen := ht.old_width
    simp only [List.map_cons, List.cons.injEq,ih,and_true]
    omega

private theorem flatten_unique_by_lengths {u v : List (List A)}
    (he : u.flatten=v.flatten) (hL : u.map List.length=v.map List.length) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => simp at hL
  | cons x xs ih =>
    cases v with
    | nil => simp at hL
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hL
      simp only [List.flatten_cons] at he
      have htake := congrArg (List.take x.length) he
      rw [List.take_left,hL.1,List.take_left] at htake
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left he) hL.2)

private theorem old_flatten (gs : List (List (Located G))) :
    (gs.map (fun x => spelling x false)).flatten=gs.flatten.flatMap (fun x => x.2.word false) := by
  induction gs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatMap_append,ih]
    rfl

def maskWords (pick : ℕ → Bool) : List (List A) → List (List A) → ℕ → List A
  | u::us,v::vs,i => (if pick i then v else u) ++ maskWords pick us vs (i+1)
  | _,_,_ => []

theorem partsWord_eq_mask (pick : ℕ → Bool) (gs : List (List (Located G))) (i : ℕ) :
    partsWord pick gs i =
    maskWords pick (gs.map (fun x => spelling x false)) (gs.map (fun x => spelling x true)) i := by
  induction gs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [partsWord,List.map_cons,maskWords,ih]
    cases pick i <;> rfl

/-- A literal partition of a real source word can be edited in any
combination. Every alternative piece has bounded length; no original
piece is assumed to be a complete subtree. -/
theorem replay_reference_parts (short : ShortChoice G T) {X : N}
    (p : Parse G X) (original : List (List A)) (hOrig : original.flatten=p.yield) :
    ∃ alt : List (List A),
      alt.length=original.length ∧
      (∀ a ∈ alt, a.length≤(2*p.height+1)*T) ∧
      ∀ pick : ℕ → Bool, ∃ q : Parse G X, q.yield=maskWords pick original alt 0 := by
  let ws := original.map List.length
  let cuts := ({0} : Finset ℕ) ∪ (endCuts 0 ws).toFinset
  have hw : ws.sum=p.yield.length := by
    change (original.map List.length).sum=p.yield.length
    rw [← List.length_flatten,hOrig]
  have ht := locations_tile short cuts p 0
  rw [← hw] at ht
  obtain ⟨gs,he,hP⟩ := ht.partition ws (fun c hc x hx =>
    location_not_cross_cut short (Finset.mem_union_right _ (List.mem_toFinset.mpr hc)) p 0 hx)
  let olds := gs.map (fun g => spelling g false)
  let new := gs.map (fun g => spelling g true)
  have hlen : olds.map List.length=ws := by simpa only [olds,List.map_map] using hP.old_lengths
  have hold : olds.flatten=p.yield := by
    dsimp only [olds]
    rw [old_flatten,he,← replay_yield short cuts (fun _ => false) p 0,replay_old]
  have heq : olds=original := flatten_unique_by_lengths (hold.trans hOrig.symm) hlen
  refine ⟨new,?_,?_,?_⟩
  · simpa only [new,olds,List.length_map] using congrArg List.length heq
  · intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact hP.short_lengths short cuts p [] rfl (by simp [he]) {0} (by simp)
      (by simp) rfl g hg
  · intro pick
    refine ⟨replay short cuts (selector pick 0 ws 0) p 0,?_⟩
    rw [replay_yield,← he,hP.render,partsWord_eq_mask]
    exact congrArg (fun old => maskWords pick old new 0) heq

end P11.FixedTyping.BinaryCFG.CutFrontier
