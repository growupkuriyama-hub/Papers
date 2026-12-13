import P11.CFGIntervalReplay

/-! Simultaneously cut a derivation into any number of consecutive
pieces. Replacement decisions refer to the original intervals, and
are independent even if the resulting pieces have different widths. -/

namespace P11.FixedTyping.BinaryCFG.CutFrontier

variable {N A : Type*} {G : BinaryCFG N A} {T : ℕ}

def endCuts : ℕ → List ℕ → List ℕ
  | _, [] => []
  | start, w::ws => (start+w) :: endCuts (start+w) ws

inductive Parts (G : BinaryCFG N A) : ℕ → List ℕ → List (List (Located G)) → Prop
  | nil (start) : Parts G start [] []
  | cons {start w : ℕ} {ws : List ℕ} {xs : List (Located G)} {ys : List (List (Located G))} :
    Tiles start (start+w) xs → Parts G (start+w) ws ys →
    Parts G start (w::ws) (xs::ys)

theorem Tiles.eq_nil_of_zero {start : ℕ} {xs : List (Located G)}
    (hx : Tiles start start xs) : xs=[] := by
  cases xs with
  | nil => rfl
  | cons x _ =>
    obtain ⟨ha,hb⟩ := hx.mem List.mem_cons_self
    have hp := x.width_pos
    omega

theorem Tiles.partition {start : ℕ} {xs : List (Located G)} (ws : List ℕ)
    (ht : Tiles start (start+ws.sum) xs)
    (hc : ∀ c ∈ endCuts start ws, ∀ x ∈ xs, ¬(x.1<c ∧ c<x.1+x.width)) :
    ∃ gs : List (List (Located G)), gs.flatten=xs ∧ Parts G start ws gs := by
  induction ws generalizing start xs with
  | nil =>
    have ht' : Tiles start start xs := by simpa using ht
    exact ⟨[],ht'.eq_nil_of_zero.symm,.nil start⟩
  | cons w ws ih =>
    have hl : start≤start+w := by omega
    have hr : start+w≤start+(w::ws).sum := by simp
    have he := hc (start+w) List.mem_cons_self
    obtain ⟨u,v,heq,hu,hv⟩ := ht.split hl hr he
    obtain ⟨ps,hp,hps⟩ := ih
      (by simpa only [List.sum_cons,Nat.add_assoc] using hv)
      (fun c hmem x hx => hc c (List.mem_cons_of_mem _ hmem) x
        (by rw [heq]; exact List.mem_append_right _ hx))
    exact ⟨u::ps,by simp only [List.flatten_cons,hp,heq],.cons hu hps⟩

theorem forall_parts (short : ShortChoice G T) (ws : List ℕ)
    {X : N} (p : Parse G X) (base : ℕ) (hw : ws.sum=p.yield.length) :
    ∃ gs : List (List (Located G)),
      gs.flatten=locations short (endCuts base ws).toFinset p base ∧ Parts G base ws gs := by
  have ht := locations_tile short (endCuts base ws).toFinset p base
  rw [← hw] at ht
  exact ht.partition ws (fun c h x hx =>
    location_not_cross_cut short (List.mem_toFinset.mpr h) p base hx)

def selector (pick : ℕ → Bool) : ℕ → List ℕ → ℕ → ℕ → Bool
  | _, [], _, _ => false
  | base,w::ws,j,inPos => if inPos<base+w then pick j
    else selector pick (base+w) ws (j+1) inPos

def partsWord (pick : ℕ → Bool) : List (List (Located G)) → ℕ → List A
  | [], _ => []
  | g::gs,i => spelling g (pick i) ++ partsWord pick gs (i+1)

theorem Parts.render {base : ℕ} {ws : List ℕ} {gs : List (List (Located G))}
    (h : Parts G base ws gs) (pick : ℕ → Bool) (i : ℕ) :
    gs.flatten.flatMap (fun x => x.2.word (selector pick base ws i x.1)) =
      partsWord pick gs i := by
  have lower {b : ℕ} {ws : List ℕ} {vs : List (List (Located G))}
      (h : Parts G b ws vs) {x : Located G} (hx : x ∈ vs.flatten) : b ≤ x.1 := by
    induction h with
    | nil => exact (List.not_mem_nil hx).elim
    | @cons b w ws us vs hc _ ih =>
      rcases List.mem_append.mp hx with hx | hx
      · exact (hc.mem hx).1
      · exact (by omega : b≤b+w).trans (ih hx)
  induction h generalizing i with
  | nil => rfl
  | @cons b w ws xs ys ht hp ih =>
    simp only [List.flatten_cons,List.flatMap_append,partsWord]
    have eq₁ : xs.flatMap (fun x => x.2.word (selector pick b (w::ws) i x.1)) =
        spelling xs (pick i) := by
      apply spelling_eq_of_selection
      intro x hx
      have hu := (ht.mem hx).2
      have hp := x.width_pos
      exact if_pos (by omega)
    have eq₂ : ys.flatten.flatMap (fun x => x.2.word (selector pick b (w::ws) i x.1)) =
        partsWord pick ys (i+1) := by
      rw [← ih (i+1)]
      apply List.flatMap_congr
      intro x hx
      have hb := lower hp hx
      rw [selector,if_neg (by omega : ¬ x.1<b+w)]
    rw [eq₁,eq₂]

/-- Arbitrary masks on the original pieces are realized by true
derivations, even when some pieces happen to be empty. -/
theorem replay_parts (short : ShortChoice G T) (ws : List ℕ)
    {X : N} (p : Parse G X) (base : ℕ) (hw : ws.sum=p.yield.length) :
    ∃ gs : List (List (Located G)),
      gs.flatten=locations short (endCuts base ws).toFinset p base ∧ Parts G base ws gs ∧
      ∀ pick : ℕ → Bool, ∃ q : Parse G X, q.yield=partsWord pick gs 0 := by
  obtain ⟨gs,he,hP⟩ := forall_parts short ws p base hw
  refine ⟨gs,he,hP,fun pick => ⟨replay short (endCuts base ws).toFinset (selector pick base ws 0) p base,?_⟩⟩
  rw [replay_yield,← he,hP.render]

theorem filter_exact_middle {base l r stop : ℕ} {as bs cs : List (Located G)}
    (ha : Tiles base l as) (hb : Tiles l r bs) (hc : Tiles r stop cs) :
    ((as++bs++cs).filter (within l r))=bs := by
  have h₁ : as.filter (within l r)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have h := (ha.mem hx).2
    have hpos := x.width_pos
    simp only [within,decide_eq_true_eq]
    omega
  have h₂ : bs.filter (within l r)=bs := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa only [within,decide_eq_true_eq] using hb.mem hx
  have h₃ : cs.filter (within l r)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have h := (hc.mem hx).1
    have hpos := x.width_pos
    simp only [within,decide_eq_true_eq]
    omega
  simp only [List.filter_append,h₁,h₂,h₃,List.nil_append,List.append_nil]

/-- The local bound on a piece is unchanged by adding other cuts
outside its open interval. -/
theorem bound_selected_piece (short : ShortChoice G T) (cuts : Finset ℕ)
    {X : N} (p : Parse G X) {base l r : ℕ} (hlr : l≤r) (hl : l∈cuts) (hr : r∈cuts)
    (hc : ∀ c ∈ cuts, c≤l ∨ r≤c) :
    (spelling ((locations short cuts p base).filter (within l r)) true).length ≤
      (2*p.height+1)*T := by
  rw [filter_between short cuts hlr hl hr hc]
  have hcard : (interior {l,r} base p.yield.length).card ≤ 2 := calc
    _ ≤ ({l,r} : Finset ℕ).card := Finset.card_filter_le _ _
    _ ≤ 2 := by simpa only [Finset.card_singleton] using Finset.card_insert_le l ({r} : Finset ℕ)
  have hlen := (count short {l,r} p base).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right p.height hcard) 1)
  refine (spelling_length_le (fun x hx => (bounds short {l,r} p base
    (List.mem_filter.mp hx).1).2.2.2)).trans (Nat.mul_le_mul_right T ?_)
  exact (List.length_filter_le _ _).trans hlen

end P11.FixedTyping.BinaryCFG.CutFrontier
