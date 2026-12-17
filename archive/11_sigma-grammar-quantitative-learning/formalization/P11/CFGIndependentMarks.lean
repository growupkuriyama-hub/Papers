import P11.CFGSentinelPositions

/-! Combine separately witnessed, non-overlapping same-parse
occurrences into one derivation replay plan. Locations refer to
old half-open word coordinates. -/

namespace P11.FixedTyping.BinaryCFG.Mark

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

/-- The two positive-width slots do not overlap. -/
def Apart (x y : Located G) : Prop := x.1+x.width ≤ y.1 ∨ y.1+y.width ≤ x.1

theorem Apart.symm {x y : Located G} (h : Apart x y) : Apart y x := Or.symm h

theorem exists_loc {p : Parse G X} (m : Mark G p) (base : ℕ) :
    ∃ x, x ∈ m.locations base := by
  induction m generalizing base with
  | atRoot => exact ⟨_,List.mem_cons_self⟩
  | unit _ ih => exact ih base
  | left _ ih => exact ih base
  | right _ ih => exact ih _
  | both _ _ ih _ =>
    obtain ⟨x,hx⟩ := ih base
    exact ⟨x,List.mem_append_left _ hx⟩

private theorem root_overlap {p : Parse G X} (q : Parse G X)
    (m : Mark G p) (base : ℕ)
    (h : ∀ x ∈ (Mark.atRoot p q).locations base, ∀ y ∈ m.locations base, Apart x y) :
    False := by
  obtain ⟨y,hy⟩ := m.exists_loc base
  obtain ⟨hy₁,hy₂⟩ := m.location_bounds base hy
  let x : Located G := (base,⟨X,⟨p,q⟩⟩)
  have hx : x ∈ (Mark.atRoot p q).locations base := List.mem_cons_self
  have hz := h x hx y hy
  change base+p.yield.length ≤ y.1 ∨ y.1+y.width ≤ base at hz
  have hpos := y.width_pos
  rcases hz with hh | hh <;> omega

/-- A single actual occurrence, supplied by a derivation context,
can be recorded at its original start position. -/
def locate {Y : N} (p q : Parse G Y) :
    {Z : N} → (c : ParseContext G Y Z) → Mark G (c.plug p)
  | _, .hole => .atRoot p q
  | _, .unit _ c => .unit (locate p q c)
  | _, .left _ c _ => .left (locate p q c)
  | _, .right _ _ c => .right (locate p q c)

theorem locate_exact {Y : N} (c : ParseContext G Y X) (p q : Parse G Y) (base : ℕ) :
    (locate p q c).locations base = [(base+c.prefixWord.length,⟨Y,⟨p,q⟩⟩)] := by
  induction c generalizing base <;>
    simp [locate,locations,ParseContext.prefixWord,ParseContext.plug,Nat.add_assoc, *]

/-- Unify two plans on the same parse. An overlap is never handled
by silently preferring one rewrite. The size and location of the
before and after derivations are unchanged by this merge. -/
theorem merge_locations {p : Parse G X} (m n : Mark G p) (base : ℕ)
    (h : ∀ x ∈ m.locations base, ∀ y ∈ n.locations base, Apart x y) :
    ∃ w : Mark G p, ∀ x, x ∈ w.locations base ↔
      x ∈ m.locations base ∨ x ∈ n.locations base := by
  induction p generalizing base with
  | leaf h₀ =>
    cases m with
    | atRoot p q => exact (root_overlap q n base h).elim
  | unit h₀ p ih =>
    cases m with
    | atRoot _ q => exact (root_overlap q n base h).elim
    | unit m =>
      cases n with
      | atRoot _ q => exact (root_overlap q (.unit m) base
          (fun x hx y hy => (h y hy x hx).symm)).elim
      | unit n =>
        obtain ⟨w,hw⟩ := ih m n base h
        exact ⟨.unit w,hw⟩
  | @fork X Y Z h₀ p q ihp ihq =>
    let next := base+p.yield.length
    cases m with
    | atRoot _ v => exact (root_overlap v n base h).elim
    | left m =>
      cases n with
      | atRoot _ v => exact (root_overlap v (.left m) base
          (fun x hx y hy => (h y hy x hx).symm)).elim
      | left n =>
        obtain ⟨w,hw⟩ := ihp m n base h
        exact ⟨.left w,hw⟩
      | right n => exact ⟨.both m n,fun _ => List.mem_append⟩
      | both n₁ n₂ =>
        obtain ⟨w,hw⟩ := ihp m n₁ base
          (fun x hx y hy => h x hx y (List.mem_append_left _ hy))
        refine ⟨.both w n₂,fun x => ?_⟩
        simp only [locations,List.mem_append,hw,or_assoc]
    | right m =>
      cases n with
      | atRoot _ v => exact (root_overlap v (.right m) base
          (fun x hx y hy => (h y hy x hx).symm)).elim
      | left n => exact ⟨.both n m,by simp only [locations,List.mem_append,or_comm,implies_true]⟩
      | right n =>
        obtain ⟨w,hw⟩ := ihq m n next h
        exact ⟨.right w,hw⟩
      | both n₁ n₂ =>
        obtain ⟨w,hw⟩ := ihq m n₂ next
          (fun x hx y hy => h x hx y (List.mem_append_right _ hy))
        refine ⟨.both n₁ w,fun x => ?_⟩
        change x ∈ n₁.locations base ++ w.locations next ↔
          x ∈ m.locations next ∨ x ∈ n₁.locations base ++ n₂.locations next
        simp only [List.mem_append,hw]
        tauto
    | both m₁ m₂ =>
      cases n with
      | atRoot _ v => exact (root_overlap v (.both m₁ m₂) base
          (fun x hx y hy => (h y hy x hx).symm)).elim
      | left n =>
        obtain ⟨w,hw⟩ := ihp m₁ n base
          (fun x hx y hy => h x (List.mem_append_left _ hx) y hy)
        refine ⟨.both w m₂,fun x => ?_⟩
        simp only [locations,List.mem_append,hw]
        tauto
      | right n =>
        obtain ⟨w,hw⟩ := ihq m₂ n next
          (fun x hx y hy => h x (List.mem_append_right _ hx) y hy)
        refine ⟨.both m₁ w,fun x => ?_⟩
        change x ∈ m₁.locations base ++ w.locations next ↔
          x ∈ m₁.locations base ++ m₂.locations next ∨ x ∈ n.locations next
        simp only [List.mem_append,hw,or_assoc]
      | both n₁ n₂ =>
        obtain ⟨w₁,hw₁⟩ := ihp m₁ n₁ base
          (fun x hx y hy => h x (List.mem_append_left _ hx) y (List.mem_append_left _ hy))
        obtain ⟨w₂,hw₂⟩ := ihq m₂ n₂ next
          (fun x hx y hy => h x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
        refine ⟨.both w₁ w₂,fun x => ?_⟩
        change x ∈ w₁.locations base ++ w₂.locations next ↔
          x ∈ m₁.locations base ++ m₂.locations next ∨
            x ∈ n₁.locations base ++ n₂.locations next
        simp only [List.mem_append,hw₁,hw₂]
        tauto

/-- Any nonempty family of witnessed, pairwise disjoint slots forms
one joint parse plan. The witnesses may be chosen separately in
each lot. -/
theorem pack_locations {p : Parse G X} (base : ℕ)
    (xs : List (Located G)) (h₀ : xs ≠ []) (hd : xs.Pairwise Apart)
    (hex : ∀ x ∈ xs, ∃ m : Mark G p, m.locations base=[x]) :
    ∃ m : Mark G p, ∀ x, x ∈ m.locations base ↔ x ∈ xs := by
  induction xs with
  | nil => exact (h₀ rfl).elim
  | cons x ys ih =>
    obtain ⟨m,hm⟩ := hex x List.mem_cons_self
    by_cases hy : ys=[]
    · subst ys
      exact ⟨m, by simp [hm]⟩
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    obtain ⟨n,hn⟩ := ih hy hd₂ (fun y h => hex y (List.mem_cons_of_mem _ h))
    obtain ⟨w,hw⟩ := merge_locations m n base (by
      intro a ha b hb
      rw [hm] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact hd₁ b ((hn b).mp hb))
    exact ⟨w,fun a => by rw [hw,hm,hn]; simp⟩


/-- Sorted witnessed sites can be packed in their exact original
order, with the same replacement inside every slot. -/
theorem pack_ordered_locations {p : Parse G X} (base : ℕ)
    (xs : List (Located G)) (h₀ : xs ≠ [])
    (hd : xs.Pairwise (fun x y => x.1+x.width ≤ y.1))
    (hex : ∀ x ∈ xs, ∃ c : ParseContext G x.2.1 X,
      c.plug x.2.2.before = p ∧ x.1=base+c.prefixWord.length) :
    ∃ m : Mark G p, m.locations base = xs := by
  obtain ⟨m,hm⟩ := pack_locations (p := p) base xs h₀ (hd.imp (fun h => Or.inl h)) (by
    intro x hx
    obtain ⟨c,h₁,h₂⟩ := hex x hx
    subst p
    refine ⟨locate x.2.2.before x.2.2.after c,?_⟩
    rw [locate_exact]
    have hh : (base+c.prefixWord.length,⟨x.2.1,⟨x.2.2.before,x.2.2.after⟩⟩) = x := by
      cases x with
      | mk i s =>
        cases s with
        | mk Y t =>
          cases t
          simp only [Prod.mk.injEq]
          exact ⟨h₂.symm,True.intro⟩
    rw [hh])
  have hL := m.location_disjoint base
  have hn (ys : List (Located G))
      (h : ys.Pairwise (fun x y => x.1+x.width ≤ y.1)) : ys.Nodup :=
    h.imp (by
      intro a b he hn
      subst b
      have hp := a.width_pos
      omega)
  have hp := (List.perm_ext_iff_of_nodup (hn _ hL) (hn _ hd)).mpr hm
  refine ⟨m,List.Perm.eq_of_sorted ?_ hL hd hp⟩
  intro a b _ _ ha hb
  have hpa := a.width_pos
  have hpb := b.width_pos
  exact (show False by omega).elim

end P11.FixedTyping.BinaryCFG.Mark
