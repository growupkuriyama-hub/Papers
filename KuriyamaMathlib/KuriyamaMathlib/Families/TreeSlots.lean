import KuriyamaMathlib.Families.BracketedEnumeration
import KuriyamaMathlib.Core.WordCuts

/-! Prefix rigidity of indexed trees, with arbitrary continuation.
This is stronger than prefix-freeness at one fixed height and supports
occurrence analysis without a separate bracket-matching parser. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

theorem Tree.serialize_unary_tail {n : Nat} (t : Tree n) (u : Word Letter) :
    (Tree.unary t).serialize ++ u = unaryOpen :: (t.serialize ++ unaryClose :: u) := by
  simp [Tree.serialize, List.append_assoc]

theorem Tree.serialize_binary_tail {n : Nat} (l r : Tree n) (u : Word Letter) :
    (Tree.binary l r).serialize ++ u =
      binaryOpen :: (l.serialize ++ (r.serialize ++ binaryClose :: u)) := by
  simp [Tree.serialize, List.append_assoc]

theorem Tree.prefix_rigid {n : Nat} (t : Tree n) :
    ∀ {m : Nat} (s : Tree m) (u v : Word Letter),
      t.serialize ++ u = s.serialize ++ v →
        n = m ∧ t.serialize = s.serialize ∧ u = v := by
  induction t with
  | leaf =>
    intro m s u v h
    cases s with
    | leaf =>
      change Letter.leaf :: u = Letter.leaf :: v at h
      exact ⟨rfl,rfl,(List.cons.inj h).2⟩
    | unary s =>
      rw [Tree.serialize_unary_tail] at h
      change Letter.leaf :: u = unaryOpen :: _ at h
      cases (List.cons.inj h).1
    | binary l r =>
      rw [Tree.serialize_binary_tail] at h
      change Letter.leaf :: u = binaryOpen :: _ at h
      cases (List.cons.inj h).1
  | @unary n t ih =>
    intro m s u v h
    rw [Tree.serialize_unary_tail] at h
    cases s with
    | leaf =>
      change unaryOpen :: _ = Letter.leaf :: v at h
      cases (List.cons.inj h).1
    | unary s =>
      rw [Tree.serialize_unary_tail] at h
      obtain ⟨hn,hs,hv⟩ := ih s (unaryClose :: u) (unaryClose :: v) (List.cons.inj h).2
      exact ⟨congrArg Nat.succ hn, by simp only [Tree.serialize,hs], (List.cons.inj hv).2⟩
    | binary l r =>
      rw [Tree.serialize_binary_tail] at h
      cases (List.cons.inj h).1
  | @binary n l r ihl ihr =>
    intro m s u v h
    rw [Tree.serialize_binary_tail] at h
    cases s with
    | leaf =>
      change binaryOpen :: _ = Letter.leaf :: v at h
      cases (List.cons.inj h).1
    | unary s =>
      rw [Tree.serialize_unary_tail] at h
      cases (List.cons.inj h).1
    | binary l' r' =>
      rw [Tree.serialize_binary_tail] at h
      obtain ⟨hn,hl,hr⟩ := ihl l' (r.serialize ++ binaryClose :: u)
        (r'.serialize ++ binaryClose :: v) (List.cons.inj h).2
      obtain ⟨_,hs,hv⟩ := ihr r' (binaryClose :: u) (binaryClose :: v) hr
      exact ⟨congrArg Nat.succ hn,by simp only [Tree.serialize,hl,hs],(List.cons.inj hv).2⟩

theorem Tree.close_ne_prefix {n : Nat} (t : Tree n) (q u : Word Letter)
    (a : Letter) (ha : a = unaryClose ∨ a = binaryClose) :
    a :: u ≠ t.serialize ++ q := by
  intro h
  rcases ha with rfl | rfl <;> cases t <;> simp [Tree.serialize] at h

/-- A genuine one-hole tree, with its exact left/right terminal context. -/
inductive TreeSlot : Nat → Nat → Word Letter → Word Letter → Prop
  | root (n : Nat) : TreeSlot n n [] []
  | unary {n j p q} : TreeSlot n j p q →
      TreeSlot (n+1) j (unaryOpen :: p) (q ++ [unaryClose])
  | left {n j p q} (r : Tree n) : TreeSlot n j p q →
      TreeSlot (n+1) j (binaryOpen :: p) (q ++ r.serialize ++ [binaryClose])
  | right {n j p q} (l : Tree n) : TreeSlot n j p q →
      TreeSlot (n+1) j (binaryOpen :: (l.serialize ++ p)) (q ++ [binaryClose])

theorem TreeSlot.plug {n j : Nat} {p q : Word Letter} (h : TreeSlot n j p q)
    (t : Tree j) : ∃ s : Tree n, s.serialize = p ++ t.serialize ++ q := by
  induction h with
  | root n => exact ⟨t,by simp⟩
  | unary h ih =>
    obtain ⟨s,hs⟩ := ih t
    exact ⟨Tree.unary s,by simp [Tree.serialize,hs,List.append_assoc]⟩
  | left r h ih =>
    obtain ⟨s,hs⟩ := ih t
    exact ⟨Tree.binary s r,by simp [Tree.serialize,hs,List.append_assoc]⟩
  | right l h ih =>
    obtain ⟨s,hs⟩ := ih t
    exact ⟨Tree.binary l s,by simp [Tree.serialize,hs,List.append_assoc]⟩

/-- If a tree word starts within another tree word (not its continuation),
its entire occurrence is a genuine slot of the latter, of the same height. -/
theorem Tree.locate_slot {n : Nat} (t : Tree n) :
    ∀ {j : Nat} (s : Tree j) (p q tail : Word Letter),
      t.serialize ++ tail = p ++ s.serialize ++ q →
      p.length < t.serialize.length →
      ∃ q₀, TreeSlot n j p q₀ ∧ q = q₀ ++ tail := by
  induction t with
  | leaf =>
    intro j s p q tail h hp
    have hnil : p = [] := by
      apply List.length_eq_zero_iff.mp
      change p.length < 1 at hp
      omega
    subst p
    have he : (Tree.leaf : Tree 0).serialize ++ tail = s.serialize ++ q := by simpa using h
    obtain ⟨hn,_,hq⟩ := Tree.leaf.prefix_rigid s tail q he
    subst j
    exact ⟨[],TreeSlot.root 0,by simpa using hq.symm⟩
  | @unary n t ih =>
    intro j s p q tail h hp
    cases p with
    | nil =>
      have he : (Tree.unary t).serialize ++ tail = s.serialize ++ q := by simpa using h
      obtain ⟨hn,_,hq⟩ := (Tree.unary t).prefix_rigid s tail q he
      subst j
      exact ⟨[],TreeSlot.root (n+1),by simpa using hq.symm⟩
    | cons a p =>
      rw [Tree.serialize_unary_tail] at h
      simp only [List.cons_append] at h
      have hh := List.cons.inj h
      have ha := hh.1
      have ht := hh.2
      clear h hh
      subst a
      have h := ht
      by_cases hlt : p.length < t.serialize.length
      · obtain ⟨q₀,hs,hq⟩ := ih s p q (unaryClose :: tail) h hlt
        exact ⟨q₀ ++ [unaryClose],TreeSlot.unary hs,
          by simpa [List.append_assoc] using hq⟩
      · obtain ⟨u,hu,he⟩ := append_prefix_compare
          (a := p) (b := s.serialize ++ q) (l := t.serialize) (r := unaryClose :: tail)
          (by simpa only [List.append_assoc] using h.symm) (by omega)
        have hlen : p.length < t.serialize.length + 1 := by
          simp [Tree.serialize] at hp
          omega
        have hnil : u = [] := by
          apply List.length_eq_zero_iff.mp
          rw [hu,List.length_append] at hlen
          omega
        subst u
        have he' : unaryClose :: tail = s.serialize ++ q := by simpa using he
        exact False.elim (s.close_ne_prefix q tail unaryClose (Or.inl rfl) he')
  | @binary n l r ihl ihr =>
    intro j s p q tail h hp
    cases p with
    | nil =>
      have he : (Tree.binary l r).serialize ++ tail = s.serialize ++ q := by simpa using h
      obtain ⟨hn,_,hq⟩ := (Tree.binary l r).prefix_rigid s tail q he
      subst j
      exact ⟨[],TreeSlot.root (n+1),by simpa using hq.symm⟩
    | cons a p =>
      rw [Tree.serialize_binary_tail] at h
      simp only [List.cons_append] at h
      have hh := List.cons.inj h
      have ha := hh.1
      have ht := hh.2
      clear h hh
      subst a
      have h := ht
      by_cases hlt : p.length < l.serialize.length
      · obtain ⟨q₀,hs,hq⟩ := ihl s p q (r.serialize ++ binaryClose :: tail) h hlt
        exact ⟨q₀ ++ r.serialize ++ [binaryClose],TreeSlot.left r hs,
          by simpa [List.append_assoc] using hq⟩
      · obtain ⟨u,hu,he⟩ := append_prefix_compare
          (a := p) (b := s.serialize ++ q) (l := l.serialize)
          (r := r.serialize ++ binaryClose :: tail)
          (by simpa only [List.append_assoc] using h.symm) (by omega)
        by_cases hrt : u.length < r.serialize.length
        · obtain ⟨q₀,hs,hq⟩ := ihr s u q (binaryClose :: tail)
            (by simpa only [List.append_assoc] using he) hrt
          refine ⟨q₀ ++ [binaryClose],?_,by simpa [List.append_assoc] using hq⟩
          rw [hu]
          exact TreeSlot.right l hs
        · obtain ⟨v,hv,he'⟩ := append_prefix_compare
            (a := u) (b := s.serialize ++ q) (l := r.serialize) (r := binaryClose :: tail)
            he.symm (by omega)
          have hlen : p.length < l.serialize.length + r.serialize.length + 1 := by
            simp [Tree.serialize] at hp
            omega
          have hnil : v = [] := by
            apply List.length_eq_zero_iff.mp
            rw [hu,List.length_append,hv,List.length_append] at hlen
            omega
          subst v
          have he'' : binaryClose :: tail = s.serialize ++ q := by simpa using he'
          exact False.elim (s.close_ne_prefix q tail binaryClose (Or.inr rfl) he'')

theorem fullLanguage_replace (n j : Nat) (p q x y : Word Letter)
    (hx : x ∈ fullLanguage j) (hy : y ∈ fullLanguage j)
    (hw : p ++ x ++ q ∈ fullLanguage n) :
    p ++ y ++ q ∈ fullLanguage n := by
  obtain ⟨t,ht⟩ := hw
  obtain ⟨s,hs⟩ := hx
  obtain ⟨s',hs'⟩ := hy
  have he : t.serialize ++ [] = p ++ s.serialize ++ q := by simpa [ht,hs]
  have hlt : p.length < t.serialize.length := by
    have hpos := s.length_lower
    rw [ht,← hs]
    simp only [List.length_append]
    omega
  obtain ⟨q₀,hslot,hq⟩ := t.locate_slot s p q [] he hlt
  obtain ⟨t',ht'⟩ := hslot.plug s'
  exact ⟨t',by simpa [hq,hs'] using ht'⟩

end KuriyamaMathlib.BracketedDoubling
