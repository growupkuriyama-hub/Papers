import P10.ThreeRankCheck

namespace P10.ThreeLower

def Layered (m : A → A → A) (ρ : A → Nat) (k : Nat) : BinarySwitch A → Prop
  | .fixed _ => True
  | .hole x _ => ρ x=k
  | .fork l r =>
    Layered m ρ k l ∧ Layered m ρ k r ∧
    (0<l.holes+r.holes →
      ρ (m (l.base m) (r.base m))=k ∧
      ∃ J ∈ selectors, checkRankChoice m ρ (l.base m) (r.base m) J=true ∧
        (0<l.holes → J.testBit 0=false) ∧ (0<r.holes → J.testBit 1=false))

theorem binary_pos_iff_holes {N B H : Type} (a : Algebra (semigroupSignature N) B)
    (c : LinearContext (semigroupSignature N) H) (p p' : H → B) :
    0 < (c.toBinary a p p').holes ↔ Nonempty H := by
  letI := c.holeFintype
  rw [c.toBinary_count,Finite.card_pos_iff]

theorem toBinary_layered {m : A → A → A} {ρ : A → Nat} {k : Nat} {H : Type}
    (c : LinearContext (semigroupSignature A) H) (p p' : H → A)
    (h : c.RankTrace (namedBinaryObserver m) ρ k p) :
    Layered m ρ k (c.toBinary (namedBinaryObserver m) p p') := by
  let a := namedBinaryObserver m
  induction c with
  | ground => trivial
  | hole => exact h
  | @fork f H cs ih =>
    cases f with
    | some => trivial
    | none =>
      let ps (i : Fin 2) (x : H i) := p ⟨i,x⟩
      let qs (i : Fin 2) (x : H i) := p' ⟨i,x⟩
      let t (i : Fin 2) := (cs i).toBinary a (ps i) (qs i)
      change Layered m ρ k (.fork (t 0) (t 1))
      refine ⟨ih 0 _ _ (h.1 0),ih 1 _ _ (h.1 1),?_⟩
      intro hp
      have hn0 := binary_pos_iff_holes a (cs 0) (ps 0) (qs 0)
      have hn1 := binary_pos_iff_holes a (cs 1) (ps 1) (qs 1)
      have hN : Nonempty (Sigma H) := by
        by_cases h0 : 0<(t 0).holes
        · exact ⟨⟨0,(hn0.mp h0).some⟩⟩
        · have h1 : 0<(t 1).holes := by omega
          exact ⟨⟨1,(hn1.mp h1).some⟩⟩
      obtain ⟨hr,J,hJ,havoid⟩ := h.2 hN
      have hb (i : Fin 2) : (t i).base m=(cs i).value a (ps i) :=
        (cs i).toBinary_base a _ _
      obtain ⟨hset,hsel⟩ := slotCode_complete J
      refine ⟨?_,slotCode J,hsel,?_,?_,?_⟩
      · rw [hb 0,hb 1]
        exact hr
      · rw [hb 0,hb 1]
        apply checkRankChoice_complete
        rw [vec2_eq (fun i : Fin 2 => (cs i).value a (ps i)),hset]
        exact hJ
      · intro hh
        have ha := havoid 0 (hn0.mp hh)
        have hneg : ¬ (slotCode J).testBit 0=true := fun hbit =>
          ha (hset ▸ mem_slotSet.mpr hbit)
        simpa using hneg
      · intro hh
        have ha := havoid 1 (hn1.mp hh)
        have hneg : ¬ (slotCode J).testBit 1=true := fun hbit =>
          ha (hset ▸ mem_slotSet.mpr hbit)
        simpa using hneg

theorem switched_nonempty_iff (m : A → A → A) (t : BinarySwitch A) :
    (t.switched m).Nonempty ↔ 0<t.holes := by
  constructor
  · rintro ⟨x,hx⟩
    have hh : t.holes≠0 := fun h => by simp [t.switched_empty_of_zero m h] at hx
    omega
  · intro hp
    induction t with
    | fixed => contradiction
    | hole x y => exact ⟨y,Finset.mem_singleton_self _⟩
    | fork l r hl hr =>
      change 0<l.holes+r.holes at hp
      by_cases h0 : 0<l.holes
      · obtain ⟨x,hx⟩ := hl h0
        exact ⟨_,(BinarySwitch.mem_combine _ _ _ _ _ _).mpr (Or.inl ⟨x,hx,_,Or.inl rfl,rfl⟩)⟩
      · obtain ⟨y,hy⟩ := hr (by omega)
        exact ⟨_,(BinarySwitch.mem_combine _ _ _ _ _ _).mpr (Or.inr ⟨y,hy,rfl⟩)⟩

def layerCap (digits : Nat) (x : A) (L : Finset A) : Nat :=
  (digits / 4^(8*x.val+setCode L))%4

def layerStates (digits : Nat) : List (A × Nat) :=
  (elements.product (List.range 8)).filter fun p => p.2 == 0 ||
    decide (0 < layerCap digits p.1 (mask p.2))

theorem layerState_of_allowed (digits : Nat) (x : A) (s : Finset A)
    (h : s=∅ ∨ 0 < layerCap digits x s) : (x,setCode s) ∈ layerStates digits := by
  have hc : ∀ s : Finset A, setCode s<8 := by decide
  apply List.mem_filter.mpr
  refine ⟨List.mem_product.mpr ⟨mem_elements x,List.mem_range.mpr (hc s)⟩,?_⟩
  rcases h with rfl | h
  · simp [setCode]
  · have hp : decide (0 < layerCap digits x s)=true := decide_eq_true h
    simp [mask_setCode,hp]

def checkLayerCap (f : A → A → A) (ρ : A → Nat) (k digits : Nat) : Bool :=
  elements.all (fun x => elements.all fun y =>
    if rangeTest f x && rangeTest f y && decide (x≠y ∧ ρ x=k) then
      decide (1≤layerCap digits x {y})
    else true) &&
  (layerStates digits).all (fun s => (layerStates digits).all (fun t =>
    let r := BinarySwitch.combine f s.1 t.1 (mask s.2) (mask t.2)
    if decide (ρ (f s.1 t.1)=k) &&
      selectors.any (fun J => checkRankChoice f ρ s.1 t.1 J &&
        (s.2 == 0 || !J.testBit 0) && (t.2 == 0 || !J.testBit 1)) then
      decide (f s.1 t.1 ∉ r →
        min 4 (layerCap digits s.1 (mask s.2)+layerCap digits t.1 (mask t.2)) ≤
          layerCap digits (f s.1 t.1) r)
    else true))

theorem checkLayerCap_count (m : A → A → A) (ρ : A → Nat) (k digits : Nat)
    (h : checkLayerCap m ρ k digits=true) (t : BinarySwitch A)
    (hL : Layered m ρ k t) (hS : t.Sensitive m)
    (hA : t.Allowed (fun x y => rangeTest m x=true ∧ rangeTest m y=true)) :
    t.holes ≤ layerCap digits (t.base m) (t.switched m) := by
  simp only [checkLayerCap,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  induction t with
  | fixed => exact Nat.zero_le _
  | hole x y =>
    have hn : x≠y := fun h => hS (Finset.mem_singleton.mpr h)
    have hh := h.1 x (mem_elements x) y (mem_elements y)
    have hk : ρ x=k := hL
    change 1 ≤ layerCap digits x {y}
    simpa [hA.1,hA.2,hn,hk] using hh
  | fork l r hl hr =>
    have hs := BinarySwitch.sensitive_fork_children m l r hS
    have hl' := hl hL.1 hs.1 hA.1
    have hr' := hr hL.2.1 hs.2 hA.2
    have guard (t : BinarySwitch A) (ht : t.holes ≤ layerCap digits (t.base m) (t.switched m)) :
        t.switched m=∅ ∨ 0<layerCap digits (t.base m) (t.switched m) := by
      by_cases hz : t.holes=0
      · exact Or.inl (t.switched_empty_of_zero m hz)
      · exact Or.inr (lt_of_lt_of_le (Nat.pos_of_ne_zero hz) ht)
    let L := l.switched m
    let R := r.switched m
    let x := l.base m
    let y := r.base m
    change l.holes+r.holes ≤ layerCap digits (m x y) (BinarySwitch.combine m x y L R)
    by_cases hpos : 0<l.holes+r.holes
    · obtain ⟨hk,J,hJ,hc,h0,h1⟩ := hL.2.2 hpos
      have h₀ : setCode L=0 ∨ (!J.testBit 0)=true := by
        by_cases h₀ : 0<l.holes
        · exact Or.inr (by simp [h0 h₀])
        · have hh : L=∅ := l.switched_empty_of_zero m (by omega)
          exact Or.inl (by rw [hh]; simp [setCode])
      have h₁ : setCode R=0 ∨ (!J.testBit 1)=true := by
        by_cases h₁ : 0<r.holes
        · exact Or.inr (by simp [h1 h₁])
        · have hh : R=∅ := r.switched_empty_of_zero m (by omega)
          exact Or.inl (by rw [hh]; simp [setCode])
      have he := h.2 (x,setCode L) (layerState_of_allowed _ _ _ (guard l hl'))
        (y,setCode R) (layerState_of_allowed _ _ _ (guard r hr'))
      dsimp only at he
      simp only [mask_setCode] at he
      rw [if_pos ⟨hk,⟨J,hJ,⟨hc,h₀⟩,h₁⟩⟩] at he
      have hb := of_decide_eq_true he hS
      have ht := Nat.mod_lt (digits / 4^(8*(m x y).val+setCode (BinarySwitch.combine m x y L R)))
        (by decide : 0<4)
      change layerCap digits (m x y) (BinarySwitch.combine m x y L R)<4 at ht
      change l.holes≤layerCap digits x L at hl'
      change r.holes≤layerCap digits y R at hr'
      omega
    · omega

theorem checkLayerCap_sound (m : A → A → A) (ρ : A → Nat) (k digits : Nat)
    (h : checkLayerCap m ρ k digits=true) :
    LayerCancellationBound (namedBinaryObserver m) ρ k 4 := by
  intro H hH hD c p p' ht hp hp' hcard hfull
  let a := namedBinaryObserver m
  let t := c.toBinary a p p'
  have hs : t.Sensitive m := by
    intro hh
    obtain ⟨s,hu,he⟩ := (t.switched_exact m _).mp hh
    obtain ⟨u,hu',htrue⟩ := c.toBinary_simulates a p p' s
    have hne := c.boolSensitive_of_full a p p' hfull u
      (hu'.symm.trans (he.trans (c.toBinary_base a p p')))
    obtain ⟨i,hi⟩ := htrue hu
    have hh := congrFun hne i
    simp [hi] at hh
  have hA : t.Allowed (fun x y => rangeTest m x=true ∧ rangeTest m y=true) :=
    c.toBinary_allowed a p p' _ (fun i => ⟨
      (rangeTest_iff m _).mpr ((namedBinaryObserver_nonleaf m _).mp (hp i)),
      (rangeTest_iff m _).mpr ((namedBinaryObserver_nonleaf m _).mp (hp' i))⟩)
  have hbig := checkLayerCap_count m ρ k digits h t (toBinary_layered c p p' ht) hs hA
  have hb := Nat.mod_lt (digits / 4^(8*(t.base m).val+setCode (t.switched m))) (by decide : 0<4)
  change layerCap digits (t.base m) (t.switched m) < 4 at hb
  have hlt := hbig.trans_lt hb
  change (c.toBinary a p p').holes < 4 at hlt
  rw [c.toBinary_count,Nat.card_eq_fintype_card] at hlt
  omega

end P10.ThreeLower
