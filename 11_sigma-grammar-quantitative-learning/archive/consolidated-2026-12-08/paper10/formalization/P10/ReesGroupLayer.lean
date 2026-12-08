import P10.IndexedProducts

namespace P10

variable {A G I J : Type} [Semigroup A] [Group G] {K : Set A}
    (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K)

noncomputable def ReesIdealChart.middle (x : A) : G := by
  classical
  exact if h : x ∈ K then ((C.coordinates x).mp h).choose.2.1 else 1

theorem ReesIdealChart.middle_element (i : I) (g : G) (l : J) :
    C.middle (C.element (i,g,l)) = g := by
  classical
  have h : C.element (i,g,l) ∈ K := (C.coordinates _).mpr ⟨_,rfl⟩
  have he := C.injective ((C.coordinates (C.element (i,g,l))).mp h).choose_spec
  simpa only [middle,dif_pos h] using congrArg (fun p : I × G × J => p.2.1) he

theorem ReesIdealChart.outer_element_iff (i : I) (g : G) (l : J) (x : A) :
    C.outerRelation (C.element (i,g,l)) x ↔ ∃ g', x = C.element (i,g',l) := by
  constructor
  · rintro (rfl | ⟨i',l',u,u',he,hx⟩)
    · exact ⟨g,rfl⟩
    · have he := C.injective he
      have hi : i'=i := congrArg (fun p : I × G × J => p.1) he
      have hl : l'=l := congrArg (fun p : I × G × J => p.2.2) he
      subst i'
      subst l'
      exact ⟨u',hx.symm⟩
  · rintro ⟨g',rfl⟩
    exact Or.inr ⟨i,l,g,g',rfl,rfl⟩

include hK in
theorem ReesIdealChart.groupPolynomial {H : Type}
    (c : LinearPolynomial (semigroupSignature A) A H) (b : H → A) :
    ∃ w : ReadProduct H A G, w.labels.Nodup ∧ (∀ i, i ∈ w.labels) ∧
      ((∃ x, ∀ v, (∀ i, C.outerRelation (b i) (v i)) → c.value semigroupObserver v = x) ∨
       ∃ i l, ∀ v, (∀ h, C.outerRelation (b h) (v h)) →
          c.value semigroupObserver v = C.element (i,w.value v,l)) := by
  classical
  induction c with
  | param x =>
    exact ⟨ReadProduct.scalar 1,by simp, (fun i => i.elim), Or.inl ⟨x,fun _ _ => rfl⟩⟩
  | hole =>
    refine ⟨ReadProduct.oneRead PUnit.unit C.middle,by simp,by simp,?_⟩
    by_cases hb : b PUnit.unit ∈ K
    · obtain ⟨⟨i,g,l⟩,he⟩ := (C.coordinates _).mp hb
      refine Or.inr ⟨i,l,fun v hv => ?_⟩
      have hh := hv PUnit.unit
      rw [← he] at hh
      obtain ⟨g',hg⟩ := (C.outer_element_iff i g l _).mp hh
      simp [LinearPolynomial.value,hg,C.middle_element]
    · refine Or.inl ⟨b PUnit.unit,fun v hv => ?_⟩
      rcases hv PUnit.unit with he | ⟨i,l,g,g',he,_⟩
      · exact he.symm
      · exact False.elim (hb ((C.coordinates _).mpr ⟨_,he⟩))
  | @fork f H cs ih =>
    cases f with
    | some x =>
      exact ⟨ReadProduct.scalar 1,by simp,fun s => Fin.elim0 s.1,Or.inl ⟨x,fun _ _ => rfl⟩⟩
    | none =>
      let q (j : Fin 2) (v : Sigma H → A) := (cs j).value semigroupObserver (fun k => v ⟨j,k⟩)
      have hr (v : Sigma H → A) :
          (LinearPolynomial.fork none cs).value semigroupObserver v = q 0 v * q 1 v := rfl
      choose W nd all hw using fun j : Fin 2 => ih j (fun k => b ⟨j,k⟩)
      let U (j : Fin 2) : ReadProduct (Sigma H) A G := (W j).rename (Sigma.mk j)
      have nU (j : Fin 2) : (U j).labels.Nodup := by
        simpa only [U,ReadProduct.labels_rename] using (nd j).map
          (fun _ _ he => by cases he; rfl : Function.Injective (Sigma.mk j))
      let labels := (U 0).labels ++ (U 1).labels
      have hn : labels.Nodup := by
        apply (nU 0).append (nU 1)
        intro h hx hy
        rw [show (U 0).labels = (W 0).labels.map (Sigma.mk (0 : Fin 2)) from ReadProduct.labels_rename _ _] at hx
        rw [show (U 1).labels = (W 1).labels.map (Sigma.mk (1 : Fin 2)) from ReadProduct.labels_rename _ _] at hy
        obtain ⟨x,_,hx⟩ := List.mem_map.mp hx
        obtain ⟨y,_,hy⟩ := List.mem_map.mp hy
        have hne : (0 : Fin 2) ≠ 1 := by decide
        exact hne (congrArg Sigma.fst (hx.trans hy.symm))
      have ha (p : Sigma H) : p ∈ labels := by
        obtain ⟨j,k⟩ := p
        have hj : ∀ j : Fin 2, j=0 ∨ j=1 := by decide
        rcases hj j with rfl | rfl
        · apply List.mem_append_left (U 1).labels
          rw [show (U 0).labels = (W 0).labels.map (Sigma.mk (0 : Fin 2)) from ReadProduct.labels_rename _ _]
          exact List.mem_map.mpr ⟨k,all 0 k,rfl⟩
        · apply List.mem_append_right (U 0).labels
          rw [show (U 1).labels = (W 1).labels.map (Sigma.mk (1 : Fin 2)) from ReadProduct.labels_rename _ _]
          exact List.mem_map.mpr ⟨k,all 1 k,rfl⟩
      have hchild (j : Fin 2) :
          (∃ x, ∀ v, (∀ i, C.outerRelation (b i) (v i)) → q j v = x) ∨
          ∃ i l, ∀ v, (∀ h, C.outerRelation (b h) (v h)) →
            q j v = C.element (i,(U j).value v,l) := by
        rcases hw j with ⟨x,hx⟩ | ⟨i,l,hx⟩
        · exact Or.inl ⟨x,fun v hv => hx _ (fun k => hv ⟨j,k⟩)⟩
        · exact Or.inr ⟨i,l,fun v hv => by
            simpa only [U,ReadProduct.value_rename] using hx _ (fun t => hv ⟨j,t⟩)⟩
      have lift (w : ReadProduct (Sigma H) A G) (h : w.labels=labels) :
          ((∃ x, ∀ v, (∀ i, C.outerRelation (b i) (v i)) →
              (LinearPolynomial.fork none cs).value semigroupObserver v=x) ∨
           ∃ i l, ∀ v, (∀ j, C.outerRelation (b j) (v j)) →
              (LinearPolynomial.fork none cs).value semigroupObserver v=C.element (i,w.value v,l)) →
          ∃ w : ReadProduct (Sigma H) A G, w.labels.Nodup ∧ (∀ i, i ∈ w.labels) ∧
            ((∃ x, ∀ v, (∀ i, C.outerRelation (b i) (v i)) →
                (LinearPolynomial.fork none cs).value semigroupObserver v=x) ∨
             ∃ i l, ∀ v, (∀ j, C.outerRelation (b j) (v j)) →
                (LinearPolynomial.fork none cs).value semigroupObserver v=C.element (i,w.value v,l)) :=
        fun hh => ⟨w,h ▸ hn,fun i => h ▸ ha i,hh⟩
      rcases hchild 0 with ⟨x,hx⟩ | ⟨i,l,hx⟩ <;>
        rcases hchild 1 with ⟨y,hy⟩ | ⟨j,m,hy⟩
      · apply lift (ReadProduct.dummy labels) (by simp)
        exact Or.inl ⟨x*y,fun v hv => by rw [hr,hx v hv,hy v hv]⟩
      · obtain ⟨F,φ,h⟩ := C.left_translation hK j m x
        apply lift ((ReadProduct.dummy (U 0).labels).append ((U 1).prepend (φ j))) (by simp [labels])
        exact Or.inr ⟨F j,m,fun v hv => by rw [hr,hx v hv,hy v hv,h]; simp⟩
      · obtain ⟨F,φ,h⟩ := C.right_translation hK i l y
        apply lift ((U 0).append ((ReadProduct.dummy (U 1).labels).prepend (φ l))) (by simp [labels])
        exact Or.inr ⟨i,F l,fun v hv => by rw [hr,hx v hv,hy v hv,h]; simp⟩
      · apply lift ((U 0).append ((U 1).prepend (C.sandwich l j))) (by simp [labels])
        exact Or.inr ⟨i,m,fun v hv => by rw [hr,hx v hv,hy v hv,C.product]; simp [mul_assoc]⟩

theorem ReesIdealChart.outer_sequentialAbelian :
    (C.outerCongruence hK).SequentialAbelian := by
  classical
  intro H hf c b
  obtain ⟨W,hn,ha,hw⟩ := C.groupPolynomial hK c b
  let ord := W.order hn ha
  refine ⟨ord,fun l u v y z hlu _ hv hy hz he => ?_⟩
  let x₁ (i : H) := if (ord i).val < l then v i else z i
  let x₂ (i : H) := if (ord i).val < l then v i else
    if (ord i).val < u then y i else z i
  let x₃ (i : H) := if l ≤ (ord i).val ∧ (ord i).val < u then y i else z i
  have h₁ (i) : C.outerRelation (b i) (x₁ i) := by
    by_cases h : (ord i).val < l
    · simpa only [x₁,if_pos h] using hv i
    · simpa only [x₁,if_neg h] using hz i
  have h₂ (i) : C.outerRelation (b i) (x₂ i) := by
    by_cases h : (ord i).val < l
    · simpa only [x₂,if_pos h] using hv i
    · by_cases h' : (ord i).val < u
      · simpa only [x₂,if_neg h,if_pos h'] using hy i
      · simpa only [x₂,if_neg h,if_neg h'] using hz i
  have h₃ (i) : C.outerRelation (b i) (x₃ i) := by
    by_cases h : l ≤ (ord i).val ∧ (ord i).val < u
    · simpa only [x₃,if_pos h] using hy i
    · simpa only [x₃,if_neg h] using hz i
  change c.value semigroupObserver x₁ = c.value semigroupObserver x₂ at he
  change c.value semigroupObserver z = c.value semigroupObserver x₃
  rcases hw with ⟨s,hs⟩ | ⟨i,m,hs⟩
  · rw [hs _ hz,hs _ h₃]
  · rw [hs _ h₁,hs _ h₂] at he
    have hh := congrArg (fun p : I × G × J => p.2.1) (C.injective he)
    rw [hs _ hz,hs _ h₃]
    exact congrArg (fun g => C.element (i,g,m)) (W.transfer hn ha l u hlu v y z hh)

end P10
