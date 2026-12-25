import P13.FewPlaces
import P13.CrossingFamily
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Lemma "Counting paths of four edges" of the edition of 25 December
2026 (evening): many paths, and the subtree exchange that replaces a
single edge label. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Transient

section Paths
variable (R : ℕ → ℕ → Prop)

/-- A path of four edges with increasing vertices. -/
def IsPath (f : Fin 5 → ℕ) : Prop := StrictMono f ∧ ∀ k : Fin 4, R (f k.castSucc) (f k.succ)

/-- Among more than 4k vertices there is a path of four edges, if any
k+1 vertices contain an edge. -/
theorem exists_path {k : ℕ} (E : Finset ℕ)
    (arrow : ∀ E'⊆E, k<E'.card → ∃ i∈E', ∃ j∈E', i<j ∧ R i j) (h : 4*k<E.card) :
    ∃ f : Fin 5 → ℕ, IsPath R f ∧ ∀ i, f i∈E := by
  classical
  let next (D : Finset ℕ) := D.filter fun j => ∃ i∈D, i<j ∧ R i j
  have sub (D : Finset ℕ) : next D⊆D := Finset.filter_subset _ _
  have drop (D : Finset ℕ) (hD : D⊆E) : D.card≤(next D).card+k := by
    have h1 : (D\next D).card≤k := by
      by_contra hlt
      obtain ⟨i,hi,j,hj,hij,hr⟩ := arrow (D\next D) (Finset.sdiff_subset.trans hD) (Nat.lt_of_not_le hlt)
      obtain ⟨hj1,hj2⟩ := Finset.mem_sdiff.mp hj
      exact hj2 (Finset.mem_filter.mpr ⟨hj1,i,(Finset.mem_sdiff.mp hi).1,hij,hr⟩)
    have h2 := Finset.card_sdiff_add_card_eq_card (sub D)
    omega
  have h1 := drop E (Finset.Subset.refl _)
  have s1 := sub E
  have h2 := drop _ s1
  have s2 := (sub (next E)).trans s1
  have h3 := drop _ s2
  have s3 := (sub (next (next E))).trans s2
  have h4 := drop _ s3
  have hne : (next (next (next (next E)))).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v4,h4⟩ := hne
  obtain ⟨m4,v3,h3,l3,r3⟩ := Finset.mem_filter.mp h4
  obtain ⟨m3,v2,h2,l2,r2⟩ := Finset.mem_filter.mp h3
  obtain ⟨m2,v1,h1,l1,r1⟩ := Finset.mem_filter.mp h2
  obtain ⟨m1,v0,h0,l0,r0⟩ := Finset.mem_filter.mp h1
  refine ⟨![v0,v1,v2,v3,v4],⟨?_,?_⟩,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact l0
    · exact l1
    · exact l2
    · exact l3
  · intro i
    fin_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
  · intro i
    fin_cases i
    · exact h0
    · exact m1
    · exact s1 m2
    · exact s2 m3
    · exact s3 m4

/-- At least (t/(5r))^5 paths, r=4k+1. -/
theorem many_paths {k : ℕ} (D : Finset ℕ) (P : Finset (Fin 5 → ℕ))
    (hP : ∀ f, IsPath R f → (∀ i, f i∈D) → f∈P) (hPD : ∀ f∈P, IsPath R f ∧ ∀ i, f i∈D)
    (arrow : ∀ E⊆D, k<E.card → ∃ i∈E, ∃ j∈E, i<j ∧ R i j) (hk : 1≤k) (ht : 4*k+1≤D.card) :
    D.card^5≤(5*(4*k+1))^5*P.card := by
  classical
  let r := 4*k+1
  let t := D.card
  have hr5 : 5≤r := by dsimp only [r]; omega
  let verts (f : Fin 5 → ℕ) : Finset ℕ := Finset.univ.image f
  have fibre (f : Fin 5 → ℕ) (hf : f∈P) :
      ((Finset.powersetCard r D).filter fun E => verts f⊆E).card≤(t-5).choose (r-5) := by
    obtain ⟨⟨hm,_⟩,hD⟩ := hPD f hf
    have hc : (verts f).card=5 := by
      rw [Finset.card_image_of_injective _ hm.injective,Finset.card_univ,Fintype.card_fin]
    have hs : verts f⊆D := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hD i
    have h1 : (Finset.powersetCard (r-5) (D\verts f)).card=(t-5).choose (r-5) := by
      rw [Finset.card_powersetCard,Finset.card_sdiff hs,hc]
    rw [←h1]
    apply Finset.card_le_card_of_injOn (fun E => E\verts f)
    · intro E hE
      obtain ⟨h2,h3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hE)
      obtain ⟨h4,h5⟩ := Finset.mem_powersetCard.mp h2
      apply Finset.mem_coe.mpr
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.sdiff_subset_sdiff h4 (Finset.Subset.refl _),?_⟩
      rw [Finset.card_sdiff h3,hc,h5]
    · intro E hE E' hE' h
      have h3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hE)).2
      have h3' := (Finset.mem_filter.mp (Finset.mem_coe.mp hE')).2
      have h6 : E\verts f=E'\verts f := h
      rw [←Finset.sdiff_union_of_subset h3,h6,Finset.sdiff_union_of_subset h3']
  have cover : Finset.powersetCard r D⊆
      P.biUnion fun f => (Finset.powersetCard r D).filter fun E => verts f⊆E := by
    intro E hE
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp hE
    obtain ⟨f,hf,hfE⟩ := exists_path R (k:=k) E (fun E' h => arrow E' (h.trans h1))
      (by rw [h2]; exact Nat.lt_succ_self _)
    refine Finset.mem_biUnion.mpr ⟨f,hP f hf fun i => h1 (hfE i),Finset.mem_filter.mpr ⟨hE,?_⟩⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfE i
  have h1 : t.choose r≤P.card*(t-5).choose (r-5) := by
    have h2 := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul _ _ _ fibre)
    rwa [Finset.card_powersetCard] at h2
  have hrt : r≤t := ht
  have h2 : t.choose r*r.choose 5=t.choose 5*(t-5).choose (r-5) := Nat.choose_mul hrt hr5
  have hpos : 0<(t-5).choose (r-5) := Nat.choose_pos (by omega)
  have h3 : t.choose 5≤P.card*r.choose 5 := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      t.choose 5*(t-5).choose (r-5) = t.choose r*r.choose 5 := h2.symm
      _ ≤ P.card*(t-5).choose (r-5)*r.choose 5 := Nat.mul_le_mul_right _ h1
      _ = P.card*r.choose 5*(t-5).choose (r-5) := by ring
  have h4 : t.descFactorial 5≤P.card*r.descFactorial 5 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    have h5 := Nat.mul_le_mul_left (Nat.factorial 5) h3
    calc
      _ ≤ Nat.factorial 5*(P.card*r.choose 5) := h5
      _ = _ := by ring
  have h5 : (t+1-5)^5≤t.descFactorial 5 := Nat.pow_sub_le_descFactorial t 5
  have h6 : r.descFactorial 5≤r^5 := Nat.descFactorial_le_pow r 5
  have h7 : t≤5*(t+1-5) := by omega
  calc
    t^5 ≤ (5*(t+1-5))^5 := Nat.pow_le_pow_left h7 5
    _ = 5^5*(t+1-5)^5 := Nat.mul_pow _ _ _
    _ ≤ 5^5*(P.card*r^5) := Nat.mul_le_mul_left _ ((h5.trans h4).trans (Nat.mul_le_mul_left _ h6))
    _ = (5*r)^5*P.card := by rw [Nat.mul_pow]; ring

/-- Records that omit one of the five vertices. -/
theorem paths_from_records {K : Type*} [Fintype K] [DecidableEq K] (D : Finset ℕ)
    (P : Finset (Fin 5 → ℕ)) (hPD : ∀ f∈P, ∀ i, f i∈D) (key : (Fin 5 → ℕ) → K) (om : K → Fin 5)
    (inj : ∀ f∈P, ∀ g∈P, key f=key g → (∀ i, i≠om (key f) → f i=g i) → f=g) :
    P.card≤Fintype.card K*D.card^4 := by
  classical
  have fibre (κ : K) : (P.filter fun f => key f=κ).card≤D.card^4 := by
    let box := Fintype.piFinset fun i : Fin 5 => if i=om κ then ({0} : Finset ℕ) else D
    have hbox : box.card=D.card^4 := by
      rw [Fintype.card_piFinset]
      have h1 : ∀ i : Fin 5, (if i=om κ then ({0} : Finset ℕ) else D).card=if i=om κ then 1 else D.card := by
        intro i
        split_ifs
        · exact Finset.card_singleton 0
        · rfl
      simp only [h1]
      rw [Finset.prod_ite,Finset.prod_const_one,one_mul,Finset.prod_const,Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    rw [←hbox]
    apply Finset.card_le_card_of_injOn (fun f => Function.update f (om κ) 0)
    · intro f hf
      have hfP := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).1
      apply Finset.mem_coe.mpr
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases h : i=om κ
      · subst h
        simp
      · simp only [if_neg h]
        rw [Function.update_of_ne h]
        exact hPD f hfP i
    · intro f hf g hg h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      obtain ⟨h3,h4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      apply inj f h1 g h3 (h2.trans h4.symm)
      intro i hi
      rw [h2] at hi
      have h5 : Function.update f (om κ) 0 i=Function.update g (om κ) 0 i := congrFun h i
      rwa [Function.update_of_ne hi,Function.update_of_ne hi] at h5
  have h1 := Finset.card_le_mul_card_image (f:=key) P (D.card^4) (fun κ _ => fibre κ)
  rw [Nat.mul_comm]
  exact h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
end Paths

variable {A N S : Type*} {G : BinaryCFG N A}

/-- A lowest node that covers one of the labels in full covers only one.
The labels are the intervals [b k,b (k+1)), k<K. -/
theorem lowest_label {b : ℕ → ℕ} (hb : StrictMono b) (K : ℕ) {X : N} (p : Parse G X) (o : ℕ)
    (h : ∃ k<K, o≤b k ∧ b (k+1)≤o+p.yield.length) :
    ∃ (Y : N) (c : ParseContext G Y X) (q : Parse G Y) (k : ℕ), c.plug q=p ∧ k<K ∧
      o+c.prefixWord.length≤b k ∧ b (k+1)≤o+c.prefixWord.length+q.yield.length ∧
      ∀ k'<K, o+c.prefixWord.length≤b k' → b (k'+1)≤o+c.prefixWord.length+q.yield.length → k'=k := by
  have next (i j : ℕ) (hij : i<j) : b (i+1)≤b j := hb.monotone hij
  have step (i : ℕ) : b i<b (i+1) := hb (Nat.lt_succ_self i)
  induction p generalizing o with
  | @leaf X a hR =>
    obtain ⟨k,hk,h1,h2⟩ := h
    refine ⟨X,.hole,.leaf hR,k,rfl,hk,h1,h2,?_⟩
    intro k' _ h3 h4
    change o≤b k' at h3
    change b (k'+1)≤o+1 at h4
    change b (k+1)≤o+1 at h2
    have h5 := step k
    have h6 := step k'
    rcases lt_trichotomy k' k with h|h|h
    · have := next _ _ h; omega
    · exact h
    · have := next _ _ h; omega
  | @unit X Y hR p ih =>
    obtain ⟨V,c,q,k,h1,h2⟩ := ih o h
    exact ⟨V,.unit hR c,q,k,congrArg (Parse.unit hR) h1,h2⟩
  | @fork X Y Z hR p q ihp ihq =>
    by_cases hp : ∃ k<K, o≤b k ∧ b (k+1)≤o+p.yield.length
    · obtain ⟨V,c,t,k,h1,h2⟩ := ihp o hp
      exact ⟨V,.left hR c q,t,k,congrArg (fun p => Parse.fork hR p q) h1,h2⟩
    by_cases hq : ∃ k<K, o+p.yield.length≤b k ∧ b (k+1)≤o+p.yield.length+q.yield.length
    · obtain ⟨V,c,t,k,h1,h2⟩ := ihq (o+p.yield.length) hq
      refine ⟨V,.right hR p c,t,k,congrArg (fun q => Parse.fork hR p q) h1,?_⟩
      have he : o+(p.yield++c.prefixWord).length=o+p.yield.length+c.prefixWord.length := by
        rw [List.length_append,Nat.add_assoc]
      change k<K ∧ o+(p.yield++c.prefixWord).length≤b k ∧ _
      rw [show (ParseContext.right hR p c).prefixWord=p.yield++c.prefixWord from rfl,he]
      exact h2
    · obtain ⟨k,hk,h1,h2⟩ := h
      refine ⟨X,.hole,.fork hR p q,k,rfl,hk,h1,h2,?_⟩
      intro k' hk' h3 h4
      change o≤b k' at h3
      change b (k'+1)≤o+(p.yield++q.yield).length at h4
      change b (k+1)≤o+(p.yield++q.yield).length at h2
      rw [List.length_append] at h2 h4
      have a1 : o+p.yield.length<b (k+1) := by
        by_contra hh; exact hp ⟨k,hk,h1,by omega⟩
      have a2 : o+p.yield.length<b (k'+1) := by
        by_contra hh; exact hp ⟨k',hk',h3,by omega⟩
      have a3 : b k<o+p.yield.length := by
        by_contra hh; exact hq ⟨k,hk,by omega,by omega⟩
      have a4 : b k'<o+p.yield.length := by
        by_contra hh; exact hq ⟨k',hk',by omega,by omega⟩
      rcases lt_trichotomy k' k with h|h|h
      · have := next _ _ h; omega
      · exact h
      · have := next _ _ h; omega

open P13.Crossing in
/-- The word with the four labels x 0,...,x 3, seen from one label. -/
def pathLayout (pre post : List A) (x : Fin 4 → List A) (side : Fin 4) : Layout A :=
  match side with
  | 0 => ⟨[],pre,x 0,x 1,x 2++x 3++post⟩
  | 1 => ⟨pre,x 0,x 1,x 2,x 3++post⟩
  | 2 => ⟨pre++x 0,x 1,x 2,x 3,post⟩
  | 3 => ⟨pre++x 0++x 1,x 2,x 3,post,[]⟩

def pathWord (pre post : List A) (x : Fin 4 → List A) : List A :=
  pre++x 0++x 1++x 2++x 3++post

theorem pathLayout_word (pre post : List A) (x : Fin 4 → List A) (side : Fin 4) :
    (pathLayout pre post x side).word=pathWord pre post x := by
  fin_cases side <;> simp [pathLayout,Crossing.Layout.word,pathWord,List.append_assoc]

theorem path_has_cut (pre post : List A) (x : Fin 4 → List A) {Λ : ℕ} (hx : ∀ i, x i≠[])
    (good : FreeMonoid.ofList (pathWord pre post x)∈G.lang) (short : (pathWord pre post x).length≤Λ) :
    ∃ side : Fin 4, Nonempty (Crossing.Cut G (pathLayout pre post x side) Λ) := by
  obtain ⟨root,hRoot,p,hw⟩ := good
  have he : p.yield=pathWord pre post x := congrArg FreeMonoid.toList hw
  have p0 : 0<(x 0).length := List.length_pos_iff.mpr (hx 0)
  have p1 : 0<(x 1).length := List.length_pos_iff.mpr (hx 1)
  have p2 : 0<(x 2).length := List.length_pos_iff.mpr (hx 2)
  have p3 : 0<(x 3).length := List.length_pos_iff.mpr (hx 3)
  let b : ℕ → ℕ
    | 0 => pre.length
    | 1 => pre.length+(x 0).length
    | 2 => pre.length+(x 0).length+(x 1).length
    | 3 => pre.length+(x 0).length+(x 1).length+(x 2).length
    | n+4 => pre.length+(x 0).length+(x 1).length+(x 2).length+(x 3).length+n
  have hb : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro n
    match n with
    | 0 => change pre.length<_+_; omega
    | 1 => change pre.length+(x 0).length<_+_; omega
    | 2 => change pre.length+(x 0).length+(x 1).length<_+_; omega
    | 3 => change pre.length+(x 0).length+(x 1).length+(x 2).length<_+_+0; omega
    | n+4 => change _+n<_+(n+1); omega
  have hlen : p.yield.length=pre.length+(x 0).length+(x 1).length+(x 2).length+(x 3).length+post.length := by
    rw [he]; simp only [pathWord,List.length_append]
  obtain ⟨Y,c,q,k,hplug,hk,h1,h2,h3⟩ := lowest_label hb 4 p 0 ⟨0,by omega,Nat.zero_le _,by
    change pre.length+(x 0).length≤_; omega⟩
  have hy : p.yield=c.prefixWord++q.yield++c.suffixWord := by rw [←hplug,c.plug_yield]
  have hend : c.prefixWord.length+q.yield.length≤p.yield.length := by
    rw [hy]; simp only [List.length_append]; omega
  rw [Nat.zero_add] at h1 h2 h3
  have b0 : b 0=pre.length := rfl
  have b1 : b 1=pre.length+(x 0).length := rfl
  have b2 : b 2=pre.length+(x 0).length+(x 1).length := rfl
  have b3 : b 3=pre.length+(x 0).length+(x 1).length+(x 2).length := rfl
  have b4 : b 4=pre.length+(x 0).length+(x 1).length+(x 2).length+(x 3).length := rfl
  have t0 := h3 0 (by omega)
  have t1 := h3 1 (by omega)
  have t2 := h3 2 (by omega)
  have t3 := h3 3 (by omega)
  norm_num only at t0 t1 t2 t3
  have cutFor (side : Fin 4) :
      let L := pathLayout pre post x side
      L.before.length≤c.prefixWord.length → c.prefixWord.length≤L.before.length+L.left.length →
      L.before.length+L.left.length+L.inside.length≤c.prefixWord.length+q.yield.length →
      c.prefixWord.length+q.yield.length≤L.before.length+L.left.length+L.inside.length+L.right.length →
      Nonempty (Crossing.Cut G L Λ) := by
    intro L a1 a2 a3 a4
    apply Crossing.cut_from_bounds L hRoot q c _ _ a1 a2 a3 a4
    · exact hy.symm.trans (he.trans (pathLayout_word pre post x side).symm)
    · exact (pathLayout_word pre post x side).symm ▸ short
  have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hk' with rfl|rfl|rfl|rfl <;> simp only [Nat.reduceAdd] at h2
  · refine ⟨0,cutFor 0 ?_ ?_ ?_ ?_⟩ <;>
      simp only [pathLayout,List.length_nil,Nat.zero_add,Nat.zero_le] at * <;> omega
  · refine ⟨1,cutFor 1 ?_ ?_ ?_ ?_⟩ <;>
      simp only [pathLayout] at * <;> omega
  · refine ⟨2,cutFor 2 ?_ ?_ ?_ ?_⟩ <;>
      simp only [pathLayout,List.length_append] at * <;> omega
  · refine ⟨3,cutFor 3 ?_ ?_ ?_ ?_⟩ <;>
      simp only [pathLayout,List.length_append] at * <;> omega

/-- Equal records allow the exchange of exactly one label. -/
theorem path_exchange (pre post : List A) (x y : Fin 4 → List A) {Λ : ℕ} (side : Fin 4)
    (a : Crossing.Cut G (pathLayout pre post x side) Λ) (b : Crossing.Cut G (pathLayout pre post y side) Λ)
    (h1 : a.label=b.label) (h2 : a.leftOffset=b.leftOffset) (h3 : a.rightOffset=b.rightOffset)
    (hxy : ∀ j : Fin 4, (j.val+1=side.val ∨ j.val=side.val+1) → x j=y j) :
    FreeMonoid.ofList (pathWord pre post (Function.update x side (y side)))∈G.lang := by
  fin_cases side
  · have h := a.graft b h1 h2 h3 rfl (hxy 1 (by decide))
    simpa [pathLayout,pathWord,Function.update,List.append_assoc] using h
  · have h := a.graft b h1 h2 h3 (hxy 0 (by decide)) (hxy 2 (by decide))
    simpa [pathLayout,pathWord,Function.update,List.append_assoc] using h
  · have h := a.graft b h1 h2 h3 (hxy 1 (by decide)) (hxy 3 (by decide))
    simpa [pathLayout,pathWord,Function.update,List.append_assoc] using h
  · have h := a.graft b h1 h2 h3 (hxy 2 (by decide)) rfl
    simpa [pathLayout,pathWord,Function.update,List.append_assoc] using h

/-- Labels compose from the left. -/
theorem label_append {L : Set (Word A)} {z a x y : Word A} {c d : ℕ}
    (hx : WordDist L (z*x) (a^c*z)) (hy : WordDist L (z*y) (a^d*z)) :
    WordDist L (z*(x*y)) (a^(c+d)*z) := by
  have h1 := hx.append_right y
  have h2 := hy.append_left (a^c)
  have h3 : a^c*z*y=a^c*(z*y) := mul_assoc _ _ _
  rw [h3,mul_assoc] at h1
  have h4 := h1.trans h2
  rwa [←mul_assoc (a^c),←pow_add] at h4

end P13.OneHole
