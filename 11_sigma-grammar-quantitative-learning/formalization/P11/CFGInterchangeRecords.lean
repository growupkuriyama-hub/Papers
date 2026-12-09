import P11.CFGInterchangeRigidity
import P11.InterchangeRecordCount
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace P11.FixedTyping.Interchange.Literal.GrammarCut

open FreeMonoid P11.FixedTyping.BinaryCFG

variable {M : ℕ} {N A : Type*} [Fintype N] [DecidableEq N] {G : BinaryCFG N A}
variable {n b P d exterior : ℕ} {a ω : FreeMonoid A}
variable (code : Fin M → CodePiece (FreeMonoid A))
variable (w : CanonicalWindow G.lang a ω n b P d exterior)
variable (fixed : List (CodePiece (FreeMonoid A)))

/-- One record specifies the nonterminal, the two absolute positions,
and the optional pair of code identity and offset at each end. -/
abbrev Stamp (N : Type*) (M len limit : ℕ) :=
  N × Fin (len+1) × Fin (len+1) × Option (Fin M × Fin limit) × Option (Fin M × Fin limit)

private def boundedTag {limit : ℕ} (z : Option (Fin M × ℕ))
    (h : genuine (literalWord code) z) (hc : ∀ i, (literalWord code i).length ≤ limit) :
    Option (Fin M × Fin limit) := by
  cases z with
  | none => exact none
  | some ik =>
    rcases ik with ⟨i,k⟩
    exact some (i,⟨k,h.2.trans_le (hc i)⟩)

private theorem forget_boundedTag {limit : ℕ} (z : Option (Fin M × ℕ)) (h)
    (hc : ∀ i, (literalWord code i).length ≤ limit) :
    (boundedTag code z h hc).map (fun z => (z.1,z.2.val))=z := by
  cases z with
  | none => rfl
  | some ik => rcases ik with ⟨i,k⟩; rfl

abbrev wordLength (xs : List (Fin M)) :=
  (Left w).length+(render (literalWord code) xs).length+(Right w fixed).length

private structure Chosen (xs ys : List (Fin M)) where
  root : N
  label : N
  lo : ℕ
  hi : ℕ
  data : Witness (X:=root) code w fixed ys label lo hi
  initial : root ∈ G.initial
  small : hi ≤ wordLength code w fixed xs
  leftBalance : xs.length/4 ≤ data.cut.body.mid.length
  rightBalance : xs.length/4 ≤ xs.length-data.cut.body.mid.length

variable {code w fixed}

private def Chosen.stamp {xs ys : List (Fin M)} (c : Chosen code w fixed xs ys)
    {limit : ℕ} (hc : ∀ i, (literalWord code i).length ≤ limit) :
    Stamp N M (wordLength code w fixed xs) limit :=
  (c.label,⟨c.lo,by have ha := c.data.midLength; have hb := c.small; omega⟩,
    ⟨c.hi,by have hb := c.small; omega⟩,
    boundedTag code _ c.data.cut.body.left_strict hc,
    boundedTag code _ c.data.cut.body.right_strict hc)

set_option linter.unusedSectionVars false in
private theorem Chosen.same {xs ys zs : List (Fin M)} (c : Chosen code w fixed xs ys)
    (e : Chosen code w fixed xs zs) {limit : ℕ}
    (hc : ∀ i, (literalWord code i).length ≤ limit) (h : c.stamp hc = e.stamp hc) :
    c.label=e.label ∧ c.lo=e.lo ∧ c.hi=e.hi ∧
      c.data.cut.body.left=e.data.cut.body.left ∧ c.data.cut.body.right=e.data.cut.body.right := by
  refine ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1.val) h,
    congrArg (fun z => z.2.2.1.val) h,?_,?_⟩
  · have ht := congrArg (fun z => z.2.2.2.1.map (fun t => (t.1,t.2.val))) h
    change (boundedTag code _ _ hc).map _ = (boundedTag code _ _ hc).map _ at ht
    simpa only [forget_boundedTag] using ht
  · have ht := congrArg (fun z => z.2.2.2.2.map (fun t => (t.1,t.2.val))) h
    change (boundedTag code _ _ hc).map _ = (boundedTag code _ _ hc).map _ at ht
    simpa only [forget_boundedTag] using ht

omit [Fintype N] [DecidableEq N] in
private theorem exists_chosen {xs ys : List (Fin M)}
    (hperm : ys.Perm xs) (hn : 12 ≤ xs.length)
    (hpos : ∀ i ∈ xs, 0 < (literalWord code i).length)
    (hacc : ofList (Left w ++ render (literalWord code) ys ++ Right w fixed) ∈ G.lang) :
    Nonempty (Chosen code w fixed xs ys) := by
  obtain ⟨root,hi,p,hp⟩ := hacc
  have hy : p.yield = Left w ++ render (literalWord code) ys ++ Right w fixed :=
    ofList.injective hp
  obtain ⟨Y,u,v,c,ha,hb⟩ := exists_balanced (Left w) (Right w fixed) ys p hy
    (fun i hi => hpos i (hperm.mem_iff.mp hi)) (by rwa [hperm.length_eq])
  have hh := c.cut.rightBound
  rw [render_length_perm code hperm] at hh
  rw [hperm.length_eq] at ha hb
  exact ⟨⟨root,Y,u,v,c,hi,hh,ha,hb⟩⟩

private theorem inside_of_equal_stamp {xs ys zs : List (Fin M)} {limit : ℕ}
    (c : Chosen code w fixed xs ys) (e : Chosen code w fixed xs zs)
    (hc : ∀ i, (literalWord code i).length ≤ limit) (h : c.stamp hc = e.stamp hc)
    (hN : xs.Nodup) (hn : 12 ≤ xs.length) (hys : ys.Perm xs) (hzs : zs.Perm xs)
    (hcode : ∀ i ∈ xs, (code i).code = true)
    (hvalid : ∀ i ∈ xs, (code i).Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance)
    (hfixed : ∀ p ∈ fixed, p.Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance)
    (htotal : CodePiece.total (xs.map code++fixed) = w.value)
    (hsuper : CodeWeights.Superincreasing (xs.map (weight code)))
    (hcap : (xs.map (weight code)).sum ≤ w.value)
    (hsmall : ∀ p>0, WordDist G.lang a (a^(1+p)) →
      (∀ t, w.leastDistance≤t → d ∣ t →
        (w.leftWord*(a^(t-w.leastDistance)*(ω*a^(w.leastDistance-b)))*w.rightWord ∈ G.lang ↔
          Nat.lcm d p ∣ max w.value t - min w.value t)) →
        (xs.map (weight code)).sum<Nat.lcm d p) :
    c.data.cut.body.mid.Perm e.data.cut.body.mid := by
  obtain ⟨hY,hu,hv,hl,hr⟩ := c.same e hc h
  have hnonempty : e.data.cut.body.mid ≠ [] := by
    intro he
    have hb := e.leftBalance
    rw [he,List.length_nil] at hb
    omega
  cases c with
  | mk root label lo hi data ini small leftBalance rightBalance =>
    cases e with
    | mk root' label' lo' hi' data' ini' small' leftBalance' rightBalance' =>
      dsimp only at hY hu hv hl hr hnonempty ⊢
      subst label' lo' hi'
      exact inside_perm code w fixed data data' ini hN hys hzs hl hr hcode hvalid hfixed
        htotal hsuper hcap hsmall hnonempty

private theorem outside_perm {xs ys zs : List (Fin M)}
    (hys : ys.Perm xs) (hzs : zs.Perm xs)
    {l₁ m₁ r₁ l₂ m₂ r₂ : List (Fin M)}
    (ha : ys=l₁++m₁++r₁) (hb : zs=l₂++m₂++r₂)
    (hm : m₁.Perm m₂) :
    (l₁++r₁).Perm (l₂++r₂) := by
  have hmove (l m r : List (Fin M)) : (m++(l++r)).Perm (l++m++r) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right r
  have ht := hys.trans hzs.symm
  rw [ha,hb] at ht
  have hperm := (hmove l₁ m₁ r₁).trans (ht.trans (hmove l₂ m₂ r₂).symm)
  apply (List.perm_append_left_iff m₂).mp
  exact (hm.symm.append_right (l₁++r₁)).trans hperm

/-- Actual parses yield the exponential lower bound on the number of
records and the finite upper bound. This is the interchange inequality
before eliminating the auxiliary scale and literal-length parameters. -/
theorem interchange_bound (xs : List (Fin M)) (hN : xs.Nodup) (hn : 12 ≤ xs.length)
    {limit : ℕ} (hc : ∀ i, (literalWord code i).length ≤ limit)
    (hpos : ∀ i ∈ xs, 0 < (literalWord code i).length)
    (hcode : ∀ i ∈ xs, (code i).code = true)
    (hvalid : ∀ i ∈ xs, (code i).Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance)
    (hfixed : ∀ p ∈ fixed, p.Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance)
    (htotal : CodePiece.total (xs.map code++fixed) = w.value)
    (hsuper : CodeWeights.Superincreasing (xs.map (weight code)))
    (hcap : (xs.map (weight code)).sum ≤ w.value)
    (hsmall : ∀ p>0, WordDist G.lang a (a^(1+p)) →
      (∀ t, w.leastDistance≤t → d ∣ t →
        (w.leftWord*(a^(t-w.leastDistance)*(ω*a^(w.leastDistance-b)))*w.rightWord ∈ G.lang ↔
          Nat.lcm d p ∣ max w.value t - min w.value t)) →
        (xs.map (weight code)).sum<Nat.lcm d p) :
    2^(xs.length/4) ≤
      Fintype.card N*(wordLength code w fixed xs+1)^2*(M*limit+1)^2*(xs.length+1) := by
  classical
  have hacc (ys : List (Fin M)) (hy : ys.Perm xs) :
      ofList (Left w ++ render (literalWord code) ys ++ Right w fixed) ∈ G.lang := by
    have hv (z) (hz : z ∈ xs.map code++fixed) :
        z.Valid G.lang a (ω*a^(w.leastDistance-b)) d w.leastDistance := by
      simp only [List.mem_append,List.mem_map] at hz
      rcases hz with ⟨i,hi,rfl⟩ | hf
      · exact hvalid i hi
      · exact hfixed z hf
    have hhas : CodePiece.hasCode (xs.map code++fixed) = true := by
      have hh : xs ≠ [] := fun he => by simp [he] at hn
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs hh
      exact List.any_eq_true.mpr ⟨code i,List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩),hcode i hi⟩
    have ha := CodePiece.permutations_accepted w.commutes w.collapses w.divides_distance
      hv htotal hhas ((hy.map code).append_right fixed) w.accepted
    simpa only [Left,Right,ofList_append,ofList_toList,render_product,CodePiece.product,
      List.map_append,List.prod_append,mul_assoc] using ha
  let choose (ys : List (Fin M)) (hy : ys.Perm xs) : Chosen code w fixed xs ys :=
    (exists_chosen hy hn hpos (hacc ys hy)).some
  let stamp (ys : List (Fin M)) : Stamp N M (wordLength code w fixed xs) limit :=
    if hy : ys.Perm xs then (choose ys hy).stamp hc else (choose xs (List.Perm.refl _)).stamp hc
  have hc' := record_count xs hN stamp (xs.length/4) ?_
  · have hR : (xs.permutations.toFinset.image stamp).card ≤
        Fintype.card (Stamp N M (wordLength code w fixed xs) limit) := Finset.card_le_univ _
    refine (quarter_choose_exponential _).trans (hc'.trans (Nat.mul_le_mul_right _ ?_))
    refine hR.trans_eq ?_
    simp only [Stamp,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,pow_two]
    ac_rfl
  · intro rec hrec
    obtain ⟨ys,hy,he⟩ := Finset.mem_image.mp hrec
    have hys := List.mem_permutations.mp (List.mem_toFinset.mp hy)
    let c := choose ys hys
    let C := c.data.cut.body
    let pre := C.pre++piece C.left
    let post := piece C.right++C.post
    have hbody : ys=pre++C.mid++post := by simpa [pre,post,List.append_assoc] using C.decompose
    have hlen := congrArg List.length hbody
    simp only [List.length_append,hys.length_eq] at hlen
    have hr := c.rightBalance
    change xs.length/4 ≤ xs.length-C.mid.length at hr
    refine ⟨C.mid,pre++post,by simp only [List.length_append]; omega,c.leftBalance,?_ ,?_⟩
    · simp only [List.length_append]
      omega
    · intro zs hz hs
      have hzs := List.mem_permutations.mp (List.mem_toFinset.mp hz)
      let e := choose zs hzs
      let E := e.data.cut.body
      have h' : e.stamp hc=c.stamp hc := by
        dsimp only [stamp] at he hs
        rw [dif_pos hys] at he
        rw [dif_pos hzs] at hs
        exact hs.trans he.symm
      have hm := (inside_of_equal_stamp c e hc h'.symm hN hn hys hzs hcode hvalid hfixed
        htotal hsuper hcap hsmall).symm
      let ep := E.pre++piece E.left
      let eq := piece E.right++E.post
      have hE : zs=ep++E.mid++eq := by simpa [ep,eq,List.append_assoc] using E.decompose
      exact ⟨ep,E.mid,eq,hE,hm,outside_perm hzs hys hE hbody hm⟩

end P11.FixedTyping.Interchange.Literal.GrammarCut
