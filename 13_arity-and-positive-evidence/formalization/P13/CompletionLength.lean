import P13.MCFGOriginFrame

/-! Charge each written letter once. The sets of marked descendants
of distinct children are disjoint, regardless of how their component
yields interleave in the word. -/
namespace P13.MCFG

variable {A N : Type*} {G : Grammar A N}

namespace TreeFrame

theorem comp_address {X Y Z : N} (F : TreeFrame G X Y) (E : TreeFrame G Y Z) :
    (F.comp E).address = F.address ++ E.address := by
  induction F with
  | hole => rfl
  | node r hr ks i inner ih =>
    change i.val :: (inner.comp E).address = i.val :: (inner.address ++ E.address)
    rw [ih]

theorem height_le_plug {X Y : N} (F : TreeFrame G X Y) (u : Tree G Y) :
    u.height ≤ (F.plug u).height := by
  induction F with
  | hole => exact le_rfl
  | node r hr ks j inner ih =>
    let cs := Function.update ks j (inner.plug u)
    have h := Tree.child_height_lt r hr cs j
    have hc : cs j = inner.plug u := Function.update_self j _ _
    rw [hc] at h
    exact (ih u).trans h.le

def intoChild {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (ks : ∀ j, Tree G (r.child j)) (j : Fin r.rank) : TreeFrame G X (r.child j) :=
  .node r hr ks j (.hole _)

@[simp] theorem intoChild_address {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (ks : ∀ j, Tree G (r.child j)) (j : Fin r.rank) :
    (intoChild r hr ks j).address = [j.val] := rfl

@[simp] theorem intoChild_plug {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (ks : ∀ j, Tree G (r.child j)) (j : Fin r.rank) :
    (intoChild r hr ks j).plug (ks j)=Tree.node r hr ks := by
  change Tree.node r hr (Function.update ks j (ks j))=Tree.node r hr ks
  rw [Function.update_eq_self]

end TreeFrame

def markedBelow (marks : Finset (List ℕ)) (p : List ℕ) : Finset (List ℕ) :=
  marks.filter (fun a => p <+: a)

private theorem children_disjoint (marks : Finset (List ℕ)) (p : List ℕ) (r : ℕ) :
    ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => markedBelow marks (p++[i.val])) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro a hi hj
  obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hj).2
  have ht : p ++ (i.val::u)=p ++ (j.val::v) := by
    simpa only [List.append_assoc,List.singleton_append] using hu.trans hv.symm
  have he := List.append_cancel_left ht
  exact hij (Fin.ext (List.cons.inj he).1)

/-- A marked parent uses one position that is unavailable to all
child charges. The children cannot share any other marked position. -/
theorem markedBelow_children (marks : Finset (List ℕ)) (p : List ℕ)
    (r : ℕ) (hp : p∈marks) :
    1 + (∑ j : Fin r, (markedBelow marks (p++[j.val])).card) ≤
      (markedBelow marks p).card := by
  classical
  have hsub : (Finset.univ.biUnion (fun j : Fin r => markedBelow marks (p++[j.val]))) ⊆
      (markedBelow marks p).erase p := by
    intro a ha
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hm,hpre⟩ := Finset.mem_filter.mp hj
    obtain ⟨u,hu⟩ := hpre
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_filter.mpr ⟨hm,⟨j.val::u,?_⟩⟩⟩
    · intro he
      have hl := congrArg List.length (hu.trans he)
      simp only [List.length_append,List.length_singleton] at hl
      omega
    · simpa only [List.append_assoc,List.singleton_append] using hu
  have hcard := Finset.card_le_card hsub
  have hm : p∈markedBelow marks p := Finset.mem_filter.mpr ⟨hp,List.prefix_rfl⟩
  rw [Finset.card_biUnion (children_disjoint marks p r),Finset.card_erase_of_mem hm] at hcard
  have hpos := Finset.card_pos.mpr ⟨p,hm⟩
  omega

/-- Induct on the actual subtree, keeping its full original outer
frame. A marked node pays for its own letters and at most R
unmarked children. Marked children use disjoint remaining charges. -/
theorem Tree.weight_by_marks {start X : N} (whole : Tree G start) (u : Tree G X)
    (F : TreeFrame G start X) (same : F.plug u=whole)
    (marks : Finset (List ℕ)) (marked : F.address∈marks) (T R U : ℕ)
    (hlocal : ∀ Y (r : Shape A N G.fan Y), r∈G.rules Y →
      letters (List.ofFn r.template.body).flatten≤T ∧ r.rank≤R)
    (hout : ∀ Y (v : Tree G Y) (E : TreeFrame G start Y),
      E.plug v=whole → E.address∉marks → v.weight≤U) :
    u.weight≤(markedBelow marks F.address).card*(T+R*U) := by
  induction u with
  | @node Y r hr kids ih =>
    let E (j : Fin r.rank) := F.comp (TreeFrame.intoChild r hr kids j)
    have hs (j : Fin r.rank) : (E j).plug (kids j)=whole := by
      rw [show E j = F.comp (TreeFrame.intoChild r hr kids j) from rfl,TreeFrame.plug_comp,TreeFrame.intoChild_plug,same]
    have ha (j : Fin r.rank) : (E j).address=F.address++[j.val] := by
      simp [E,TreeFrame.comp_address]
    let K := T+R*U
    have hchild (j : Fin r.rank) : (kids j).weight ≤
        (markedBelow marks (F.address++[j.val])).card*K+U := by
      by_cases hj : (E j).address∈marks
      · have hj' := ih j (E j) (hs j) hj
        rw [ha] at hj'
        exact hj'.trans (Nat.le_add_right _ _)
      · exact (hout _ _ _ (hs j) hj).trans (Nat.le_add_left _ _)
    have hcount := markedBelow_children marks F.address r.rank marked
    have hTK : T+r.rank*U≤K := Nat.add_le_add_left
      (Nat.mul_le_mul_right U (hlocal _ r hr).2) _
    change TupleContext.totalLength (Tree.node r hr kids).eval ≤ _
    rw [Tree.node_weight,List.sum_ofFn]
    calc
      _ ≤ T + (∑ j : Fin r.rank, ((markedBelow marks (F.address++[j.val])).card*K+U)) :=
        Nat.add_le_add (hlocal _ r hr).1 (Finset.sum_le_sum fun j _ => hchild j)
      _ = (T+r.rank*U)+(∑ j : Fin r.rank,(markedBelow marks (F.address++[j.val])).card)*K := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul]
        simp [Nat.nsmul_eq_mul,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc]
      _ ≤ (markedBelow marks F.address).card*K := by
        calc
          _ ≤ K+(∑ j : Fin r.rank,(markedBelow marks (F.address++[j.val])).card)*K :=
            Nat.add_le_add_right hTK _
          _ = (1+(∑ j : Fin r.rank,(markedBelow marks (F.address++[j.val])).card))*K := by
            rw [Nat.add_mul,Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right K hcount

end P13.MCFG


namespace P13.Completion

open P11.FixedTyping P13.MCFG P13.MCFG.TreeFrame P13.TupleContext

variable {A S V N : Type*} [Semigroup S] [Semigroup V] {G : Grammar A N}
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq V] [Fintype V]

/-- One common record-space bound for every fan-out at most f. -/
noncomputable def completionRecords (A S V : Type*) [Fintype A] [Fintype S] [Fintype V]
    (GHeight thick D f : ℕ) : ℕ :=
  let M := GHeight*thick
  let c := blockLength A (S×V)
  let k := Fintype.card A^c
  (Nat.card (Collect.Skeleton A c k)*(M+3*D*(M+f)+1)^k)^f

omit [Semigroup S] [Semigroup V] [DecidableEq A] [DecidableEq S] [DecidableEq V] in
theorem completionRecords_mono (H thick D : ℕ) :
    Monotone (completionRecords A S V H thick D) := by
  intro d f hd
  let M := H*thick
  let c := blockLength A (S×V)
  let k := Fintype.card A^c
  let b (n : ℕ) := Nat.card (Collect.Skeleton A c k)*(M+3*D*(M+n)+1)^k
  change b d ^ d ≤ b f ^ f
  have hbase : b d ≤ b f := by
    unfold b
    gcongr
  let e : ShortWord A c := ⟨1, by simp⟩
  letI : Nonempty (Collect.Skeleton A c k) := ⟨⟨fun _ => (e,e,e),e⟩⟩
  have hc : 0 < Nat.card (Collect.Skeleton A c k) := Nat.card_pos
  have hp : 0 < b f := Nat.mul_pos hc (pow_pos (by omega) _)
  exact (Nat.pow_le_pow_left hbase d).trans (Nat.pow_le_pow_right hp hd)

omit [DecidableEq A] [Fintype A] in
private theorem weight_start {start : N} (tree : Tree G start) (h : G.fan start=1) :
    tree.weight=(tree.eval (Fin.cast h.symm 0)).val.length := by
  change (List.ofFn fun i => (tree.eval i).val.length).sum=_
  rw [List.sum_ofFn]
  have same (q : Fin (G.fan start)) : q=Fin.cast h.symm 0 := by
    apply Fin.ext
    have hn : q.val<1 := q.isLt.trans_le h.le
    change q.val=0
    omega
  have he := Finset.sum_congr rfl (fun q (_ : q∈Finset.univ) =>
    congrArg (fun j => (tree.eval j).val.length) (same q))
  have hc : Fintype.card (Fin (G.fan start))=1 := (Fintype.card_fin _).trans h
  rw [Finset.sum_const,Finset.card_univ,hc,one_nsmul] at he
  exact he

/-- Equation (B): bound the length of the complete shortest accepted
word, not only the length inside a single unmarked subtree. -/
theorem completion_length_bound {start : N} (tree : Tree G start)
    (h : G.fan start=1) (plan : ShortPlan G) (ps : List (MarkedSegment A V))
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* V) (D H thick f R upper : ℕ)
    (hHeight : tree.height≤H) (hT : ThicknessLE G start thick)
    (hRank : ∀ X (r : Shape A N G.fan X), r∈G.rules X → r.rank≤R)
    (hFan : ∀ X, G.fan X≤f) (hTwo : 2≤upper) (hUpper : f≤upper)
    (hSub : SubUpTo s (G.positiveLanguage start h) upper)
    (hMin : Shortest t (G.positiveLanguage start h) (ps.map MarkedSegment.atom) (markedWord ps))
    (hOK : ∀ z∈ps, z.OK s t D)
    (hWord : (tree.eval (Fin.cast h.symm 0)).val=markedWord ps) :
    (markedWord ps).length ≤ totalMarks ps * H * thick *
      (1+R*completionRecords A S V H thick D f) := by
  let i := Fin.cast h.symm (0 : Fin 1)
  let marks := markedTreeNodes tree i ps
  let C := completionRecords A S V H thick D f
  have hOutside (X : N) (u : Tree G X) (F : TreeFrame G start X)
      (same : F.plug u=tree) (outside : F.address∉marks) : u.weight≤C*thick := by
    have hu : u.height≤H := (F.height_le_plug u).trans (by rw [same]; exact hHeight)
    have hm : F.address∉markedTreeNodes (F.plug u) i ps := by rw [same]; exact outside
    have hw := outside_marked_bound F h plan ps s t D H thick upper hu hT hTwo
      ((hFan X).trans hUpper) hSub hMin hOK (by rw [same]; exact hWord) hm
    change u.weight≤completionRecords A S V H thick D (G.fan X)*thick at hw
    exact hw.trans (Nat.mul_le_mul_right thick (completionRecords_mono H thick D (hFan X)))
  have hLocal (X : N) (r : Shape A N G.fan X) (legal : r∈G.rules X) :
      letters (List.ofFn r.template.body).flatten≤thick ∧ r.rank≤R := by
    obtain ⟨p,hUse,hBound⟩ := hT X r legal
    have hl : plan.ruleWeight r≤thick := (hUse.local_weight_le plan).trans hBound
    exact ⟨(Nat.le_add_right _ _).trans hl,hRank X r legal⟩
  have hRoot : []∈marks := markedTreeNodes_root tree i ps hWord.symm
  have hW := tree.weight_by_marks tree (.hole start) rfl marks hRoot thick R (C*thick) hLocal hOutside
  have hCard : marks.card≤totalMarks ps*H := markedTreeNodes_bounded tree i ps le_rfl hHeight
  have hAll : markedBelow marks []=marks := by
    ext p
    simp [markedBelow,List.nil_prefix]
  change tree.weight≤(markedBelow marks []).card*(thick+R*(C*thick)) at hW
  rw [hAll] at hW
  calc
    _ = tree.weight := by rw [←hWord,weight_start tree h]
    _ ≤ _ := hW
    _ ≤ (totalMarks ps*H)*(thick+R*(C*thick)) :=
      Nat.mul_le_mul_right _ hCard
    _ = _ := by
      have hf : thick+R*(C*thick)=thick*(1+R*C) := by
        rw [Nat.mul_add,Nat.mul_one]
        congr 1
        ac_rfl
      change _ = totalMarks ps*H*thick*(1+R*C)
      simp only [hf,Nat.mul_assoc]

end P13.Completion
