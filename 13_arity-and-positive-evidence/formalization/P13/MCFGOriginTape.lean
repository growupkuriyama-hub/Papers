import P13.CompletionUnmarkedBound

/-! Attribute each original output letter to the production that
wrote it. Origins are child-index paths in the actual derivation
tree, not nonterminal names or inferred substring occurrences. -/
namespace P13.MCFG
open P11.FixedTyping
variable {A N : Type*} {G : Grammar A N}

abbrev OriginLetter (A : Type*) := A × List ℕ

private def originRow {r : ℕ} {ar : Fin r → ℕ} (root : List ℕ)
    (kids : ∀ i, Fin (ar i) → List (OriginLetter A)) (xs : List (Symbol A ar)) :
    List (OriginLetter A) :=
  xs.flatMap fun z => match z with
    | .inl a => [(a,root)]
    | .inr i => kids i.1 i.2

def Tree.originTape : {X : N} → Tree G X → List ℕ → Fin (G.fan X) → List (OriginLetter A)
  | _, .node r _ kids, root, i =>
    originRow root (fun j k => (kids j).originTape (root++[j.val]) k) (r.template.body i)

/-- Unfold the provenance tape at one actual production. -/
theorem Tree.originTape_node_eq {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (ks : ∀ j, Tree G (r.child j)) (base : List ℕ) (i : Fin (G.fan X)) :
    (Tree.node r hr ks).originTape base i=(r.template.body i).flatMap (fun z => match z with
      | .inl c => [(c,base)]
      | .inr v => (ks v.1).originTape (base++[v.1.val]) v.2) := by
  rw [Tree.originTape,originRow]
  congr 1
  funext z
  cases z <;> rfl

private theorem originRow_erases {r : ℕ} {ar : Fin r → ℕ} (root : List ℕ)
    (src : ∀ i, Fin (ar i) → List (OriginLetter A))
    (ys : (i : Fin r) → Tuple A (ar i))
    (ok : ∀ i j, (src i j).map Prod.fst=(ys i j).val.toList)
    (xs : List (Symbol A ar)) :
    (originRow root src xs).map Prod.fst=(spell ys xs).toList := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [spell_cons,FreeMonoid.toList_mul]
    cases z with
    | inl c =>
      change c::(originRow root src zs).map Prod.fst=c::(spell ys zs).toList
      rw [ih]
    | inr i =>
      change ((src i.1 i.2++originRow root src zs).map Prod.fst)=
        (ys i.1 i.2).val.toList++(spell ys zs).toList
      rw [List.map_append,ok,ih]

theorem Tree.originTape_erases {X : N} (tree : Tree G X) (root : List ℕ) (i : Fin (G.fan X)) :
    (tree.originTape root i).map Prod.fst=(tree.eval i).val.toList := by
  induction tree generalizing root with
  | node r hr kids ih =>
    exact originRow_erases root _ (fun j => (kids j).eval)
      (fun j k => ih j (root++[j.val]) k) (r.template.body i)

inductive Tree.ValidAddress : {X : N} → Tree G X → List ℕ → Prop
  | root {X : N} (t : Tree G X) : ValidAddress t []
  | child {X : N} {r : Shape A N G.fan X} {hr : r∈G.rules X}
      {ks : (i : Fin r.rank) → Tree G (r.child i)} (i : Fin r.rank) {p : List ℕ} :
    ValidAddress (ks i) p → ValidAddress (.node r hr ks) (i.val::p)

theorem Tree.ValidAddress.depth {X : N} {tree : Tree G X} {p : List ℕ}
    (adr : tree.ValidAddress p) : p.length<tree.height := by
  induction adr with
  | root t => exact t.height_positive
  | @child X r hr kids j p h ih =>
    simp only [List.length_cons]
    have ht := Tree.child_height_lt r hr kids j
    omega

theorem Tree.originTape_address {X : N} (tree : Tree G X) (root : List ℕ)
    (i : Fin (G.fan X)) {a : OriginLetter A} (hm : a∈tree.originTape root i) :
    ∃ path, a.2=root++path ∧ tree.ValidAddress path := by
  induction tree generalizing root with
  | node r hr kids ih =>
    change a∈originRow root (fun j k => (kids j).originTape (root++[j.val]) k) (r.template.body i) at hm
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hm
    cases z with
    | inl c =>
      rcases List.mem_singleton.mp hz with rfl
      exact ⟨[],by simp,.root _⟩
    | inr j =>
      obtain ⟨p,hp,hAdr⟩ := ih j.1 (root++[j.1.val]) j.2 hz
      exact ⟨j.1.val::p,by rw [hp,List.append_assoc]; rfl,.child j.1 hAdr⟩

/-- All ancestors in a referenced letter's chain are genuine
positions of the same derivation tree. -/
theorem Tree.ValidAddress.take {X : N} {tree : Tree G X} {p : List ℕ}
    (adr : tree.ValidAddress p) (n : ℕ) : tree.ValidAddress (p.take n) := by
  induction adr generalizing n with
  | root t => simpa only [List.take_nil] using (Tree.ValidAddress.root t)
  | child j h ih =>
    cases n with
    | zero => exact .root _
    | succ n => exact .child j (ih n)


def prefixAddresses (path : List ℕ) : Finset (List ℕ) :=
  (Finset.range (path.length+1)).image (fun k => path.take k)

theorem prefixAddresses_card (path : List ℕ) :
    (prefixAddresses path).card≤path.length+1 :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

def ancestorsAt (row : List (OriginLetter A)) (j : ℕ) : Finset (List ℕ) :=
  match row[j]? with
  | none => ∅
  | some v => prefixAddresses v.2

def markedAddresses (row : List (OriginLetter A)) (marks : Finset ℕ) : Finset (List ℕ) :=
  marks.biUnion (ancestorsAt row)

/-- Marked ancestors are the union of the genuine origin paths of
marked letter positions. Multiple marked letters writing at one node
do not inflate the number of marked nodes. -/
theorem Tree.markedAddresses_card {X : N} (tree : Tree G X) (i : Fin (G.fan X))
    (marks : Finset ℕ) :
    (markedAddresses (tree.originTape [] i) marks).card≤marks.card*tree.height := by
  apply Finset.card_biUnion_le_card_mul
  intro j _
  unfold ancestorsAt
  split
  · simp
  · rename_i v hv
    obtain ⟨p,hp,haddr⟩ := tree.originTape_address [] i (List.mem_of_getElem? hv)
    rw [hp,List.nil_append]
    exact (prefixAddresses_card _).trans haddr.depth

theorem Tree.markedAddresses_valid {X : N} (tree : Tree G X) (i : Fin (G.fan X))
    (marks : Finset ℕ) {p : List ℕ} (hp : p∈markedAddresses (tree.originTape [] i) marks) :
    tree.ValidAddress p := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
  unfold ancestorsAt at hj
  split at hj
  · simp at hj
  · rename_i v hv
    obtain ⟨q,hq,hvalid⟩ := tree.originTape_address [] i (List.mem_of_getElem? hv)
    rw [hq,List.nil_append] at hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
    exact hvalid.take k

theorem root_marked_of_looked_up {row : List (OriginLetter A)} {marks : Finset ℕ}
    {j : ℕ} {o : OriginLetter A} (hj : j∈marks) (he : row[j]?=some o) :
    []∈markedAddresses row marks := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j,hj,?_⟩
  rw [ancestorsAt,he]
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩

end P13.MCFG

namespace P13.Completion
open P11.FixedTyping P13.MCFG

variable {A T N : Type*} {G : Grammar A N}

theorem ProtectedAt.in_word {ps : List (Flagged A)} {k : ℕ} (hp : ProtectedAt ps k) :
    k<width ps := by
  induction ps generalizing k with
  | nil => exact hp.elim
  | cons p ps ih =>
    change k<p.2.length+width ps
    rcases hp with ⟨_,h⟩ | ⟨hm,hn⟩
    · omega
    · have hh := ih hn
      omega

def markedTreeNodes {X : N} (tree : Tree G X) (i : Fin (G.fan X))
    (ps : List (MarkedSegment A T)) : Finset (List ℕ) :=
  markedAddresses (tree.originTape [] i) (markSet (ps.flatMap MarkedSegment.pieces))

theorem markedTreeNodes_bounded {X : N} (tree : Tree G X) (i : Fin (G.fan X))
    (ps : List (MarkedSegment A T)) {M H : ℕ}
    (hm : totalMarks ps≤M) (hh : tree.height≤H) :
    (markedTreeNodes tree i ps).card≤M*H := by
  unfold markedTreeNodes
  refine (tree.markedAddresses_card i _).trans (Nat.mul_le_mul ?_ hh)
  rwa [markSet_card,expand_marked_count]

theorem markedTreeNodes_root {X : N} (tree : Tree G X) (i : Fin (G.fan X))
    (ps : List (MarkedSegment A T)) (word : markedWord ps=(tree.eval i).val) :
    []∈markedTreeNodes tree i ps := by
  let xs := ps.flatMap MarkedSegment.pieces
  have hw : width xs=(tree.originTape [] i).length := by
    have he := congrArg List.length (tree.originTape_erases [] i)
    rw [List.length_map] at he
    rw [width_word,show expandedWord xs=markedWord ps from expand_marked_word ps,word]
    exact he.symm
  have pos : 0<(tree.originTape [] i).length := by
    have hlen := congrArg List.length (tree.originTape_erases [] i)
    rw [List.length_map] at hlen
    exact hlen ▸ Nat.pos_of_ne_zero (fun h => (tree.eval i).property (FreeMonoid.length_eq_zero.mp h))
  apply root_marked_of_looked_up (j:=0) (o:=(tree.originTape [] i)[0]'pos)
  · exact mem_markSet.mpr ((expanded_guarded ps).first (hw.symm ▸ pos))
  · exact List.getElem?_eq_getElem pos

end P13.Completion
