import P13.MCFGOriginTape

/-! A distinguished subtree frame transports the same component
tape and the true provenance of its surrounding letters. -/
namespace P13.MCFG.TreeFrame
open P11.FixedTyping P13.Completion
variable {A N : Type*} {G : Grammar A N}

def address : {X Y : N} → TreeFrame G X Y → List ℕ
  | _,_,.hole _ => []
  | _,_,.node _ _ _ j inner => j.val::inner.address

abbrev OriginToken (A : Type*) (d : ℕ) := Sum (OriginLetter A) (Fin d)
def OriginToken.erase {d : ℕ} : OriginToken A d → Token A d
  | .inl a => .letter a.1
  | .inr j => .hole j

private def taggedRow {rank : ℕ} {arity : Fin rank → ℕ} {d : ℕ}
    (base : List ℕ) (vs : ∀ j, Fin (arity j) → List (OriginToken A d))
    (row : List (Symbol A arity)) : List (OriginToken A d) :=
  row.flatMap fun z => match z with
    | .inl c => [.inl (c,base)]
    | .inr v => vs v.1 v.2

def taggedTape : {X Y : N} → TreeFrame G X Y → List ℕ →
    Fin (G.fan X) → List (OriginToken A (G.fan Y))
  | _,_,.hole _,_,i => [.inr i]
  | _,_,.node r _ kids j inner,base,i =>
    taggedRow base (Function.update (fun q k => ((kids q).originTape (base++[q.val]) k).map Sum.inl)
      j (inner.taggedTape (base++[j.val]))) (r.template.body i)

def OriginToken.spell {d : ℕ} (ys : Fin d → List (OriginLetter A)) :
    OriginToken A d → List (OriginLetter A)
  | .inl a => [a]
  | .inr j => ys j

private theorem taggedRow_erase {rank : ℕ} {arity : Fin rank → ℕ} {d : ℕ}
    (base : List ℕ) (vs : ∀ j, Fin (arity j) → List (OriginToken A d))
    (vs' : ∀ j, Fin (arity j) → List (Token A d))
    (ok : ∀ j k, (vs j k).map OriginToken.erase=vs' j k)
    (row : List (Symbol A arity)) :
    (taggedRow base vs row).map OriginToken.erase=
      row.flatMap (fun z => match z with | .inl c => [.letter c] | .inr v => vs' v.1 v.2) := by
  induction row with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | inl a => exact congrArg (Token.letter a::·) ih
    | inr v =>
      change ((vs v.1 v.2 ++ taggedRow base vs zs).map OriginToken.erase)=_
      rw [List.map_append,ok,ih]
      rfl

private theorem erase_frozen {d : ℕ} (ls : List (OriginLetter A)) :
    (ls.map (Sum.inl : OriginLetter A → OriginToken A d)).map OriginToken.erase=
      (ls.map Prod.fst).map Token.letter := by
  simp only [List.map_map]
  rfl

theorem taggedTape_erases {X Y : N} (F : TreeFrame G X Y) (base : List ℕ) (i : Fin (G.fan X)) :
    (F.taggedTape base i).map OriginToken.erase=F.tape i := by
  induction F generalizing base with
  | hole X => rfl
  | node r legal kids j inner ih =>
    apply taggedRow_erase
    intro q k
    by_cases he : q=j
    · subst q
      simpa only [Function.update_self] using ih (base++[j.val]) k
    · rw [Function.update_of_ne he,Function.update_of_ne he]
      rw [erase_frozen,(kids q).originTape_erases]

private theorem taggedRow_spell {rank : ℕ} {arity : Fin rank → ℕ} {d : ℕ}
    (base : List ℕ) (vs : ∀ j, Fin (arity j) → List (OriginToken A d))
    (ys : Fin d → List (OriginLetter A))
    (src : ∀ j, Fin (arity j) → List (OriginLetter A))
    (ok : ∀ j k, (vs j k).flatMap (OriginToken.spell ys)=src j k)
    (row : List (Symbol A arity)) :
    (taggedRow base vs row).flatMap (OriginToken.spell ys)=
      row.flatMap (fun z => match z with | .inl c => [(c,base)] | .inr v => src v.1 v.2) := by
  induction row with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | inl a => exact congrArg ((a,base)::·) ih
    | inr v =>
      change (vs v.1 v.2 ++ taggedRow base vs zs).flatMap _=_
      rw [List.flatMap_append,ok,ih]
      rfl

private theorem emit_frozen {d : ℕ} (ys : Fin d → List (OriginLetter A))
    (ls : List (OriginLetter A)) : (ls.map Sum.inl).flatMap (OriginToken.spell ys)=ls := by
  induction ls with
  | nil => rfl
  | cons p ps ih => exact congrArg (p::·) ih

/-- Expanding the annotated frame with the selected subtree gives
exactly its ordinary production-origin tape in the whole tree. -/
theorem taggedTape_spells {X Y : N} (F : TreeFrame G X Y) (u : Tree G Y)
    (base : List ℕ) (i : Fin (G.fan X)) :
    (F.taggedTape base i).flatMap (OriginToken.spell (u.originTape (base++F.address)))=
      (F.plug u).originTape base i := by
  induction F generalizing base with
  | hole X => simp [taggedTape,address,OriginToken.spell,plug]
  | node r legal kids j inner ih =>
    rw [plug,Tree.originTape_node_eq]
    change (taggedRow base (Function.update (fun q k => ((kids q).originTape
      (base++[q.val]) k).map Sum.inl) j (inner.taggedTape (base++[j.val]))) (r.template.body i)).flatMap
      (OriginToken.spell (u.originTape (base++(j.val::inner.address)))) =
        (r.template.body i).flatMap (fun z => match z with
          | .inl c => [(c,base)]
          | .inr v => ((Function.update kids j (inner.plug u)) v.1).originTape (base++[v.1.val]) v.2)
    refine (taggedRow_spell base _ _
      (fun q k => ((Function.update kids j (inner.plug u)) q).originTape (base++[q.val]) k)
      ?_ (r.template.body i)).trans ?_
    · intro q k
      by_cases he : q=j
      · subst q
        simp only [Function.update_self,address]
        have h := ih u (base++[j.val]) k
        simpa only [List.append_assoc,List.singleton_append] using h
      · simp only [Function.update_of_ne he,emit_frozen]
    · congr 1
      funext z
      cases z <;> rfl


private theorem origin_length {Y : N} (u : Tree G Y) (base : List ℕ)
    (j : Fin (G.fan Y)) : (u.originTape base j).length=(u.eval j).val.length := by
  have he := congrArg List.length (u.originTape_erases base j)
  rw [List.length_map] at he
  exact he

private theorem tagged_spelling_length {Y : N} (u : Tree G Y) (base : List ℕ)
    (ls : List (OriginToken A (G.fan Y))) :
    (ls.flatMap (OriginToken.spell (u.originTape base))).length=
      (spelling u.eval (ls.map OriginToken.erase)).length := by
  induction ls with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | inl a =>
      change (zs.flatMap (OriginToken.spell (u.originTape base))).length+1=
        (FreeMonoid.of a.1*spelling u.eval (zs.map OriginToken.erase)).length
      rw [FreeMonoid.length_mul,FreeMonoid.length_of,ih]
      exact Nat.add_comm _ _
    | inr j =>
      change (u.originTape base j++zs.flatMap (OriginToken.spell (u.originTape base))).length=
        ((u.eval j).val*spelling u.eval (zs.map OriginToken.erase)).length
      rw [List.length_append,FreeMonoid.length_mul,origin_length,ih]

/-- Any mark in a selected component would mark the root of that
subtree, because the original letter at that offset originates
below this very frame address. -/
theorem avoids_mark_of_unmarked {X Y : N} (F : TreeFrame G X Y) (u : Tree G Y)
    (i : Fin (G.fan X)) (marks : Finset ℕ)
    (outside : F.address∉markedAddresses ((F.plug u).originTape [] i) marks)
    (k : ℕ) (hk : k∈marks) : AvoidsMark u.eval k (F.tape i) := by
  intro pre j post he ⟨h₁,h₂⟩
  have hE := F.taggedTape_erases [] i
  rw [he] at hE
  obtain ⟨l,r,hTape,hl,hr⟩ := List.map_eq_append_iff.mp hE
  obtain ⟨z,tail,hR,hz,_⟩ := List.map_eq_cons_iff.mp hr
  have hz' : z=Sum.inr j := by
    cases z with
    | inl a => cases hz
    | inr q => exact congrArg Sum.inr (Token.hole.inj hz)
  let emit := OriginToken.spell (u.originTape F.address)
  let preLen := (l.flatMap emit).length
  have hlen : preLen=(spelling u.eval pre).length := by
    dsimp only [preLen,emit]
    rw [tagged_spelling_length,hl]
  have hlow : preLen≤k := hlen.symm ▸ h₁
  let emitted := u.originTape F.address j
  have hlt : k-preLen < emitted.length := by
    change k-preLen < (u.originTape F.address j).length
    rw [origin_length,hlen]
    omega
  let found := emitted[k-preLen]'hlt
  have hf : ((F.plug u).originTape [] i)[k]?=some found := by
    have hh := F.taggedTape_spells u [] i
    rw [hTape,hR,hz',List.flatMap_append,List.flatMap_cons] at hh
    rw [←hh]
    change (l.flatMap emit++(emitted++tail.flatMap emit))[k]?=some found
    rw [List.getElem?_append_right hlow,List.getElem?_append_left hlt]
    exact List.getElem?_eq_getElem hlt
  obtain ⟨p,hp,_⟩ := u.originTape_address F.address j (List.getElem_mem hlt)
  apply outside
  refine Finset.mem_biUnion.mpr ⟨k,hk,?_⟩
  rw [ancestorsAt,hf]
  apply Finset.mem_image.mpr
  refine ⟨F.address.length,?_,?_⟩
  · rw [Finset.mem_range,hp,List.length_append]
    omega
  · rw [hp,List.take_left]

end P13.MCFG.TreeFrame

namespace P13.Completion
open P11.FixedTyping P13.MCFG P13.MCFG.TreeFrame P13.TupleContext

variable {A S T N : Type*} [Semigroup S] [Semigroup T] {G : Grammar A N}
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

/-- The per-subtree bound applies directly to any actual grammar
frame outside the set of ancestors of the marked letters. -/
theorem outside_marked_bound {start X : N} {orig : Tree G X}
    (F : TreeFrame G start X) (h : G.fan start=1) (plan : ShortPlan G)
    (ps : List (MarkedSegment A T)) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (D H thick upper : ℕ)
    (hHeight : orig.height≤H) (hT : ThicknessLE G start thick)
    (hTwo : 2≤upper) (hAr : G.fan X≤upper)
    (hSub : SubUpTo s (G.positiveLanguage start h) upper)
    (hMin : Shortest t (G.positiveLanguage start h) (ps.map MarkedSegment.atom) (markedWord ps))
    (hOK : ∀ z∈ps, z.OK s t D)
    (isOrig : ((F.plug orig).eval (Fin.cast h.symm 0)).val=markedWord ps)
    (outside : F.address∉markedTreeNodes (F.plug orig) (Fin.cast h.symm 0) ps) :
    let M := H*thick
    let p := M+3*D*(M+G.fan X)
    let c := blockLength A (S×T)
    let k := Fintype.card A^c
    orig.weight≤(Nat.card (Collect.Skeleton A c k)*(p+1)^k)^(G.fan X)*thick := by
  apply unmarked_subtree_bound F h plan ps s t D H thick upper hHeight hT hTwo hAr hSub hMin hOK isOrig
  intro k hmark
  exact F.avoids_mark_of_unmarked orig (Fin.cast h.symm 0) _ outside k (mem_markSet.mpr hmark)

end P13.Completion
