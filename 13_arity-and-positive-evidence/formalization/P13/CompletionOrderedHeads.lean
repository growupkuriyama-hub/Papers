import P13.CompletionHeadRecipe

/-! A checked observer recipe whose head labels enumerate the
chosen runs in order determines an actual tuple context. The
retained part of each run excludes adjacent holes. -/
namespace P13.Completion
open P11.FixedTyping P13.MCFG.Record

variable {A T : Type*} {h : ℕ}

def headIds : List (Token A h) → List (Fin h)
  | [] => []
  | .letter _::ps => headIds ps
  | .hole i::ps => i::headIds ps

def Followed : List (Token A h) → Prop
  | [] => True
  | .letter _::ps => Followed ps
  | .hole _::ps => (∃ c qs, ps=.letter c::qs) ∧ Followed ps

theorem Followed.append {x y : List (Token A h)} (hx : Followed x) (hy : Followed y) :
    Followed (x++y) := by
  induction x with
  | nil => exact hy
  | cons a xs ih =>
    cases a with
    | letter a => exact ih hx
    | hole i =>
      obtain ⟨⟨c,qs,he⟩,hh⟩ := hx
      refine ⟨⟨c,qs++y,?_⟩,ih hh⟩
      rw [he]; rfl

private theorem followed_names (cs : List A) : Followed (cs.map (Token.letter : A → Token A h)) := by
  induction cs with
  | nil => trivial
  | cons _ _ ih => exact ih

theorem OpenPiece.followed {a : Tuple A h} {p : MarkedPiece A}
    {lift : Fin h → ℕ} (op : OpenPiece a lift p) : Followed op.tokens := by
  cases op with
  | keep w => exact followed_names _
  | head i e fit =>
    let rest := ((a i).val^(e+5-lift i)).toList
    change (∃ c qs, rest.map Token.letter=.letter c::qs) ∧ Followed (rest.map Token.letter)
    refine ⟨?_,followed_names rest⟩
    have hne : rest≠[] := by
      intro hh
      have hl := congrArg List.length hh
      change ((a i).val^(e+5-lift i)).length=0 at hl
      rw [P11.FixedTyping.LowerCodeWords.len_pow] at hl
      have hn := OpenPiece.tail_copies fit
      exact (a i).property (FreeMonoid.length_eq_zero.mp ((Nat.mul_eq_zero.mp hl).resolve_right (by omega)))
    cases he : rest with
    | nil => exact (hne he).elim
    | cons c cs => exact ⟨c,cs.map Token.letter,rfl⟩

theorem OpenPieces.followed {a : Tuple A h} {ps : List (MarkedPiece A)}
    {lift : Fin h → ℕ} (op : OpenPieces a lift ps) : Followed op.tokens := by
  induction op with
  | nil => trivial
  | cons p _ ih => exact p.followed.append ih

theorem OpenSegments.followed {a : Tuple A h} {ps : List (MarkedSegment A T)}
    {lift : Fin h → ℕ} (op : OpenSegments a lift ps) :
    Followed (op.recipe.flatMap Segment.tokens) := by
  induction op with
  | nil => trivial
  | letter c xs ih => exact ih
  | slot B p ps ih => exact p.followed.append ih

abbrev HeadWords (A : Type*) (h : ℕ) := List A × List (Fin h × List A)

def decodeHeads : List (Token A h) → HeadWords A h
  | [] => ([],[])
  | .letter a::ps => (a::(decodeHeads ps).1,(decodeHeads ps).2)
  | .hole i::ps => ([],(i,(decodeHeads ps).1)::(decodeHeads ps).2)

def encodeHeads (p : HeadWords A h) : List (Token A h) :=
  p.1.map Token.letter ++ p.2.flatMap fun (i,w) => Token.hole i :: w.map Token.letter

theorem encode_decode (ps : List (Token A h)) : encodeHeads (decodeHeads ps)=ps := by
  induction ps with
  | nil => rfl
  | cons z zs ih =>
    cases z <;>
      simp only [decodeHeads,encodeHeads,List.map_cons,List.map_nil,List.flatMap_cons,
        List.nil_append,List.cons_append] at ih ⊢ <;>
      exact congrArg (_ :: ·) ih

theorem decoded_ids (ps : List (Token A h)) : (decodeHeads ps).2.map Prod.fst=headIds ps := by
  induction ps with
  | nil => rfl
  | cons z zs ih => cases z <;> simp only [decodeHeads,headIds,List.map_cons,ih]

theorem decoded_positive {ps : List (Token A h)} (h : Followed ps) :
    ∀ p∈(decodeHeads ps).2, p.2≠[] := by
  induction ps with
  | nil => simp [decodeHeads]
  | cons z zs ih =>
    cases z with
    | letter c => exact ih h
    | hole i =>
      intro p hp
      change p∈(i,(decodeHeads zs).1)::(decodeHeads zs).2 at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨c,cs,he⟩ := h.1
        rw [he]
        simp [decodeHeads]
      · exact ih h.2 p hp

private theorem arrange {ds : List (Fin h×List A)} (ord : ds.map Prod.fst=List.finRange h) :
    ∃ tail : Fin h → List A, List.ofFn (fun i => (i,tail i))=ds ∧
      ∀ i, (i,tail i)∈ds := by
  have hd : ds.length=h := by
    simpa only [List.length_map,List.length_finRange] using congrArg List.length ord
  let tail (i : Fin h) := (ds[Fin.cast hd.symm i]).2
  have he : List.ofFn (fun i => (i,tail i))=ds := by
    apply List.ext_getElem (by simp [hd])
    intro i hi hj
    rw [List.getElem_ofFn]
    apply Prod.ext
    · have hEq := congrArg (fun l : List (Fin h) => l[i]?) (ord.trans (List.ofFn_id h).symm)
      have hi' : i<h := by simpa only [List.length_ofFn] using hi
      change ((ds.map Prod.fst)[i]?) = ((List.ofFn (id : Fin h → Fin h))[i]?) at hEq
      rw [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_ofFn,dif_pos hi'] at hEq
      exact (Option.some.inj hEq).symm
    · rfl
  exact ⟨tail,he,fun i => he ▸ List.mem_ofFn.mpr ⟨i,rfl⟩⟩

private theorem encode_ofFn {n : ℕ} (f : Fin n → List (Token A (n+1))) (w : List (Token A (n+1))) :
    ((List.ofFn f).concat w).flatten=(List.ofFn f).flatten++w := by
  rw [List.concat_eq_append,List.flatten_append,List.flatten_singleton]

/-- Reconstruct the exact context from an ordered, separated
sequence of chosen heads. No acceptance check is taken here. -/
theorem context_of_ordered (ps : List (Token A (h+1)))
    (ord : headIds ps=List.finRange (h+1)) (pos : Followed ps) :
    ∃ E : TupleContext A (h+1), ps=contextTokens E := by
  generalize hp : decodeHeads ps=z
  rcases z with ⟨l,ds⟩
  have hd := decoded_ids ps
  rw [hp,ord] at hd
  obtain ⟨tail,hTail,hm⟩ := arrange hd
  have hn (i : Fin (h+1)) : tail i≠[] := by
    have hh := decoded_positive pos
    rw [hp] at hh
    exact hh _ (hm i)
  let E : TupleContext A (h+1) :=
    ⟨FreeMonoid.ofList l,fun i =>
      ⟨FreeMonoid.ofList (tail ⟨i.val,by have hi := i.isLt; omega⟩),
        fun hz => hn _ (FreeMonoid.ofList.injective hz)⟩,FreeMonoid.ofList (tail (Fin.last h))⟩
  refine ⟨E,?_⟩
  have he := encode_decode ps
  change List.ofFn (fun i => (i,tail i))=ds at hTail
  rw [hp,←hTail] at he
  rw [←he]
  have hg (i : Fin h) : (E.afterHole i.castSucc).toList=tail i.castSucc := by
    have hi := i.isLt
    simp only [TupleContext.afterHole,Nat.add_sub_cancel,Fin.coe_castSucc,hi,dif_pos,
      E,FreeMonoid.toList_ofList]
    rfl
  have hLast : (E.afterHole (Fin.last h)).toList=[] := by
    unfold TupleContext.afterHole
    rw [dif_neg (by simp)]
    rfl
  have hL : E.left.toList=l := FreeMonoid.toList_ofList _
  have hR : E.right.toList=tail (Fin.last h) := FreeMonoid.toList_ofList _
  simp only [encodeHeads,contextTokens,List.flatMap,List.map_ofFn,Function.comp_def,hL,hR]
  rw [List.ofFn_succ',List.ofFn_succ',encode_ofFn,encode_ofFn]
  simp only [hg,hLast,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]

section
variable {S : Type*} [Semigroup S] [Semigroup T]

theorem OpenSegments.checked_occurrence {a : Tuple A (h+1)} {lift : Fin (h+1) → ℕ}
    {ps : List (MarkedSegment A T)} (op : OpenSegments a lift ps)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) (hOK : ∀ p∈ps, p.OK s t D)
    (ord : headIds (op.recipe.flatMap Segment.tokens)=List.finRange (h+1)) :
    Nonempty (Occurrence t (ps.map MarkedSegment.atom) (markedWord ps) (heads a lift)) := by
  obtain ⟨E,hE⟩ := context_of_ordered _ ord op.followed
  exact ⟨op.occurrence s t D hOK E hE⟩

end
end P13.Completion
