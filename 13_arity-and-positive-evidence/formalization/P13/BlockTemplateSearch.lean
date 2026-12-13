import P13.TemplateLiteralBlocks

/-! Ordinary templates may contain long literal strings. Enumerate
the bounded sequence of literal blocks and variable addresses,
instead of all raw letter sequences bounded by the data length. -/
namespace P13.MCFG.BlockTemplateSearch
open P11.FixedTyping P13.MCFG.LiteralBlocks

variable {A : Type*} [DecidableEq A] {n d : ℕ} {arity : Fin n→ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

abbrev BlockToken (B : Finset (Word A)) (arity : Fin n→ℕ) := (↑B : Set (Word A)) ⊕ Var arity

def spread {B : Finset (Word A)} : List (BlockToken B arity)→List (Symbol A arity) :=
  List.flatMap (fun x => match x with
    | .inl w => w.val.toList.map Sum.inl
    | .inr v => [.inr v])

variable (B : Finset (Word A))

private def linkCodes (q : List (Var arity×Word A)) (hq : ∀ v∈q, v.2∈B) :
    List (BlockToken B arity) :=
  q.attach.flatMap (fun a => [.inr a.val.1,.inl ⟨a.val.2,hq a.val a.property⟩])

omit [DecidableEq A] in
private theorem linkCodes_length (q : List (Var arity×Word A)) (hq : ∀ v∈q, v.2∈B) :
    (linkCodes B q hq).length=2*q.length := by
  unfold linkCodes
  simp only [List.flatMap_def,List.length_flatten,List.map_map,Function.comp_def,
    List.length_cons,List.length_nil,List.map_const',List.sum_replicate,List.length_attach,
    smul_eq_mul]
  omega

omit [DecidableEq A] in
private theorem linkCodes_spread (q : List (Var arity×Word A)) (hq : ∀ v∈q, v.2∈B) :
    spread (linkCodes B q hq) =
      q.flatMap (fun z => Sum.inr z.1 :: z.2.toList.map Sum.inl) := by
  unfold linkCodes spread
  rw [List.flatMap_assoc]
  simp only [List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.append_nil]
  let block (z : Var arity×Word A) : List (Symbol A arity) :=
    Sum.inr z.1::z.2.toList.map Sum.inl
  change (q.attach.flatMap (fun v => block v.val))=q.flatMap block
  simp only [List.flatMap_def,List.attach_map_val]

omit [DecidableEq A] in
theorem code_exists (row : List (Symbol A arity))
    (h : ∀ w∈words (encode row),w∈B) :
    ∃ q : List (BlockToken B arity), spread q=row ∧ q.length=1+2*(readVars row).length := by
  let c := encode row
  have hf : c.first∈B := h _ List.mem_cons_self
  have hq : ∀ q∈c.following,q.2∈B := fun q hq => h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))
  let z := linkCodes B c.following hq
  refine ⟨.inl ⟨c.first,hf⟩::z,?_,?_⟩
  · change c.first.toList.map Sum.inl++spread z=row
    rw [linkCodes_spread]
    exact decode_encode row
  · change z.length+1=_
    rw [linkCodes_length]
    have he := congrArg List.length (variables_eq row)
    simp only [List.length_map] at he
    change c.following.length=(readVars row).length at he
    rw [he]
    omega

def codeTable (cap : ℕ) : Finset (Fin d→List (BlockToken B arity)) :=
  (Finset.univ : Finset (Fin d→(↑(TemplateEnumeration.listsUpTo (U:=BlockToken B arity) cap) : Set _))).image
    (fun arr i => (arr i).val)

theorem codeTable_spec (cap : ℕ) (q : Fin d→List (BlockToken B arity)) :
    q∈codeTable B cap ↔ ∀ i, (q i).length≤cap := by
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact fun i => (TemplateEnumeration.listsUpTo_spec _ _).mp (z i).property
  · intro h
    let z (i : Fin d) : (↑(TemplateEnumeration.listsUpTo (U:=BlockToken B arity) cap) : Set _) :=
      ⟨q i,(TemplateEnumeration.listsUpTo_spec _ _).mpr (h i)⟩
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩

def rowTable (cap : ℕ) : Finset (Fin d→List (Symbol A arity)) :=
  ((codeTable (d:=d) (arity:=arity) B cap).image (fun q i => spread (q i))).filter
    (fun rows => (TemplateValidation.validate rows).isSome)

theorem rowTable_complete (cap : ℕ)
    (r : {r : Rule A d arity // r.Ordered ∧ r.NonAdjacent})
    (hc : ∀ i, 1+2*(readVars (r.val.body i)).length≤cap)
    (hW : ∀ i w, w∈words (encode (r.val.body i)) → w∈B) :
    r.val.body∈rowTable B cap := by
  classical
  choose q hq hqL using (fun i => code_exists B (r.val.body i) (hW i))
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨q,(codeTable_spec B cap q).mpr (fun i => (hqL i).trans_le (hc i)),funext hq⟩,?_⟩
  rw [TemplateValidation.validate_complete]
  rfl

omit [DecidableEq A] in
private theorem token_count :
    Fintype.card (BlockToken B arity)=B.card+∑ j : Fin n, arity j := by
  change Fintype.card ({w : Word A // w∈B} ⊕ Var arity)=_
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem rowTable_count (cap : ℕ) :
    (rowTable (d:=d) (arity:=arity) B cap).card≤
      ((cap+1)*(B.card+(∑ j : Fin n, arity j)+1)^cap)^d := by
  unfold rowTable
  refine (Finset.card_filter_le ..).trans (Finset.card_image_le.trans ?_)
  unfold codeTable
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  change (Fintype.card {x : List (BlockToken B arity) //
      x∈TemplateEnumeration.listsUpTo (U:=BlockToken B arity) cap})^d≤_
  rw [Fintype.card_coe,←token_count B]
  exact Nat.pow_le_pow_left (TemplateEnumeration.listsUpTo_count cap) d

end P13.MCFG.BlockTemplateSearch
