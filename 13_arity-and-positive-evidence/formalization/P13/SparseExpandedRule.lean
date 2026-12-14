import P13.SparseRowAssembly

/-! A native linearly valid, ordered, literal-free template, with
actual equality of its tuple output under the certified block inputs.
Checking non-adjacency and wiring these auxiliary inputs into the
finite grammar are separate parts of the conversion. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping

variable {A : Type*} {r d : ℕ} {ar : Fin r→ℕ} (p : Rule A d ar)

noncomputable def packed : List (List (PackedSymbol A ar)) :=
  List.ofFn fun i => packRow (p.body i)

noncomputable def lettersList : List (PosWord A) := allBlockWords (packed p)

noncomputable def tags : List (List (Tag ar)) := taggedRows 0 (packed p)

noncomputable def convertedRows : List (List (Symbol A (augmented ar (lettersList p).length))) :=
  expandRows _ (tags p) (taggedRows_fit (packed p))

theorem tags_length : (tags p).length=d := by
  rw [tags,taggedRows_length,packed,List.length_ofFn]

theorem convertedRows_length : (convertedRows p).length=d := by
  rw [convertedRows,expandRows_length,tags_length]

noncomputable def sparseBody (i : Fin d) : List (Symbol A (augmented ar (lettersList p).length)) :=
  (convertedRows p)[i.val]'(by rw [convertedRows_length]; exact i.isLt)

theorem body_list : List.ofFn (sparseBody p)=convertedRows p := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,convertedRows_length]
  · intro j h₁ h₂
    simp only [List.getElem_ofFn,sparseBody]

theorem sparseBody_spec (i : Fin d) :
    sparseBody p i = expandTag (lettersList p).length ((tags p)[i.val]'(by rw [tags_length]; exact i.isLt))
      (fun z hz => taggedRows_fit (packed p) z
        (List.mem_flatten.mpr ⟨_,List.getElem_mem _,hz⟩)) :=
  expandRows_get _ _ _ _

theorem sparseBody_nonempty (i : Fin d) : sparseBody p i≠[] := by
  rw [sparseBody_spec]
  have hTag : (tags p)[i.val]'(by rw [tags_length]; exact i.isLt)≠[] := by
    apply taggedRows_positive 0 (packed p) _ _ (List.getElem_mem _)
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact packRow_ne_nil _ (p.positive j)
  intro he
  have hh := expandTag_length (A:=A) (lettersList p).length _ (fun z hz =>
    taggedRows_fit (packed p) z (List.mem_flatten.mpr
      ⟨(tags p)[i.val]'(by rw [tags_length]; exact i.isLt),List.getElem_mem _,hz⟩))
  rw [he] at hh
  exact hTag (List.length_eq_zero_iff.mp hh.symm)

theorem sparseBody_no_letters (i : Fin d) (a : A) : Sum.inl a∉sparseBody p i := by
  rw [sparseBody_spec]
  exact expandTag_has_no_letters _ _ _ a

theorem sparseBody_flatten :
    (List.ofFn (sparseBody p)).flatten=
      expandTag (lettersList p).length (tags p).flatten (taggedRows_fit (packed p)) := by
  rw [body_list,convertedRows,expandRows_flatten]

noncomputable def expanded : Rule A d (augmented ar (lettersList p).length) where
  body := sparseBody p
  positive := sparseBody_nonempty p
  linear := by
    rw [sparseBody_flatten]
    apply expandTag_linear
    · rw [tags,packed,taggedRows_rule_vars]
      exact p.linear
    · exact taggedRows_blockIds 0 (packed p)

theorem expanded_ordered (h : p.Ordered) : (expanded p).Ordered := by
  intro i
  change (readVars (List.ofFn (sparseBody p)).flatten).filter _=_
  rw [sparseBody_flatten]
  apply expandTag_ordered_list
  · rw [tags,packed,taggedRows_rule_vars]
    exact p.linear
  · exact taggedRows_blockIds 0 (packed p)
  · intro j
    rw [tags,packed,taggedRows_rule_vars]
    exact h j

noncomputable def reader (n : ℕ) : Word A :=
  if h : n<(lettersList p).length then ((lettersList p)[n]).val else 1

theorem reader_get (i : Fin (lettersList p).length) :
    reader p i.val=((lettersList p)[i.val]).val := by
  simp only [reader,dif_pos i.isLt]

theorem reader_rows :
    (tags p).map (readTagged (reader p))=List.ofFn p.body := by
  calc
    _ = (packed p).map (fun q => q.flatMap emit) :=
      taggedRows_decode (reader p) 0 _ (by intro i; simpa only [Nat.zero_add] using reader_get p i)
    _ = _ := by simp only [packed,List.map_ofFn,Function.comp_def,unpackRow]

theorem reader_row (i : Fin d) :
    readTagged (reader p) ((tags p)[i.val]'(by rw [tags_length]; exact i.isLt))=p.body i := by
  have he := congrArg (fun xs : List (List (Symbol A ar)) => xs[i.val]?) (reader_rows p)
  change ((tags p).map (readTagged (reader p)))[i.val]?=(List.ofFn p.body)[i.val]? at he
  rw [List.getElem?_eq_getElem (by rw [List.length_map,tags_length]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_map,List.getElem_ofFn] at he
  exact Option.some.inj he

theorem expanded_eval (xs : ∀ j, Tuple A (ar j)) :
    (expanded p).eval (augmentedInputs xs (fun j => (lettersList p)[j.val]))=p.eval xs := by
  funext i
  apply Subtype.ext
  change spell (augmentedInputs xs (fun j => (lettersList p)[j.val])) (sparseBody p i)=spell xs (p.body i)
  rw [sparseBody_spec,expandTag_spell xs _ (reader p) (reader_get p),reader_row]

theorem expanded_rank_cap (f : ℕ) (hOut : d≤f) (hIn : ∀ j, ar j≤f) :
    r+(lettersList p).length≤r+f*r+f := by
  have hh := tag_rule_blocks p f hOut hIn
  change (lettersList p).length≤f*r+f at hh
  omega

end P13.MCFG.LiteralBlocks
