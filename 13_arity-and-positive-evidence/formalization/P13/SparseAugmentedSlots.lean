import P13.SparseLiteralTags

/-! Old child inputs and fresh fan-out-one blocks occupy disjoint
parts of an extended ranked rule. Spelling either kind of tagged
slot agrees with expanding it to the old literal/variable row. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping FreeMonoid

variable {A : Type*} {r k : ℕ} {ar : Fin r→ℕ}

def augmented (ar : Fin r→ℕ) (k : ℕ) : Fin (r+k)→ℕ :=
  Fin.addCases ar (fun _ => 1)

@[simp] theorem augmented_old (i : Fin r) : augmented ar k (Fin.castAdd k i)=ar i :=
  Fin.addCases_left i

@[simp] theorem augmented_fresh (i : Fin k) : augmented ar k (Fin.natAdd r i)=1 :=
  Fin.addCases_right i

def oldSlot (k : ℕ) (v : Var ar) : Var (augmented ar k) :=
  ⟨Fin.castAdd k v.1, Fin.cast (augmented_old v.1).symm v.2⟩

def freshSlot (ar : Fin r→ℕ) (i : Fin k) : Var (augmented ar k) :=
  ⟨Fin.natAdd r i, Fin.cast (augmented_fresh i).symm 0⟩

theorem oldSlot_injective : Function.Injective (oldSlot (ar:=ar) k) := by
  rintro ⟨j,m⟩ ⟨j',m'⟩ h
  have e : j=j' := Fin.ext (congrArg (fun v : Var (augmented ar k) => v.1.val) h)
  subst j'
  have e' : m=m' := Fin.ext (congrArg (fun v : Var (augmented ar k) => v.2.val) h)
  subst m'
  rfl

theorem freshSlot_injective : Function.Injective (freshSlot (k:=k) ar) := by
  intro i j h
  have he := congrArg (fun v : Var (augmented ar k) => v.1.val) h
  change r+i.val=r+j.val at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem old_fresh_children_ne (v : Var ar) (j : Fin k) :
    (oldSlot k v).1≠(freshSlot ar j).1 := by
  intro h
  have hv := v.1.isLt
  have he := congrArg Fin.val h
  change v.1.val=r+j.val at he
  omega

def augmentedInputs (xs : ∀ j, Tuple A (ar j)) (bs : Fin k→PosWord A) :
    ∀ j, Tuple A (augmented ar k j) :=
  Fin.addCases (motive:=fun j => Tuple A (augmented ar k j))
    (fun i j => xs i (Fin.cast (augmented_old i) j))
    (fun i _ => bs i)

theorem oldSlot_eval (xs : ∀ j, Tuple A (ar j)) (bs : Fin k→PosWord A) (v : Var ar) :
    augmentedInputs xs bs (oldSlot k v).1 (oldSlot k v).2=xs v.1 v.2 := by
  unfold oldSlot augmentedInputs
  rw [Fin.addCases_left]
  rfl

theorem freshSlot_eval (xs : ∀ j, Tuple A (ar j)) (bs : Fin k→PosWord A) (j : Fin k) :
    augmentedInputs xs bs (freshSlot ar j).1 (freshSlot ar j).2=bs j := by
  unfold freshSlot augmentedInputs
  rw [Fin.addCases_right]

def fitsTag (k : ℕ) : Tag ar→Prop :=
  fun z => z.elim (fun n => n<k) (fun _ => True)

def slotForTag (k : ℕ) : ∀ z : Tag ar, fitsTag k z → Var (augmented ar k)
  | .inl n,h => freshSlot ar ⟨n,h⟩
  | .inr v,_ => oldSlot k v

def expandTag (k : ℕ) (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z) :
    List (Symbol A (augmented ar k)) :=
  ts.pmap (fun z hz => Sum.inr (slotForTag k z hz)) h

theorem expandTag_length (k : ℕ) (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z) :
    (expandTag (A:=A) k ts h).length=ts.length := List.length_pmap ..

theorem expandTag_has_no_letters (k : ℕ) (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z) :
    ∀ a : A, Sum.inl a∉expandTag k ts h := by
  intro a ha
  obtain ⟨z,hz,he⟩ := List.mem_pmap.mp ha
  cases he

private theorem spell_lit (xs : ∀ j, Tuple A (ar j)) (w : List A) :
    spell xs (w.map Sum.inl)=ofList w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change of a*spell xs (w.map Sum.inl)=of a*ofList w
    rw [ih]

theorem expandTag_spell (xs : ∀ j, Tuple A (ar j)) (bs : Fin k→PosWord A)
    (block : ℕ→Word A) (hb : ∀ j : Fin k, block j.val=(bs j).val)
    (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z) :
    spell (augmentedInputs xs bs) (expandTag k ts h)=spell xs (readTagged block ts) := by
  induction ts with
  | nil => rfl
  | cons z ts ih =>
    have hTail : ∀ a∈ts,fitsTag k a := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hz := h z (List.mem_cons_self ..)
    change (augmentedInputs xs bs (slotForTag k z hz).1 (slotForTag k z hz).2).val *
      spell (augmentedInputs xs bs) (expandTag k ts hTail) =
      spell xs ((z.elim (fun j => (block j).toList.map Sum.inl) (fun v => [Sum.inr v]))++readTagged block ts)
    rw [ih hTail,spell_append]
    cases z with
    | inl j =>
      change (augmentedInputs xs bs (freshSlot ar (⟨j,hz⟩ : Fin k)).1
        (freshSlot ar (⟨j,hz⟩ : Fin k)).2).val * _ = spell xs ((block j).toList.map Sum.inl)*_
      rw [freshSlot_eval,spell_lit,ofList_toList,hb ⟨j,hz⟩]
    | inr v =>
      change (augmentedInputs xs bs (oldSlot k v).1 (oldSlot k v).2).val * _ =
        spell xs [Sum.inr v]*_
      rw [oldSlot_eval,spell_cons]
      simp only [spell,List.map_nil,List.prod_nil,mul_one,Symbol.render]

end P13.MCFG.LiteralBlocks
