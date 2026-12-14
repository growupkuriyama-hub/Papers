import P13.SparseAugmentedSlots

/-! The tagged sparse rule has exactly the original input variables
and one occurrence of each fresh block variable. -/
namespace P13.MCFG.LiteralBlocks

variable {A : Type*} {r k : ℕ} {ar : Fin r→ℕ}

theorem tagged_block_valid {ts : List (Tag ar)} (h : ∀ z∈ts, fitsTag k z) :
    ∀ n∈blockIds ts,n<k := by
  intro n hn
  obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hn
  cases z with
  | inl a =>
    have eq : a=n := Option.some.inj he
    subst n
    exact h (.inl a) hz
  | inr _ => contradiction

def freshList (ar : Fin r→ℕ) (k : ℕ) (ids : List ℕ) (h : ∀ j∈ids,j<k) :
    List (Var (augmented ar k)) :=
  ids.pmap (fun j hj => freshSlot ar ⟨j,hj⟩) h

theorem freshList_range (ar : Fin r→ℕ) (k : ℕ)
    (h : ∀ j∈List.range' 0 k,j<k) :
    freshList ar k (List.range' 0 k) h=List.ofFn (freshSlot ar (k:=k)) := by
  apply List.ext_getElem
  · simp [freshList,List.length_pmap]
  · intro i h₁ h₂
    simp only [freshList,List.getElem_pmap,List.getElem_ofFn,List.getElem_range',Nat.mul_one,Nat.one_mul,Nat.zero_add]

theorem expandTag_group (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z) :
    (readVars (expandTag (A:=A) k ts h)).Perm
      ((taggedVars ts).map (oldSlot k) ++ freshList ar k (blockIds ts) (tagged_block_valid h)) := by
  induction ts with
  | nil => exact .nil
  | cons z ts ih =>
    have hTail : ∀ a∈ts,fitsTag k a := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hZ := h z (List.mem_cons_self ..)
    cases z with
    | inl j =>
      let v := freshSlot ar (⟨j,hZ⟩ : Fin k)
      change (v::readVars (expandTag k ts hTail)).Perm
        ((taggedVars ts).map (oldSlot k) ++ v::freshList ar k (blockIds ts) (tagged_block_valid hTail))
      exact ((ih hTail).cons v).trans List.perm_middle.symm
    | inr j =>
      change (oldSlot k j::readVars (expandTag k ts hTail)).Perm
        (oldSlot k j::((taggedVars ts).map (oldSlot k) ++ freshList ar k (blockIds ts) (tagged_block_valid hTail)))
      exact (ih hTail).cons _

theorem enumerate_augmented (ar : Fin r→ℕ) (k : ℕ) :
    enumerate (augmented ar k)=(enumerate ar).map (oldSlot k)++List.ofFn (freshSlot ar (k:=k)) := by
  unfold enumerate
  rw [List.ofFn_add,List.flatten_append,List.map_flatten]
  congr 1
  · rw [List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    have he : augmented ar k (Fin.castAdd k i)=ar i := augmented_old i
    apply List.ext_getElem
    · simp [he]
    · intro j h₁ h₂
      simp only [Function.comp_apply,List.getElem_ofFn,List.getElem_map]
      rfl
  · have he : (fun i : Fin k =>
          List.ofFn (fun j : Fin (augmented ar k (Fin.natAdd r i)) =>
            (⟨Fin.natAdd r i,j⟩ : Var (augmented ar k)))) =
        (fun i : Fin k => [freshSlot ar i]) := by
      funext i
      apply List.ext_getElem
      · simp
      · intro j h₁ h₂
        simp only [List.getElem_ofFn,List.getElem_singleton]
        have h : j=0 := by simpa only [List.length_singleton,Nat.lt_one_iff] using h₂
        subst j
        rfl
    rw [he]
    have eqRows : List.ofFn (fun i : Fin k => [freshSlot ar i]) =
        (List.ofFn (freshSlot ar (k:=k))).map (fun v => [v]) :=
      (List.map_ofFn (f:=freshSlot ar (k:=k)) (g:=fun v => [v])).symm
    rw [eqRows]
    have flatten_single (xs : List (Var (augmented ar k))) : (xs.map (fun v => [v])).flatten=xs := by
      induction xs with
      | nil => rfl
      | cons v xs ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]
    exact flatten_single _


theorem expandTag_linear (ts : List (Tag ar)) (h : ∀ z∈ts, fitsTag k z)
    (hOld : (taggedVars ts).Perm (enumerate ar)) (hFresh : blockIds ts=List.range' 0 k) :
    (readVars (expandTag (A:=A) k ts h)).Perm (enumerate (augmented ar k)) := by
  refine (expandTag_group (A:=A) ts h).trans ?_
  rw [enumerate_augmented]
  have hRight : freshList ar k (blockIds ts) (tagged_block_valid h)=List.ofFn (freshSlot ar (k:=k)) := by
    generalize tagged_block_valid h = hf
    revert hf
    rw [hFresh]
    intro hf
    exact freshList_range ar k hf
  rw [hRight]
  exact (hOld.map (oldSlot k)).append_right _

end P13.MCFG.LiteralBlocks
