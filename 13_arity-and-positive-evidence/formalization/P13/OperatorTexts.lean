import P11.TextLearner

/-! The abstract transfer in Lemma 7.9. Both stabilization and locking
are at the actual grammar output, not just equality of descriptions
up to some unspecified semantics. -/
namespace P13.OperatorTexts

open P11
universe u v

variable {W : Type u} {H : Type v} [DecidableEq W]
variable (op : Finset W→H) (lang : H→Set W)
variable (accept : Finset W→W→Bool)
variable (correct : ∀ D w, accept D w=true ↔ w∈lang (op D))

def machine : TextLearner.Machine W := ⟨lang ∘ op,accept,correct⟩

def hypothesis (xs : List W) : H := op ((machine op lang accept correct).hyp xs)

/-- The precise language-level coverage and soundness needed from
a successful reconstruction operator. No presentation of a comparison
language is needed. -/
def Valid (family : Set (Set W)) : Prop :=
  ∀ D : Finset W, ∀ Q∈family, (D : Set W)⊆Q →
    (D : Set W)⊆lang (op D) ∧ lang (op D)⊆Q

def Characteristic (L : Set W) (F : Finset W) : Prop :=
  (F : Set W)⊆L ∧ ∀ K : Finset W, F⊆K → (K : Set W)⊆L → lang (op K)=L

omit [DecidableEq W] in
theorem operator_empty_language {family : Set (Set W)}
    (hV : Valid op lang family) (hEmpty : ∅∈family) :
    lang (op ∅)=∅ :=
  Set.Subset.antisymm (hV ∅ ∅ hEmpty (by simp)).2 (Set.empty_subset _)

omit [DecidableEq W] in
theorem empty_target_characteristic {family : Set (Set W)}
    (hV : Valid op lang family) (hEmpty : ∅∈family) :
    Characteristic op lang ∅ ∅ := by
  refine ⟨by simp,?_⟩
  intro K _ h
  have hK : K=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun ⟨w,hw⟩ => h hw)
  rw [hK]
  exact operator_empty_language op lang hV hEmpty

theorem empty_target_initial_exact {family : Set (Set W)}
    (hV : Valid op lang family) (hEmpty : ∅∈family) :
    lang (hypothesis op lang accept correct [])=∅ :=
  operator_empty_language op lang hV hEmpty

omit [DecidableEq W] in
theorem empty_target_has_no_text : ¬∃ t : ℕ→W, IsText (∅ : Set W) t := by
  rintro ⟨t,ht⟩
  exact (ht (t 0)).mpr ⟨0,rfl⟩

omit [DecidableEq W] in
theorem forces_inclusion {family : Set (Set W)} {L : Set W} {F : Finset W}
    (hV : Valid op lang family) (hF : Characteristic op lang L F)
    {Q : Set W} (hQ : Q∈family) (hSub : (F : Set W)⊆Q) : L⊆Q := by
  have he := hF.2 F Finset.Subset.rfl hF.1
  exact he ▸ (hV F Q hQ hSub).2

noncomputable def setOp (D : Set W) : H := by
  classical
  exact if h : D.Finite then op h.toFinset else op ∅

omit [DecidableEq W] in
theorem char_sample_iff {L : Set W} {F : Finset W} :
    Characteristic op lang L F ↔
      CharSample (setOp op) lang L (F : Set W) := by
  classical
  constructor
  · rintro ⟨hSub,hF⟩
    refine ⟨F.finite_toSet,hSub,?_⟩
    intro D hD hFD hDL
    rw [setOp,dif_pos hD]
    exact hF hD.toFinset (by intro x hx; exact hD.mem_toFinset.mpr (hFD hx))
      (by intro x hx; exact hDL (hD.mem_toFinset.mp hx))
  · rintro ⟨_,hSub,hF⟩
    refine ⟨hSub,?_⟩
    intro K hK hKL
    have he := hF (K : Set W) K.finite_toSet hK hKL
    simpa only [setOp,dif_pos K.finite_toSet,Finset.finite_toSet_toFinset] using he

theorem identifies {family : Set (Set W)} {L : Set W} {F : Finset W}
    (hV : Valid op lang family) (hClass : L∈family)
    (hF : Characteristic op lang L F) :
    TxtExOn (hypothesis op lang accept correct) lang L := by
  let M := machine op lang accept correct
  have hC : M.Characteristic L F := hF
  have h := M.txtEx hC (fun D hD => (hV D L hClass hD).1)
    (fun D hD => (hV D L hClass hD).2)
  intro t ht
  obtain ⟨K,hK,n,hn⟩ := h t ht
  exact ⟨op K,hK,n,fun m hm => congrArg op (hn m hm)⟩

private theorem canonical_lock {L : Set W} {F : Finset W}
    (hF : Characteristic op lang L F) {a : W} (ha : a∈F) :
    SemanticLock (hypothesis op lang accept correct) lang L (F.toList++[a]) := by
  let M := machine op lang accept correct
  let l := F.toList
  let s := l++[a]
  have hSeen : (M.run l).seen=F := by simp [l]
  have hFirst : TextLearner.Machine.firstRepeat (M.run l) a=true := by
    rw [TextLearner.Machine.firstRepeat,M.run_nodup_noRepeat F.nodup_toList,
      decide_eq_true (hSeen.symm ▸ ha)]
    rfl
  have hCode : (M.run s).code=F := by
    change (M.run (l++[a])).code=F
    rw [M.run_append_one]
    simp only [TextLearner.Machine.step,hFirst,Bool.or_true,if_true,hSeen,Finset.insert_eq_of_mem ha]
  have hRep : (M.run s).repeated=true := by
    simp [s,TextLearner.Machine.step,hFirst]
  have hExact : M.lang (M.run s).code=L := hCode.symm ▸ hF.2 _ Finset.Subset.rfl hF.1
  refine ⟨?_,hExact,?_⟩
  · intro w hw
    apply hF.1
    rcases List.mem_append.mp hw with h|h
    · exact Finset.mem_toList.mp h
    · exact (List.mem_singleton.mp h).symm ▸ ha
  · intro ext hExt
    change M.lang (M.run (s++ext)).code=L
    rw [(M.run_locked_code hExact hRep hExt).1,hExact]

theorem cheapest_repeat {family : Set (Set W)} {L : Set W} {F : Finset W}
    (hV : Valid op lang family) (hEmpty : ∅∈family) (hL : L.Nonempty)
    (hF : Characteristic op lang L F) (cost : W→ℕ) :
    ∃ a∈F, (∀ v∈F, cost a≤cost v) ∧
      SemanticLock (hypothesis op lang accept correct) lang L (F.toList++[a]) ∧
      (((F.toList++[a]).map cost).sum=(∑ w∈F,cost w)+cost a) := by
  classical
  have hN : F.Nonempty := by
    by_contra he
    have h0 : F=∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hEL := hF.2 ∅ (by rw [h0]) (by simp)
    exact hL.ne_empty (hEL.symm.trans (operator_empty_language op lang hV hEmpty))
  obtain ⟨a,ha,hMin⟩ := Finset.exists_min_image F cost hN
  exact ⟨a,ha,hMin,canonical_lock op lang accept correct hF ha,by simp [Finset.sum_toList]⟩

end P13.OperatorTexts
