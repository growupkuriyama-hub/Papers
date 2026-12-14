import P13.AppendixLinearSubstitution
import P13.OriginalRuleUseTools
import P11.ExecutableWordLearner
import P11.WordOutputFibre
import P11.WordCharacteristicSample

/-! The A.2 family and every one of its subsets are finite CFG
languages. Every member is indispensable, and the exact number
and total length of the evidence are computed. -/
namespace P13.AppendixLinear
open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec P11.FixedTyping.NullableBinaryCFG
variable {A H : Type*} [DecidableEq A]

local instance : DecidableEq (Word A) := wordListDecEq

def literals (F : Finset (Word A)) : GeneralCFG Unit A :=
  ⟨{()},F.image (fun w => ((),w.toList.map Sum.inl))⟩

omit [DecidableEq A] in
theorem literal_parse (G : GeneralCFG Unit A) (w : List A) :
    G.Parse (w.map Sum.inl) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .letter ih

omit [DecidableEq A] in
theorem only_literal {G : GeneralCFG Unit A} (w : List A) {z : List A}
    (h : G.Parse (w.map Sum.inl) z) : z=w := by
  induction w generalizing z with
  | nil => cases h; rfl
  | cons a w ih => cases h with | letter hp => exact congrArg (a::·) (ih hp)

theorem literals_lang (F : Finset (Word A)) : (literals F).lang=↑F := by
  ext w
  constructor
  · rintro ⟨⟨⟩,_,u,hU,rfl⟩
    cases hU with
    | step hR p rest =>
      cases rest
      obtain ⟨v,hV,he⟩ := Finset.mem_image.mp hR
      obtain rfl := (Prod.mk.inj he).2.symm
      have hY := only_literal v.toList p
      simpa only [hY,List.append_nil,FreeMonoid.ofList_toList] using hV
  · intro h
    exact ⟨(),Finset.mem_singleton_self _,w.toList,
      P13.OriginalThickness.parse_singleton (Finset.mem_image.mpr ⟨w,h,rfl⟩)
        (literal_parse _ _),FreeMonoid.ofList_toList _⟩

theorem every_subset_cfg (a d : A) (M q : ℕ) {L : Set (Word A)} (hL : L⊆family a d M q) :
    ∃ G : GeneralCFG Unit A,G.lang=L := by
  classical
  let F := ((finite_family a d M q).subset hL).toFinset
  exact ⟨literals F,(literals_lang F).trans (Set.Finite.coe_toFinset _)⟩

def evidenceWords (a d : A) (M q : ℕ) : Finset (Word A) :=
  (Finset.univ : Finset (Fin (q+1))).image (fun i => FreeMonoid.ofList (targetWord a d M q i.val))

theorem evidence_exact (a d : A) (M q : ℕ) : (↑(evidenceWords a d M q) : Set (Word A))=family a d M q := by
  ext w
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,Finset.mem_univ _,rfl⟩

private theorem index_injects {a d : A} (hne : a≠d) {M q : ℕ} :
    Function.Injective (fun i : Fin (q+1) => FreeMonoid.ofList (targetWord a d M q i.val)) := by
  intro i j he
  exact Fin.ext (target_injective hne M q (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    (congrArg FreeMonoid.toList he))

theorem evidence_card {a d : A} (hne : a≠d) (M q : ℕ) :
    (evidenceWords a d M q).card=q+1 := by
  unfold evidenceWords
  rw [Finset.card_image_of_injective _ (index_injects hne),Finset.card_univ,Fintype.card_fin]

theorem evidence_cost {a d : A} (hne : a≠d) (M q : ℕ) :
    ∑ w∈evidenceWords a d M q,(w.length+1) = (q+1)*(width M q+1) := by
  calc
    _ = ∑ _w∈evidenceWords a d M q,(width M q+1) := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      change (targetWord a d M q i.val).length+1=_
      rw [word_length a d M q i.val (Nat.le_of_lt_succ i.isLt)]
    _ = _ := by simp [evidence_card hne]

omit [DecidableEq A] in
theorem abstract_every_word (a d : A) (M q : ℕ) {op : Set (Word A)→H} {lang : H→Set (Word A)}
    {F : Set (Word A)} (hF : CharSample op lang (family a d M q) F)
    (hAll : ∀ L⊆family a d M q,∃ C,CharSample op lang L C) :
    F=family a d M q := by
  apply Set.Subset.antisymm hF.2.1
  intro w hw
  classical
  by_contra hm
  let K : Set (Word A) := family a d M q \ {w}
  have hSub : F⊆K := fun x hx => ⟨hF.2.1 hx,fun he => hm ((Set.mem_singleton_iff.mp he) ▸ hx)⟩
  obtain ⟨C,hC⟩ := hAll K Set.diff_subset
  obtain ⟨x,hx,_,hNot⟩ := characteristic_exclusion Set.diff_subset
    (show (family a d M q \ K).Nonempty from ⟨w,hw,fun hz => hz.2 rfl⟩) hF hC
  exact hNot (hSub hx)

theorem native_every_word {S : Type*} [Semigroup S] (s : PosWord A→ₙ* S)
    {a d : A} (hne : a≠d) (M q : ℕ) {F : Finset (Word A)}
    (hF : Characteristic (extendTyping s) (family a d M q) F) : F=evidenceWords a d M q := by
  classical
  ext w
  change w∈(F : Set (Word A)) ↔ w∈(↑(evidenceWords a d M q) : Set (Word A))
  rw [evidence_exact]
  refine ⟨fun h => hF.1 h,?_⟩
  intro hw
  by_contra hm
  let K : Set (Word A) := family a d M q \ {w}
  have hSub : (F : Set (Word A))⊆K := fun x hx => ⟨hF.1 hx,fun he => hm ((Set.mem_singleton_iff.mp he) ▸ hx)⟩
  have hSafe := (word_soundness_and_coverage hSub (all_subsets_substitutable s hne M q
    (show K⊆family a d M q from Set.diff_subset))).1
  rw [hF.2 F Finset.Subset.rfl hF.1] at hSafe
  exact (hSafe hw).2 rfl

end P13.AppendixLinear
