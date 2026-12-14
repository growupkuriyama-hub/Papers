import P13.NullableDeletingType
import P13.BUNFGeneralRoundtrip
import P11.ExecutableWordLearner

/-! Corollary A.1: the filtered language still has a finite CFG
and the same one-hole substitution promise. The actual word
reconstruction operator must see the deleted type, even when
the deletion leaves the empty language. -/
namespace P13.DeleteOutputType
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P11.FixedTyping.DirectWordRec

variable {A N S H : Type*} [DecidableEq A] [DecidableEq N]
variable [Semigroup S] [Fintype S] [DecidableEq S]
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
local instance : DecidableEq (Word A) := wordListDecEq

def computeExtend (s : PosWord A→ₙ* S) : Word A→*WithOne S :=
  FreeMonoid.lift (fun a => (s (letter a) : WithOne S))

omit [Fintype S] [DecidableEq S] [DecidableEq A] in
theorem computed_extend_eq (s : PosWord A→ₙ* S) : computeExtend s=extendTyping s := by
  apply FreeMonoid.hom_eq
  intro a
  simpa only [computeExtend,FreeMonoid.lift_eval_of] using (extendTyping_pos s (letter a)).symm

def filteredCFG (s : PosWord A→ₙ* S) (G : GeneralCFG N A) (m : S) :
    GeneralCFG (G.Label× WithOne S) A :=
  P13.BUNFGeneral.asGeneral (typedWithout G.binaryTable (computeExtend s) (m : WithOne S))

theorem filtered_cfg_exact (s : PosWord A→ₙ* S) (G : GeneralCFG N A) (m : S) :
    (filteredCFG s G m).lang=deleted (extendTyping s) G.lang m := by
  rw [filteredCFG,P13.BUNFGeneral.general_lang,deleted_cfg_lang,computed_extend_eq]
  exact congrArg (fun L => deleted (extendTyping s) L (m : WithOne S)) G.binary_lang

theorem filtered_cfg_substitutable (s : PosWord A→ₙ* S) (G : GeneralCFG N A) (m : S)
    (hS : SubOne G.lang s) : SubOne (filteredCFG s G m).lang s := by
  rw [filtered_cfg_exact]
  exact positiveSubst s G.lang m hS

omit [Fintype S] [DecidableEq S] [DecidableEq A] in
theorem rec_must_see (s : PosWord A→ₙ* S) (L : Set (Word A)) (m : S)
    (hS : SubOne L s) (hm : ∃ w : PosWord A,w.val∈L ∧ s w=m)
    (F : Finset (Word A)) (hF : Characteristic (extendTyping s) L F) :
    ∃ w : PosWord A,w.val∈F ∧ s w=m := by
  classical
  by_contra! hN
  let K := deleted (extendTyping s) L (m : WithOne S)
  have hSub : (F : Set (Word A))⊆K := by
    intro w hw
    refine ⟨hF.1 hw,?_⟩
    change extendTyping s w≠(m : WithOne S)
    intro hW
    have hp : w≠1 := by
      rintro rfl
      exact WithOne.one_ne_coe (map_one (extendTyping s) ▸ hW)
    let W : PosWord A := ⟨w,hp⟩
    have hQ := hN W hw
    apply hQ
    exact WithOne.coe_inj.mp ((extendTyping_pos s W).symm.trans hW)
  have hRec := hF.2 F Finset.Subset.rfl hF.1
  have hSafe := word_soundness_and_coverage hSub (positiveSubst s L m hS)
  obtain ⟨w,hw,he⟩ := hm
  have hW := hSafe.1 (hRec.symm ▸ hw)
  exact hW.2 ((extendTyping_pos s w).trans (congrArg (fun z : S => (z : WithOne S)) he))

omit [Fintype S] [DecidableEq S] [DecidableEq A] in
theorem both_characteristic_must_see (s : PosWord A→ₙ* S) (L : Set (Word A)) (m : S)
    (hm : ∃ w : PosWord A,w.val∈L∧s w=m)
    {op : Set (Word A)→H} {lang : H→Set (Word A)} {F F' : Set (Word A)}
    (hF : CharSample op lang L F)
    (hF' : CharSample op lang (deleted (extendTyping s) L m) F') :
    ∃ w : PosWord A,w.val∈F ∧ s w=m := by
  obtain ⟨w,hw,he⟩ := hm
  obtain ⟨z,hZ,hM⟩ := characteristic_forced (extendTyping s) (m : WithOne S) L
    ⟨w.val,hw,(extendTyping_pos s w).trans (congrArg (fun z : S => (z : WithOne S)) he)⟩ hF hF'
  have hz : z≠1 := by
    rintro rfl
    rw [map_one] at hM
    exact WithOne.one_ne_coe hM
  exact ⟨⟨z,hz⟩,hZ,WithOne.coe_inj.mp ((extendTyping_pos s ⟨z,hz⟩).symm.trans hM)⟩

end P13.DeleteOutputType
