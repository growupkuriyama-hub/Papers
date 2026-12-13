import P13.FrameContexts
import P13.InternalPattern

/-! Corollary 7.2: obtain an actual shared exterior from a successful
marked rule use, then recover a bounded typed tuple from a completion. -/
namespace P13.MCFG
open P11.FixedTyping P13.Completion P13.Lower P13.TupleContext
open FreeMonoid

variable {A N : Type*} {G : Grammar A N}

theorem Uses.locate_frame {X Y : N} {r : Shape A N G.fan X}
    {t : Tree G Y} (h : Uses r t) :
    ∃ (F : TreeFrame G Y X) (u : Tree G X), F.plug u=t := by
  induction h with
  | root hr kids => exact ⟨.hole _,.node r hr kids,rfl⟩
  | @down Y q hr kids i sub ih =>
    obtain ⟨F,u,he⟩ := ih
    refine ⟨.node q hr kids i F,u,?_⟩
    simp only [TreeFrame.plug,he,Function.update_eq_self]

theorem Tree.root_weight {X : N} (t : Tree G X) (h : G.fan X=1) :
    t.weight=(t.eval (Fin.cast h.symm 0)).val.length := by
  change (List.ofFn fun i => (t.eval i).val.length).sum=_
  have hList : (List.ofFn fun i => (t.eval i).val.length)=[(t.eval (Fin.cast h.symm 0)).val.length] := by
    apply List.ext_getElem
    · simp [h]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_singleton]
      apply congrArg (fun i => (t.eval i).val.length)
      apply Fin.ext
      change i=0
      simp only [List.length_ofFn,h] at h₁
      omega
  simp only [hList,List.sum_singleton]

theorem actual_short_exterior (P : CountedMCFG A N)
    {τ : ℕ} (hT : ThicknessLE P.grammar P.start τ) (hGood : P.grammar.Good)
    (hAll : P.UsesAllLabels) (X : N) :
    ∃ E : TupleContext A (P.grammar.fan X),
      E.exteriorLength≤τ ∧ ∀ t : Tree P.grammar X, E.accepts P.lang t.eval := by
  obtain ⟨r,hr⟩ := hAll X
  obtain ⟨t,hUse,hLen⟩ := hT X r hr
  obtain ⟨F,u,he⟩ := hUse.locate_frame
  let i := Fin.cast P.rootFan.symm 0
  have hA : (t.eval i).val.toList≠[] := by
    intro hh
    exact (t.eval i).property ((ofList_toList _).symm.trans (congrArg ofList hh))
  obtain ⟨a,l,ha⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨E,hE⟩ := F.root_context hGood P.rootFan a
  refine ⟨E,?_,fun v => ?_⟩
  · have ha := congrArg FreeMonoid.length (hE u)
    rw [he,length_fill,←Tree.root_weight t P.rootFan] at ha
    omega
  · exact ⟨F.plug v,(hE v).symm⟩

end P13.MCFG

namespace P13.Completion
open P11.FixedTyping P13.TupleContext P13.Observation P13.Lower P13.MCFG

variable {A S : Type*} [Semigroup S]
variable [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

theorem short_internal_classes (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) :
    ∃ c D : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ)
      (_ : Admitted s G τ f h) (X : N)
      (types : Fin (G.grammar.fan X)→S),
      (∃ t : Tree G.grammar X, type s t.eval=types) →
      ∃ y : Tuple A (G.grammar.fan X), type s y=types ∧ totalLength y≤c*(G.g+τ+1)^D ∧
        ∀ t : Tree G.grammar X, type s t.eval=types → typedEquiv s G.lang t.eval y := by
  obtain ⟨c,D,hRep⟩ := internal_representative_of_exterior s hf hfh onto hOK
  refine ⟨c,D,?_⟩
  intro N _ G τ hAdm X types hReal
  obtain ⟨t,hType⟩ := hReal
  obtain ⟨E,hE,hEach⟩ := actual_short_exterior G hAdm.2.2.2.2.1 hAdm.1 hAdm.2.2.1 X
  obtain ⟨y,hy,_,hLen,he⟩ := hRep G τ hAdm (G.grammar.fan_pos X) (hAdm.2.1 X) E hE types
    ⟨t.eval,hType,hEach t⟩
  exact ⟨y,hy,hLen,fun z hZ => he _ hZ (hEach z)⟩

theorem short_root_types (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) :
    ∃ c D : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ),
      Admitted s G τ f h → ∀ e : S,
      (∃ w∈G.lang, extendTyping s w=(e : WithOne S)) →
      ∃ w∈G.lang, extendTyping s w=(e : WithOne S) ∧ w.length≤c*(G.g+τ+1)^D := by
  obtain ⟨c,D,hBound⟩ := completion_poly_of_boundary s s Set.univ onto hf hfh hOK
  refine ⟨c*2^D,D,?_⟩
  intro N _ G τ hAdm e hF
  obtain ⟨w,hw,hV⟩ := hF
  have hReal := (one_slot_iff_type s {e} w).mpr ⟨e,rfl,hV.symm⟩
  obtain ⟨u,hu,hU,hLen⟩ := hBound G τ [.slot {e}] hAdm (fun B _ => Set.mem_univ B) ⟨w,hw,hReal⟩
  obtain ⟨a,ha,hA⟩ := (one_slot_iff_type s {e} u).mp hU
  have he : a=e := Set.mem_singleton_iff.mp ha
  subst a
  refine ⟨u,hu,hA.symm,?_⟩
  change u.length≤c*(G.g+τ+1+1)^D at hLen
  exact hLen.trans ((Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (show G.g+τ+1+1≤2*(G.g+τ+1) by omega) D)).trans_eq
      (by rw [mul_pow,Nat.mul_assoc]))

end P13.Completion
