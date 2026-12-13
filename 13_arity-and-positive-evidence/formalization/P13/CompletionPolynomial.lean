import P13.CountedMCFGSize
import P13.GeneralOneHoleCompletion
import P13.MultiCompletion

/-! Close the explicit one- and many-hole length bounds under
addition, multiplication and fixed powers. The degree and coefficient
depend on the observer data and the fan-out cap, not grammar rank. -/
namespace P13.Completion
open P11.FixedTyping P13.Lower P13.MCFG P13.Observation P13.OriginalThickness
open P13.TupleContext

def Poly (F : ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ n, F n≤c*(n+1)^d

namespace Poly
theorem ident : Poly id := ⟨1,1,fun n => by simp⟩
theorem const (c : ℕ) : Poly (fun _ => c) := ⟨c,0,fun _ => by simp⟩
theorem add {F G : ℕ→ℕ} (hf : Poly F) (hg : Poly G) : Poly (fun n => F n+G n) := by
  obtain ⟨c,d,hc⟩ := hf
  obtain ⟨e,f,he⟩ := hg
  refine ⟨c+e,max d f,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((hc n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
    ((he n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))))
theorem mul {F G : ℕ→ℕ} (hf : Poly F) (hg : Poly G) : Poly (fun n => F n*G n) := by
  obtain ⟨c,d,hc⟩ := hf
  obtain ⟨e,f,he⟩ := hg
  refine ⟨c*e,d+f,fun n => ?_⟩
  exact (Nat.mul_le_mul (hc n) (he n)).trans_eq (by rw [pow_add]; ac_rfl)
theorem pow {F : ℕ→ℕ} (hf : Poly F) (k : ℕ) : Poly (fun n => F n^k) := by
  obtain ⟨c,d,hc⟩ := hf
  refine ⟨c^k,d*k,fun n => ?_⟩
  exact (Nat.pow_le_pow_left (hc n) k).trans_eq (by rw [mul_pow,pow_mul])
end Poly

variable {A S T : Type*} [Semigroup S] [Semigroup T]
variable [Fintype A] [Fintype S] [Fintype T] [DecidableEq A]

noncomputable def oneBound (S T : Type*) [Fintype S] [Fintype T] [Semigroup S]
    (U g thick m : ℕ) : ℕ :=
  let B := 8*g
  let q := 1+m*(Fintype.card T+1)
  let h := B*q^2
  let H := (2*h+1)*thick
  let P := (2*h+1+B)*thick
  m*(1+U*(H+1+(B^2*P^2)^(P13.OneHole.allImageRanks S).card))

omit [Semigroup T] in
theorem oneBound_monotone (U : ℕ) {g g' T₀ T₁ m m' : ℕ}
    (hg : g≤g') (ht : T₀≤T₁) (hm : m≤m') :
    oneBound S T U g T₀ m≤oneBound S T U g' T₁ m' := by
  unfold oneBound
  dsimp only
  gcongr

omit [Semigroup T] in
private theorem oneBound_poly (U : ℕ) :
    Poly (fun n => oneBound S T U n n n) := by
  unfold oneBound
  dsimp only
  have B : Poly (fun n => 8*n) := Poly.mul (Poly.const _) Poly.ident
  have q : Poly (fun n => 1+n*(Fintype.card T+1)) :=
    Poly.add (Poly.const _) (Poly.mul Poly.ident (Poly.const _))
  have h : Poly (fun n => (8*n)*(1+n*(Fintype.card T+1))^2) := Poly.mul B (q.pow _)
  have H := ((Poly.mul (Poly.const 2) h).add (Poly.const 1))
  have P := H.add B
  exact Poly.ident.mul ((Poly.const 1).add ((Poly.const U).mul
    (((H.mul Poly.ident).add (Poly.const 1)).add (((B.pow 2).mul ((P.mul Poly.ident).pow 2)).pow _))))

omit [Semigroup S] [Semigroup T] [DecidableEq A] in
theorem multiCompletionBound_monotone (ρ f : ℕ) {n n' r r' thick thick' m m' : ℕ}
    (hn : n≤n') (hr : r≤r') (ht : thick≤thick') (hm : m≤m') :
    multiCompletionBound A S T ρ f n r thick m≤multiCompletionBound A S T ρ f n' r' thick' m' := by
  unfold multiCompletionBound completionRecords
  dsimp only
  gcongr

omit [Semigroup S] [Semigroup T] [DecidableEq A] in
private theorem multiBound_poly (ρ f : ℕ) :
    Poly (fun n => multiCompletionBound A S T ρ f n n n n) := by
  unfold multiCompletionBound completionRecords
  dsimp only
  let c := blockLength A (S×T)
  let k := Fintype.card A^c
  let D := c*ρ
  let K := Nat.card (Collect.Skeleton A c k)
  have q : Poly (fun n => 1+n*(Fintype.card T+1)) :=
    Poly.add (Poly.const _) (Poly.mul Poly.ident (Poly.const _))
  have H := Poly.ident.mul (q.pow (2*f))
  have M := H.mul Poly.ident
  have R := ((M.add ((Poly.const (3*D)).mul (M.add (Poly.const f)))).add (Poly.const 1)).pow k
  have records := ((Poly.const K).mul R).pow f
  exact (((Poly.ident.mul (Poly.const (1+6*(3*Fintype.card A^c+1)*D))).mul H).mul
    Poly.ident).mul ((Poly.const 1).add (Poly.ident.mul records))
end P13.Completion

namespace P13.Completion
open P11.FixedTyping P13.Lower P13.MCFG P13.Observation P13.OriginalThickness
open P13.TupleContext

variable {A S T : Type*} [Semigroup S] [Semigroup T]
variable [Fintype A] [Fintype S] [Fintype T] [DecidableEq A]

/-- The full presentation promise in the manuscript. A thickness
upper bound is quantified; taking the least such positive upper
bound recovers the manuscript's rule thickness. -/
def Admitted (s : PosWord A →ₙ* S) {N : Type*}
    (G : CountedMCFG A N) (τ f h : ℕ) : Prop :=
  G.grammar.Good ∧ (∀ X, G.grammar.fan X≤f) ∧ G.UsesAllLabels ∧
    0<τ ∧ ThicknessLE G.grammar G.start τ ∧ SubUpTo s G.lang h

def PolynomialCompletion (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (C : Tests T) (f h : ℕ) : Prop :=
  ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ)
    (p : List (Atom A T)), Admitted s G τ f h → FamilyCovered C p →
    (∃ w∈G.lang, Realizes t p w) →
    ∃ w∈G.lang, Realizes t p w ∧ w.length≤c*(G.g+τ+p.length+1)^d

omit [Fintype A] [DecidableEq A] in
private theorem marked_productive {N : Type*} {G : Grammar A N} {X Y : N}
    {r : Shape A N G.fan X} {t : Tree G Y} (p : MCFG.Uses r t) : Nonempty (Tree G X) := by
  induction p with
  | root h kids => exact ⟨.node r h kids⟩
  | down _ _ ih => exact ih

theorem completion_poly_of_boundary [DecidableEq S] [DecidableEq T]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T)
    (onto : Function.Surjective t) {f h : ℕ} (hf : 0<f) (hfh : f≤h)
    (hOK : 2≤h ∨ RestrictedFibreCondition C t) : PolynomialCompletion s t C f h := by
  classical
  by_cases h₂ : 2≤h
  · obtain ⟨ρ,hρ,hs,ht⟩ := exists_uniform_joint s t
    obtain ⟨c,d,hd⟩ := multiBound_poly (A:=A) (S:=S) (T:=T) ρ f
    refine ⟨c,d,?_⟩
    intro N _ G τ p hAdm hC hF
    obtain ⟨hGood,hFan,hAll,hT0,hT,hSub⟩ := hAdm
    have productive (X : N) : Nonempty (Tree G.grammar X) := by
      obtain ⟨r,hr⟩ := hAll X
      obtain ⟨t,hu,_⟩ := hT X r hr
      exact marked_productive hu
    obtain ⟨plan⟩ := ShortPlan.exists_of_productive productive
    let feasible (k : ℕ) := ∃ w∈G.lang, Realizes t p w ∧ w.length=k
    have hFeas : ∃ k, feasible k := by
      obtain ⟨w,hw,hwR⟩ := hF
      exact ⟨w.length,w,hw,hwR,rfl⟩
    obtain ⟨w,hw,hwR,hwL⟩ := Nat.find_spec hFeas
    have hMin : Shortest t G.lang p w := by
      refine ⟨?_,hw,hwR,?_⟩
      · obtain ⟨tr,hr⟩ := hw
        exact hr ▸ (tr.eval (Fin.cast G.rootFan.symm 0)).property
      · intro u _ hu hr
        rw [hwL]
        exact Nat.find_min' hFeas ⟨u,hu,hr,rfl⟩
    have hLength := shortest_multi_completion_bound G.rootFan plan s t hGood τ f G.g h
      hT G.rank_le hFan h₂ hfh hSub ρ hρ hs ht hMin
    let n := G.g+τ+p.length
    have ha : Fintype.card N≤n := G.card_le.trans (by omega)
    have hb : G.g≤n := by omega
    have hc : τ≤n := by omega
    have he : p.length≤n := by omega
    exact ⟨w,hw,hwR,hLength.trans
      ((multiCompletionBound_monotone (A:=A) (S:=S) (T:=T) ρ f ha hb hc he).trans (hd n))⟩
  · have hh : h=1 := by omega
    have he : f=1 := by omega
    subst h f
    have hF : RestrictedFibreCondition C t := hOK.resolve_left h₂
    obtain ⟨U,bound⟩ := general_one_completion_bound s t onto C hF
    obtain ⟨c,d,hd⟩ := oneBound_poly (S:=S) (T:=T) U
    refine ⟨c,d,?_⟩
    intro N _ G τ p hAdm hC hFeas
    obtain ⟨_,hFan,_,hT0,hT,hSub⟩ := hAdm
    have hFan' (X : N) : G.grammar.fan X=1 := by
      have h₁ := G.grammar.fan_pos X
      have h₂ := hFan X
      omega
    let K := FanOneProjection.cfg G hFan'
    have hLang : K.lang=G.lang := FanOneProjection.cfg_lang G hFan'
    have hS : SubOne K.lang s := (subUpTo_one_iff s K.lang).mp (hLang.symm ▸ hSub)
    obtain ⟨w,hw,hR,hL⟩ := bound K hS (FanOneProjection.cfg_thickness G hFan' hT hT0) p
      hC (hLang.symm ▸ hFeas)
    change w.length≤oneBound S T U K.presentationSize τ p.length at hL
    let n := G.g+τ+p.length
    have ha : K.presentationSize≤n := (FanOneProjection.cfg_size G hFan').trans (by omega)
    have hb : τ≤n := by omega
    have hc : p.length≤n := by omega
    exact ⟨w,hLang ▸ hw,hR,hL.trans ((oneBound_monotone (S:=S) (T:=T) U ha hb hc).trans (hd n))⟩

end P13.Completion
