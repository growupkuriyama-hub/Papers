import P11.PruneAddressSound
import P11.AddressChartBudget

open P11 P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def ground : Tree := .node 4 [.node 2 [], .node 0 []]
private def cropped : Tree := .node 4 [parameter 1,parameter 0]

example : cropped ∈ fragmentChoices 2 ground := by decide
example : cropped ∉ fragmentChoices 1 ground := by decide
example : (⟨cropped,by decide⟩ : RankValue 2) ∈ rankedFragmentChoices 2 2 ground := by decide
example : parameter 0 ∈ contextCover ground 1 := by decide
example : Fragment 1 (parameter 0) ground :=
  contextCover_fragment (by decide)

-- The two finite rule sorts are real indices, even though only the
-- ground sort is observed in this executable chart example.
private def B (_ : Fin 2) : Type := Unit
private def h (i : Fin 2) (_ : RankValue i.val) : B i := ()
private def N (_ : Fin 2) : Type := Unit
private instance (i : Fin 2) : DecidableEq (N i) := inferInstanceAs (DecidableEq Unit)
private def ranks (n : Nat) : Option Nat := if n = 0 then some 0 else none
private def a : RankValue 0 := ⟨.node 0 [],by decide⟩
private def b : RankValue 0 := ⟨.node 2 [],by decide⟩
private def one : RankValue 1 := ⟨parameter 0,by decide⟩
private def const (i : Fin 2) (x : RankValue i.val) : RankedOp (k := 1) h :=
  ⟨0,Fin.elim0,i,fun _ => x,fun _ => (),fun _ => rfl⟩
private def ra : Rule h N := ⟨const 0 a, (), Fin.elim0⟩
private def rw : Rule h N := ⟨const 1 one, (), Fin.elim0⟩
private def G : Grammar h N 0 := ⟨{r | r=ra ∨ r=rw},{()}⟩

private def finite : G.FinitePresentation where
  sorts := [0,1]
  allSorts := by
    intro s
    have hs := s.isLt
    by_cases he : s.val=0
    · have h : s=(0:Fin 2) := Fin.ext he
      simp [h]
    · have h : s=(1:Fin 2) := Fin.ext (by change s.val=1; omega)
      simp [h]
  nts := fun _ => [()]
  allNts := by intro i x; cases x; simp
  rules := [⟨ra,Or.inl rfl⟩,⟨rw,Or.inr rfl⟩]
  allRules := by
    rintro ⟨r,hr⟩
    rcases hr with rfl | rfl <;> simp
  starts := [⟨(),rfl⟩]
  allStarts := by rintro ⟨x,_⟩; cases x; simp

private def present (r : Rule h N) (hr : r ∈ G.rules) : RankedOp.Presentation r.op := by
  -- The presentation is executable. The set-membership disjunction is
  -- eliminated only into a proof of semantic agreement.
  refine ⟨if r.op.out.val = 0 then Outer.term 0 [] else Outer.param 0, ?_⟩
  rcases hr with rfl | rfl <;> intro xs <;> rfl

private def sources : GrammarSources G ranks where
  presentation := present
  ready := by rintro ⟨r,h,ys⟩; rcases h with rfl | rfl <;> exact (by first | exact ⟨rfl,True.intro⟩ | exact True.intro)
  profile := by rintro ⟨r,h,ys⟩; rcases h with rfl | rfl <;> exact List.Perm.refl _
  output := by rintro ⟨r,h,ys⟩; rcases h with rfl | rfl <;> exact List.Perm.refl _

example : (finite.compile (sources.cover a)).run = true := by native_decide
example : (finite.compile (sources.cover b)).run = false := by native_decide
example : a ∈ G.lang :=
  (sources.compile_source_grammar finite a).mp (by native_decide)

example : cropped ∈ contextCoverOfRank ground 2 2 := by decide
example : (⟨cropped,by decide⟩ : RankValue 2) ∈ rankedAddressChoices 2 2 ground :=
  (rankedAddressChoices_exact (by decide : 2 ≤ 2) ground _).mpr
    ((rankedFragmentChoices_exact 2 2 ground _).mp (by decide))
example : (⟨parameter 0,by decide⟩ : RankValue 1) ∈
    rankedAddressChoices 1 1 (parameter 0) :=
  (rankedAddressChoices_exact (by decide : 1 ≤ 1) _ _).mpr (Fragment.of_subtree (.refl _))
example : (finite.compile (sources.addressCover a)).run = true := by native_decide
example : (finite.compile (sources.addressCover b)).run = false := by native_decide
example : a ∈ G.lang :=
  (sources.compile_address_grammar finite a).mp (by native_decide)
