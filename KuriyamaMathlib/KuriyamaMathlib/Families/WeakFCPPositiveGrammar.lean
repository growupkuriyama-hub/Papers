import KuriyamaMathlib.Families.WeakFCPWitness
import KuriyamaMathlib.CFG.TerminalWrapping

/-! Exact positive witness grammar in the appendix of Paper 09:
Kanazawa--Yoshinaka 2017 Lemma 8, extended by Lemma 12, with
the single additional production S1 -> @. The twelve nonterminal
languages and proposed at-most-two frames are recorded separately.
No closure or language equality is assumed. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

inductive PositiveNT
  | S1 | Q | F | H | E | C | J | S2 | S3 | T | U | S45
  deriving DecidableEq, Fintype, Repr
open PositiveNT

def positiveRhs : PositiveNT → Finset (List (MixedSymbol PositiveNT Letter))
  | S1 => {[Sum.inr dollar], [Sum.inr atSign],
      wrapRhs S1 [a] [a], wrapRhs S1 [b] [b], wrapRhs S1 [hash] []}
  | Q => {[], [Sum.inr a, Sum.inl Q, Sum.inr b, Sum.inl Q],
      [Sum.inr b, Sum.inl Q, Sum.inr a, Sum.inl Q]}
  | F => {wrapRhs Q [] [hash], wrapRhs F [] [a],
      wrapRhs F [] [b], wrapRhs F [] [hash]}
  | H => {[], wrapRhs H [c] [d]}
  | E => {[], wrapRhs E [] [e]}
  | C => {[], wrapRhs C [c] []}
  | J => {[], wrapRhs J [d] [e]}
  | S2 => {[Sum.inl H,Sum.inl E], [Sum.inl F,Sum.inl S2],
      [Sum.inl Q,Sum.inl S2], wrapRhs S2 [a] [],
      wrapRhs S2 [] [a], wrapRhs S2 [] [b]}
  | S3 => {[Sum.inl C,Sum.inl J], [Sum.inl F,Sum.inl S3],
      [Sum.inl Q,Sum.inl S3], wrapRhs S3 [b] [],
      wrapRhs S3 [] [a], wrapRhs S3 [] [b]}
  | T => {[], wrapRhs T [] [a], wrapRhs T [] [b]}
  | U => {[Sum.inl E,Sum.inr e,Sum.inl T],
      [Sum.inl T,Sum.inr c,Sum.inl C], wrapRhs U [e] [c]}
  | S45 => {[Sum.inr dollar,Sum.inl T,Sum.inl C,Sum.inr percent],
      [Sum.inl H,Sum.inl U,Sum.inr percent],
      wrapRhs S45 [a] [],wrapRhs S45 [b] [],
      wrapRhs S45 [hash] [],wrapRhs S45 [] [f]}

def positiveRules : MixedRules PositiveNT Letter := fun A rhs => rhs ∈ positiveRhs A
def positiveInitial : Set PositiveNT := {S1,S2,S3,S45}

def Balanced : Set (Word Letter) := {w | w∈V0 ∧ w.count a=w.count b}
def positiveYield : PositiveNT → Set (Word Letter)
  | S1 => L1∪L1at
  | Q => Balanced
  | F => {w | ∃ u∈Balanced, ∃ v∈V, w=u++[hash]++v}
  | H => {w | ∃ i : Nat, w=powWord c i++powWord d i}
  | E => {w | ∃ i : Nat, w=powWord e i}
  | C => {w | ∃ i : Nat, w=powWord c i}
  | J => {w | ∃ i : Nat, w=powWord d i++powWord e i}
  | S2 => L2
  | S3 => L3
  | T => V0
  | U => {w | ∃ z∈V0, ∃ j k : Nat, j≠k ∧ w=powWord e j++z++powWord c k}
  | S45 => L4∪L5

def positiveFrames : PositiveNT → Finset (Context Letter)
  | S1 => {([a,hash],[a]),([b,hash],[b])}
  | Q => {([],[hash,c,d]),([a],[b,hash,d,e])}
  | F => {([],[c,d]),([],[a,d,e])}
  | H => {([a,hash,c],[d])}
  | E => {([a,hash,c,d],[e])}
  | C => {([b,hash,c],[d,e])}
  | J => {([b,hash,d],[e])}
  | S2 => {([],[]),([a,hash],[b])}
  | S3 => {([],[]),([b,hash],[a])}
  | T => {([dollar],[a,percent])}
  | U => {([e],[c,percent])}
  | S45 => {([],[f])}

theorem positiveRules_finite : FiniteRulePresentation positiveRules := by
  classical
  refine ⟨(Finset.univ : Finset PositiveNT).biUnion
    (fun A => (positiveRhs A).image (fun r => (A,r))),?_⟩
  intro A rhs
  constructor
  · intro h
    obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hB
    have h₁ : B=A := congrArg Prod.fst he
    have h₂ : r=rhs := congrArg Prod.snd he
    subst B
    subst r
    exact hr
  · intro h
    exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,Finset.mem_image.mpr ⟨rhs,h,rfl⟩⟩

theorem positiveFrames_card (A : PositiveNT) : (positiveFrames A).card≤2 := by
  cases A <;> decide

theorem positiveYield_initial :
    (⋃ A∈positiveInitial, positiveYield A) = Lplus := by
  ext w
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨A,hA,hw⟩
    simp only [positiveInitial,Set.mem_insert_iff,Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · change w∈L1∪L1at at hw
      rcases hw with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hw))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hw)))
    · change w∈L4∪L5 at hw
      rcases hw with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
  · intro hw
    change w∈((((L1∪L2)∪L3)∪L4)∪L5)∪L1at at hw
    rcases hw with ((((h | h) | h) | h) | h) | h
    · exact ⟨S1,by simp [positiveInitial],Or.inl h⟩
    · exact ⟨S2,by simp [positiveInitial],h⟩
    · exact ⟨S3,by simp [positiveInitial],h⟩
    · exact ⟨S45,by simp [positiveInitial],Or.inl h⟩
    · exact ⟨S45,by simp [positiveInitial],Or.inr h⟩
    · exact ⟨S1,by simp [positiveInitial],Or.inr h⟩

end KuriyamaMathlib.WeakFCPWitness
