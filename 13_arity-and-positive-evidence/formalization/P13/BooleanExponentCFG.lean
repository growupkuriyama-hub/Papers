import P13.BooleanExponents
import P13.BooleanAnnotatedSemantics
import P13.BooleanExecutableCounter
import P13.MCFGFiniteDecoration
import P13.MCFGMaterializedProduct

/-! Build a finite family of ordinary CFGs whose joint Parikh
images are exactly the exponent set of the original MCFG on the
given bounded expression. One CFG is built per final boundary. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.Lower P13.MCFG P13.MCFG.ParikhShadow

variable {A N : Type*} {n : ℕ} [DecidableEq A] [DecidableEq N] [Fintype A]
variable (u : Fin n→PosWord A) (G : CountedMCFG A N)

def productGrammar (b q : Fin (n+1)) :=
  Materialized.counted (decoratedEdge u) (ErasedPath.counted Prod.fst (B:=EdgeLetter A n) G)
    (boundaryPair u G b q)

def exponentCFG (b q : Fin (n+1)) := shadow (productGrammar u G b q)

def emittedWeight (z : EdgeLetter A n) (j : Fin n) : ℕ :=
  if z.2=some j then 1 else 0

omit [DecidableEq A] [DecidableEq N] [Fintype A] in
theorem emittedWeight_count (z : List (EdgeLetter A n)) (j : Fin n) :
    ((z.map fun a => emittedWeight a j).sum)=(z.filterMap Prod.snd).count j := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    simp only [emittedWeight] at ih
    rcases a with ⟨a,e⟩
    cases e with
    | none => simp [emittedWeight,ih]
    | some b => by_cases he : b=j <;> simp [emittedWeight,he,ih,Nat.add_comm]

theorem product_language (b q : Fin (n+1)) (z : List (EdgeLetter A n)) :
    FreeMonoid.ofList z ∈ (productGrammar u G b q).lang ↔
      ∃ t : BlockTree u G b q, blockYield u G t=z := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨t',he⟩ := Materialized.decode_tree _ _ t
    refine ⟨t',?_⟩
    change (t'.eval (root G)).val.toList=z
    rw [congrFun he (root G)]
    exact congrArg FreeMonoid.toList ht
  · rintro ⟨t,ht⟩
    obtain ⟨t',he⟩ := Materialized.encode_tree _ _ t
    refine ⟨t',?_⟩
    apply FreeMonoid.toList.injective
    change (t'.eval (root G)).val.toList=z
    exact (congrArg (fun (t : Tuple (EdgeLetter A n) _) => (t (root G)).val.toList) he).trans ht

theorem exponent_cfg_exact (v : Fin n→ℕ) :
    exponentWord u v∈G.lang ↔ ∃ last : Fin (n+1), ∃ z∈(exponentCFG u G 0 last).lang,
      ∀ j, wordWeight (fun a => emittedWeight a j) z=v j := by
  constructor
  · intro h
    obtain ⟨last,t,_,hIdx⟩ := (block_tree_indices u G 0 (catBlocks u (exponents v)) (exponents v)).mpr
      ⟨h,exponent_sorted v,rfl⟩
    let w := FreeMonoid.ofList (blockYield u G t)
    have hw := (product_language u G 0 last (blockYield u G t)).mpr ⟨t,rfl⟩
    have hVec : (fun z j => wordWeight (fun a => emittedWeight a j) z) w=v := by
      funext j
      simp only [w,wordWeight,FreeMonoid.toList_ofList,emittedWeight_count,hIdx,exponent_count]
    have hS := shadow_joint_parikh (productGrammar u G 0 last) emittedWeight
    have hMem : v ∈ (fun z j => wordWeight (fun a => emittedWeight a j) z) '' (exponentCFG u G 0 last).lang := by
      rw [exponentCFG,hS]
      exact ⟨w,hw,hVec⟩
    obtain ⟨z,hz,hV⟩ := hMem
    exact ⟨last,z,hz,congrFun hV⟩
  · rintro ⟨last,z,hz,hV⟩
    have hS := shadow_joint_parikh (productGrammar u G 0 last) emittedWeight
    have hMem : v ∈ (fun z j => wordWeight (fun a => emittedWeight a j) z) '' (productGrammar u G 0 last).lang := by
      rw [←hS]
      exact ⟨z,hz,funext hV⟩
    obtain ⟨w,hw,hVw⟩ := hMem
    obtain ⟨t,hT⟩ := (product_language u G 0 last w.toList).mp (by simpa only [FreeMonoid.ofList_toList] using hw)
    let u0 := (blockYield u G t).map Prod.fst
    let li := (blockYield u G t).filterMap Prod.snd
    obtain ⟨hL,hOrd,hU⟩ := (block_tree_indices u G 0 u0 li).mp ⟨last,t,rfl,rfl⟩
    have hCount (j : Fin n) : li.count j=v j := by
      rw [show li.count j=wordWeight (fun a => emittedWeight a j) w by
        unfold li wordWeight
        rw [←emittedWeight_count,hT]]
      exact congrFun hVw j
    rw [exact_exponents hOrd hCount] at hU
    change FreeMonoid.ofList (catBlocks u (exponents v))∈G.lang
    rw [←hU]
    exact hL

end P13.BooleanComparison
