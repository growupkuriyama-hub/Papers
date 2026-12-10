import KuriyamaMathlib.Families.TemplateCount

/-! Exact finite production set of F_(k+1): all start templates,
the leaf production, and two ordinary productions per positive level. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

abbrev FrameProduction (k : Nat) :=
  FrameNT k × List (MixedSymbol (FrameNT k) Letter)

def ordinaryProduction (k : Nat) (j : Fin k) (b : Bool) : FrameProduction k :=
  (some j.succ, if b then
    [Sum.inr binaryOpen, Sum.inl (some j.castSucc), Sum.inl (some j.castSucc), Sum.inr binaryClose]
    else [Sum.inr unaryOpen, Sum.inl (some j.castSucc), Sum.inr unaryClose])

def frameLeafProduction (k : Nat) : FrameProduction k :=
  (some ⟨0,Nat.succ_pos k⟩,[Sum.inr Letter.leaf])

def nonstartProduction (k : Nat) : Unit ⊕ (Fin k × Bool) → FrameProduction k
  | .inl _ => frameLeafProduction k
  | .inr (j,b) => ordinaryProduction k j b

theorem nonstartProduction_injective (k : Nat) :
    Function.Injective (nonstartProduction k) := by
  intro c d h
  rcases c with u | ⟨i,b⟩ <;> rcases d with v | ⟨j,d⟩
  · cases u
    cases v
    rfl
  · have he := congrArg Prod.fst h
    simp [nonstartProduction,frameLeafProduction,ordinaryProduction] at he
    have hv := congrArg Fin.val he
    change 0 = j.val+1 at hv
    omega
  · have he := congrArg Prod.fst h
    simp [nonstartProduction,frameLeafProduction,ordinaryProduction] at he
  · have he : i.succ = j.succ := Option.some.inj (congrArg Prod.fst h)
    have hij : i = j := Fin.ext (by
      have hv := congrArg Fin.val he
      change i.val+1=j.val+1 at hv
      omega)
    subst j
    cases b <;> cases d <;> simp_all [nonstartProduction,ordinaryProduction]

def ordinaryProductions (k : Nat) : Finset (FrameProduction k) :=
  Finset.univ.map ⟨nonstartProduction k,nonstartProduction_injective k⟩

def startProductions (k : Nat) : Finset (FrameProduction k) :=
  (templateSet (levelLabel k) (k+1)).map
    ⟨fun r => (none,r),fun a b h => congrArg Prod.snd h⟩

def frameProductions (k : Nat) : Finset (FrameProduction k) :=
  ordinaryProductions k ∪ startProductions k

theorem ordinaryProductions_card (k : Nat) : (ordinaryProductions k).card = 1+2*k := by
  rw [ordinaryProductions,Finset.card_map,Finset.card_univ]
  simp [Nat.mul_comm]

theorem startProductions_card (k : Nat) : (startProductions k).card = 2^(k+1)-1 := by
  rw [startProductions,Finset.card_map,templateSet_card]

theorem frameProductions_disjoint (k : Nat) :
    Disjoint (ordinaryProductions k) (startProductions k) := by
  apply Finset.disjoint_left.mpr
  intro p ho hs
  obtain ⟨c,_,hc⟩ := Finset.mem_map.mp ho
  obtain ⟨r,_,hr⟩ := Finset.mem_map.mp hs
  have he : (nonstartProduction k c).1 = (none : FrameNT k) :=
    congrArg Prod.fst (hc.trans hr.symm)
  cases c <;> simp [nonstartProduction,frameLeafProduction,ordinaryProduction] at he

theorem frameProductions_card (k : Nat) :
    (frameProductions k).card = 2^(k+1)+2*(k+1)-2 := by
  rw [frameProductions,Finset.card_union_of_disjoint (frameProductions_disjoint k),
    ordinaryProductions_card,startProductions_card]
  have hp : 0 < (2:Nat)^(k+1) := pow_pos (by decide) _
  omega

theorem nonstartProduction_sound (k : Nat) (c : Unit ⊕ (Fin k × Bool)) :
    frameRules k (nonstartProduction k c).1 (nonstartProduction k c).2 := by
  rcases c with u | ⟨j,b⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · cases b with
    | false => exact Or.inr ⟨j.castSucc,rfl,Or.inl rfl⟩
    | true => exact Or.inr ⟨j.castSucc,rfl,Or.inr rfl⟩

theorem frameProductions_iff (k : Nat) (A : FrameNT k)
    (rhs : List (MixedSymbol (FrameNT k) Letter)) :
    (A,rhs) ∈ frameProductions k ↔ frameRules k A rhs := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨c,_,he⟩ := Finset.mem_map.mp h
      have hs := nonstartProduction_sound k c
      change nonstartProduction k c = (A,rhs) at he
      rw [he] at hs
      exact hs
    · obtain ⟨r,hr,he⟩ := Finset.mem_map.mp h
      have hs := (mem_templateSet (levelLabel k) (k+1) r).mp hr
      have ht : frameRules k none r := hs
      change (none,r) = (A,rhs) at he
      have ha : none = A := congrArg Prod.fst he
      have hb : r = rhs := congrArg Prod.snd he
      subst A
      subst rhs
      exact ht
  · intro h
    cases A with
    | none =>
      apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨rhs,(mem_templateSet _ _ _).mpr h,rfl⟩
    | some A =>
      apply Finset.mem_union_left
      change lowerFrameRules k A rhs at h
      rcases h with ⟨ha,rfl⟩ | ⟨B,ha,hr⟩
      · have he : (⟨0,Nat.succ_pos k⟩ : Fin (k+1)) = A := Fin.ext ha.symm
        exact Finset.mem_map.mpr ⟨Sum.inl (),Finset.mem_univ _,
          by simp [nonstartProduction,frameLeafProduction,he]⟩
      · let j : Fin k := ⟨B.val,by have hh := A.isLt; omega⟩
        have hA : j.succ = A := Fin.ext (by exact ha.symm)
        have hB : j.castSucc = B := Fin.ext rfl
        rcases hr with rfl | rfl
        · exact Finset.mem_map.mpr ⟨Sum.inr (j,false),Finset.mem_univ _,
            by simp [nonstartProduction,ordinaryProduction,hA,hB]⟩
        · exact Finset.mem_map.mpr ⟨Sum.inr (j,true),Finset.mem_univ _,
            by simp [nonstartProduction,ordinaryProduction,hA,hB]⟩

theorem frameRules_exact_rhs_bound (k : Nat) (A : FrameNT k)
    (rhs : List (MixedSymbol (FrameNT k) Letter)) (h : frameRules k A rhs) :
    rhs.length ≤ 3*(k+1) := by
  cases k with
  | zero =>
    cases A with
    | none => exact (show FirstMarkTemplate (levelLabel 0) 1 rhs from h).length_bound
    | some A =>
      change lowerFrameRules 0 A rhs at h
      rcases h with ⟨_,rfl⟩ | ⟨B,hAB,_⟩
      · simp
      · have hh := A.isLt
        omega
  | succ k =>
    have hh := frameRules_rhs_bound (k+1) A rhs h
    have he : max 4 (3*(k+1+1)) = 3*(k+1+1) := max_eq_right (by omega)
    rwa [he] at hh

theorem frameRules_rhs_attained (k : Nat) :
    ∃ A rhs, frameRules k A rhs ∧ rhs.length = 3*(k+1) := by
  obtain ⟨r,h,hl⟩ := template_max_attained (levelLabel k) k
  exact ⟨none,r,h,hl⟩

end KuriyamaMathlib.BracketedDoubling
