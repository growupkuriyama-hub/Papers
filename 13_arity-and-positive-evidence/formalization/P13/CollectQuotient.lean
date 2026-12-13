import P13.CollectSharpRegular

/-! Quotient growth follows by mapping short words in the checked
regular codomain onto the short types of distribution classes. -/
namespace P13.Collect

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

def universalClass (s : PosWord A →ₙ* S) (w : Word A) : Set (Word A) :=
  {x | extendTyping s x=extendTyping s w ∧ ∀ L, SubTwo L s → WordDist L x w}

def classesUpTo (s : PosWord A →ₙ* S) (n : ℕ) : Set (Set (Word A)) :=
  universalClass s '' {w | w.length≤n}

theorem universalClass_eq [BEq A] {s : PosWord A →ₙ* S} {x y : Word A}
    (h : Preserves s x y) : universalClass s x=universalClass s y := by
  ext w
  constructor
  · rintro ⟨ht,hd⟩
    exact ⟨ht.trans h.type_eq,fun L hL => (hd L hL).trans (h.dist L hL)⟩
  · rintro ⟨ht,hd⟩
    exact ⟨ht.trans h.type_eq.symm,fun L hL => (hd L hL).trans (h.dist L hL).symm⟩

theorem quotient_one_power_card [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (n : ℕ) :
    let c := blockLength A S
    let k := Fintype.card A^c
    (classesUpTo s n).ncard ≤ Nat.card (Skeleton A c k)*(n+1)^k := by
  let c := blockLength A S
  let k := Fintype.card A^c
  let Y := {w : Word A | w.length≤n ∧ OnePowerShape c k w}
  have hShort : (Set.univ : Set (ShortWord A n)).Finite := Set.toFinite _
  have hF : Y.Finite := (hShort.image Subtype.val).subset
    (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)
  have hsub : classesUpTo s n ⊆ universalClass s '' Y := by
    rintro b ⟨x,hx,rfl⟩
    have hP := normalize_sound s x
    exact ⟨normalize s x,⟨hP.length_eq ▸ hx,normalize_one_power s x⟩,(universalClass_eq hP).symm⟩
  calc
    _ ≤ (universalClass s '' Y).ncard := Set.ncard_le_ncard hsub (hF.image _)
    _ ≤ Y.ncard := Set.ncard_image_le hF
    _ ≤ _ := one_power_card c k n

end P13.Collect
