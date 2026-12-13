import P13.BinaryShortHeight
import P13.DiagonalMinimalImage

/-! Step 1 of the diagonal bound. Positivity lets the product
use exactly N·|S| labels, without an empty-word type. -/
namespace P13.OneHole.DiagonalTypedHeight

open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N S : Type*} [Semigroup S] {G : BinaryCFG N A}

def parseWord {X : N} (p : Parse G X) : PosWord A :=
  ⟨FreeMonoid.ofList p.yield,fun h => p.yield_ne_nil (congrArg FreeMonoid.toList h)⟩

def grammar (G : BinaryCFG N A) (s : PosWord A →ₙ* S) : BinaryCFG (N×S) A where
  initial := Set.univ
  terminal c a := G.terminal c.1 a ∧ c.2=s ⟨FreeMonoid.of a,by
    intro h
    have hh := congrArg FreeMonoid.length h
    change 1=0 at hh
    omega⟩
  single x y := G.single x.1 y.1 ∧ x.2=y.2
  pair x y z := G.pair x.1 y.1 z.1 ∧ x.2=y.2*z.2

variable {s : PosWord A →ₙ* S}
def erase {c : N×S} : Parse (grammar G s) c→Parse G c.1
  | .leaf h => .leaf h.1
  | .unit h p => .unit h.1 (erase p)
  | .fork h p q => .fork h.1 (erase p) (erase q)

theorem erase_yield {c : N×S} (q : Parse (grammar G s) c) : (erase q).yield=q.yield := by
  induction q <;> simp [erase,Parse.yield, *]

theorem erase_height {c : N×S} (q : Parse (grammar G s) c) : (erase q).height=q.height := by
  induction q <;> simp [erase,Parse.height, *]

theorem erase_type {c : N×S} (q : Parse (grammar G s) c) : s (parseWord (erase q))=c.2 := by
  induction q with
  | leaf h => exact h.2.symm
  | unit h q ih => exact ih.trans h.2.symm
  | fork h q r ih1 ih2 =>
    have hh : parseWord (erase (.fork h q r))=parseWord (erase q)*parseWord (erase r) := rfl
    rw [hh,map_mul,ih1,ih2,h.2]

theorem annotate {X : N} (p : Parse G X) :
    ∃ q : Parse (grammar G s) (X,s (parseWord p)), q.yield=p.yield := by
  induction p with
  | leaf h => exact ⟨.leaf ⟨h,rfl⟩,rfl⟩
  | @unit X Y h p ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨.unit (Y:=(Y,s (parseWord p))) ⟨h,rfl⟩ r,hr⟩
  | @fork X Y Z h p q ihp ihq =>
    obtain ⟨u,hu⟩ := ihp
    obtain ⟨v,hv⟩ := ihq
    have he : s (parseWord (.fork h p q))=s (parseWord p)*s (parseWord q) :=
      map_mul s (parseWord p) (parseWord q)
    let r : Parse (grammar G s) (X,s (parseWord (.fork h p q))) :=
      .fork (Y:=(Y,s (parseWord p))) (Z:=(Z,s (parseWord q))) ⟨h,he⟩ u v
    exact ⟨r,by simp only [r,Parse.yield,hu,hv]⟩

theorem shortest_typed_parse [Fintype N] [Fintype S] {X : N} (p : Parse G X) :
    ∃ q : Parse G X, q.typedShortest (extendTyping s) ∧ s (parseWord q)=s (parseWord p) ∧
      q.height≤Fintype.card N*Fintype.card S := by
  obtain ⟨u,hu⟩ := annotate (s:=s) p
  obtain ⟨v,hv⟩ := exists_parse_length_best u
  refine ⟨erase v,?_,erase_type v,?_⟩
  · intro r hr
    have he : s (parseWord r)=s (parseWord p) := WithOne.coe_inj.mp
      ((extendTyping_pos s (parseWord r)).symm.trans
        (hr.trans ((extendTyping_pos s (parseWord (erase v))).trans
          (congrArg (fun z : S => (z : WithOne S)) (erase_type v)))))
    obtain ⟨r',hr'⟩ := annotate (s:=s) r
    let rr : Parse (grammar G s) (X,s (parseWord p)) := congrArg (X,·) he ▸ r'
    have hy : rr.yield=r'.yield := by
      have cast_yield {c d : N×S} (hh : c=d) (z : Parse (grammar G s) c) :
          (hh ▸ z : Parse (grammar G s) d).yield=z.yield := by cases hh; rfl
      exact cast_yield (congrArg (X,·) he) r'
    have hShortest := hv.shortest rr
    rwa [hy,hr',←erase_yield] at hShortest
  · rw [erase_height]
    simpa only [Fintype.card_prod] using hv.height_le

end P13.OneHole.DiagonalTypedHeight
