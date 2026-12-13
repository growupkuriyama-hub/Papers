import P13.BinaryShortHeight
import P13.MCFGRun

/-! Exact epsilon-free product for positive binary CFG parses.
Both directions preserve the literal word and the tree height. -/
namespace P13.OneHole.BinaryRunProduct

open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.MCFG

variable {Q N A : Type*}

abbrev Cell (N Q : Type*) := N×Q×Q

def grammar (G : BinaryCFG N A) (edge : Q → A → Q → Prop) : BinaryCFG (Cell N Q) A where
  initial := Set.univ
  terminal c a := G.terminal c.1 a ∧ edge c.2.1 a c.2.2
  single c d := G.single c.1 d.1 ∧ c.2.1=d.2.1 ∧ d.2.2=c.2.2
  pair c d e := G.pair c.1 d.1 e.1 ∧ c.2.1=d.2.1 ∧ d.2.2=e.2.1 ∧ e.2.2=c.2.2

variable {G : BinaryCFG N A} {edge : Q → A → Q → Prop}

def erase {c : Cell N Q} : Parse (grammar G edge) c→Parse G c.1
  | .leaf h => .leaf h.1
  | .unit h p => .unit h.1 (erase p)
  | .fork h p q => .fork h.1 (erase p) (erase q)

theorem erase_yield {c : Cell N Q} (p : Parse (grammar G edge) c) :
    (erase p).yield=p.yield := by induction p <;> simp [erase,Parse.yield, *]

theorem erase_height {c : Cell N Q} (p : Parse (grammar G edge) c) :
    (erase p).height=p.height := by induction p <;> simp [erase,Parse.height, *]

theorem accepted {c : Cell N Q} (p : Parse (grammar G edge) c) :
    Path edge c.2.1 p.yield c.2.2 := by
  induction p with
  | leaf h => exact .cons h.2 (.nil _)
  | unit h p ih => exact h.2.1.symm ▸ h.2.2 ▸ ih
  | fork h p q ihp ihq =>
    exact h.2.1.symm ▸ h.2.2.2 ▸ ihp.append (h.2.2.1.symm ▸ ihq)

theorem annotate {X : N} (p : Parse G X) {l r : Q} (h : Path edge l p.yield r) :
    ∃ q : Parse (grammar G edge) (X,l,r), q.yield=p.yield ∧ q.height=p.height := by
  induction p generalizing l r with
  | leaf hp =>
    exact ⟨.leaf ⟨hp,h.single⟩,rfl,rfl⟩
  | @unit X Y hp p ih =>
    obtain ⟨q,hq,hh⟩ := ih h
    let out : Parse (grammar G edge) (X,l,r) := .unit (Y:=(Y,l,r)) ⟨hp,rfl,rfl⟩ q
    exact ⟨out,hq,by simp only [out,Parse.height,hh]⟩
  | @fork X Y Z hp p1 p2 ih1 ih2 =>
    obtain ⟨m,h1,h2⟩ := h.split p1.yield p2.yield
    obtain ⟨q1,hy1,hh1⟩ := ih1 h1
    obtain ⟨q2,hy2,hh2⟩ := ih2 h2
    let out : Parse (grammar G edge) (X,l,r) := .fork (Y:=(Y,l,m)) (Z:=(Z,m,r)) ⟨hp,rfl,rfl,rfl⟩ q1 q2
    exact ⟨out,by simp only [out,Parse.yield,hy1,hy2],by simp only [out,Parse.height,hh1,hh2]⟩

/-- Minimize by length and then node count on the labelled
product; forgetting the annotation does not change height. -/
theorem shorter_annotated_parse [Fintype N] [Fintype Q] {X : N} (p : Parse G X)
    {l r : Q} (h : Path edge l p.yield r) :
    ∃ q : Parse G X, Path edge l q.yield r ∧ q.yield.length≤p.yield.length ∧
      q.height≤Fintype.card N*Fintype.card Q^2 := by
  obtain ⟨u,hu,_⟩ := annotate p h
  obtain ⟨v,hv⟩ := exists_parse_length_best u
  refine ⟨erase v,by rw [erase_yield]; exact accepted v,?_,?_⟩
  · rw [erase_yield,←hu]
    exact hv.shortest u
  · rw [erase_height]
    simpa only [Cell,Fintype.card_prod,pow_two,Nat.mul_assoc] using hv.height_le

end P13.OneHole.BinaryRunProduct
