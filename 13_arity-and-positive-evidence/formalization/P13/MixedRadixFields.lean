import P13.PhysicalDiagnosticOrdinal

/-! A reusable inverse for any finite list of mixed-radix fields.
The diagnostic vertex decoder needs eight remainders and a final
three-valued quotient; their order is fixed by the existing codec. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.PhysicalAdapter

def assembleDigits : List (ℕ×ℕ)→ℕ→ℕ
  | [],h => h
  | (r,v)::ds,h => v+r*assembleDigits ds h

def splitDigits : List ℕ→ℕ→List ℕ×ℕ
  | [],v => ([],v)
  | r::rs,v =>
    let (low,high) := splitDigits rs (v/r)
    (v%r::low,high)

theorem split_assemble_digits (ps : List (ℕ×ℕ)) (hi : ℕ)
    (h : ∀ t∈ps,t.2<t.1) :
    splitDigits (ps.map Prod.fst) (assembleDigits ps hi)=(ps.map Prod.snd,hi) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨r,v⟩ := p
    obtain ⟨hR,hQ⟩ := quotient_remainder_radix r v (assembleDigits ps hi)
      (h (r,v) (by simp))
    change (let (lo,high) := splitDigits (ps.map Prod.fst) ((v+r*assembleDigits ps hi)/r)
      ((v+r*assembleDigits ps hi)%r::lo,high))=(v::ps.map Prod.snd,hi)
    rw [hR,hQ,ih (fun t ht => h t (.tail _ ht))]

def vertexRadices (n m b : ℕ) : List ℕ := [b+1,n,n,m,m,n,n,n]

theorem running_rank_split {n m b : ℕ} (phase : Fin 3) (p q z : Fin n) (a r : Fin m)
    (x y : Fin n) (fuel : Fin (b+1)) :
    splitDigits (vertexRadices n m b) ((runningRank phase p q z a r x y fuel).val-2)=
      ([fuel.val,y.val,x.val,r.val,a.val,z.val,q.val,p.val],phase.val) := by
  let ds : List (ℕ×ℕ) := [(b+1,fuel.val),(n,y.val),(n,x.val),(m,r.val),(m,a.val),(n,z.val),(n,q.val),(n,p.val)]
  have hDigits : ∀ t∈ds,t.2<t.1 := by
    intro t ht
    simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fuel.isLt
    · exact y.isLt
    · exact x.isLt
    · exact r.isLt
    · exact a.isLt
    · exact z.isLt
    · exact q.isLt
    · exact p.isLt
  have hEq : (runningRank phase p q z a r x y fuel).val-2=assembleDigits ds phase.val := by
    rw [running_rank_value]
    dsimp only [ds,assembleDigits]
    omega
  rw [hEq]
  exact split_assemble_digits ds phase.val hDigits

end P13.Diagnostics.Indexed.TransitionTape
