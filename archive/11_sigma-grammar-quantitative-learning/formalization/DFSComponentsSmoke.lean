import P11.DFSComponentStore

namespace P11.GraphDFS.ComponentSmoke

private def adj (p : Bool) : List Bool := if p then [] else [true]
private def rev (p : Bool) : List Bool := if p then [false] else []

private theorem H (x y : Bool) : Arc rev x y ↔ Arc adj y x := by
  cases x <;> cases y <;> simp [Arc,adj,rev]

private theorem noBack : ¬ Path adj true false := by
  have hh : ∀ x, Path adj true x → x = true := by
    intro x hx
    induction hx with
    | refl => rfl
    | tail _ h ih =>
      subst_vars
      simp [Arc,adj] at h
  intro h
  cases hh _ h

-- A crossing arc does not justify combining its two vertices.
example : ∃ out C, Blocks adj out C ∧ assign C false ≠ assign C true := by
  obtain ⟨_,_,_,out,_,_,C,_,r₂,hC,all,_⟩ :=
    two_pass_components H [false,true] (fun b => by cases b <;> simp)
  exact ⟨out,C,hC,fun he => noBack ((hC.assign_iff all r₂.nodup _ _).mp he).2⟩

end P11.GraphDFS.ComponentSmoke
