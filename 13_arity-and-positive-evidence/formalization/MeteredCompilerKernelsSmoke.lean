import P13.MeteredPassingNames
import P13.MeteredTestAssembly
import P13.MeteredReducedRows

open P11.FixedTyping P13 P13.MCFG P13.MCFG.TupleLearning P13.MCFG.TupleLearning.Candidates
open P13.MCFG.MeteredCompilerRows

namespace MeteredCompilerKernelsSmoke

local instance : DecidableEq (Word Bool) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

def observer : PosWord Bool →ₙ* Unit := ⟨fun _ => (),fun _ _ => rfl⟩
def datum : Word Bool := FreeMonoid.of true
def other : Word Bool := FreeMonoid.of false

def sources : Fin 0→Fin 1 := Fin.elim0
def destination : Fin 1 := 0

def leaf : Operation Bool 0 sources destination where
  val :=
    { body := fun _ => [.inl true]
      positive := by intro i; simp
      linear := List.Perm.refl [] }
  property := ⟨fun i => Fin.elim0 i,by
    apply (TemplateValidation.nonAdjacent_iff _).mpr
    intro i
    exact List.Chain.nil⟩

def exterior : ContextCode (A:=Bool) 1 := (1,Fin.elim0,1)

#guard (observedPool [datum,datum]).value.length==2
#guard (P13.MeteredBoundedLists.lists [false,true] 2).value.length==7
#guard (Metered.commonTest observer Metered.ordinaryReduce [datum] leaf exterior
  (fun _ => letter true) (fun j => Fin.elim0 j)).value
#guard !(Metered.commonTest observer Metered.ordinaryReduce [datum] leaf exterior
  (fun _ => letter false) (fun j => Fin.elim0 j)).value
#guard !(Metered.commonTest observer Metered.ordinaryReduce [other] leaf exterior
  (fun _ => letter true) (fun j => Fin.elim0 j)).value

def blocks : Finset (Word Bool) := {datum}
def letters : List (↑blocks : Set (Word Bool)) := [⟨datum,Finset.mem_singleton_self _⟩]
#guard ((ordinaryRows (d:=1) (fan:=fun i : Fin 0 => Fin.elim0 i) blocks letters 1).value.length)==1
#guard ((reducedRows sources destination [false,true]).value.length)==2

#guard (Metered.passingNames observer Metered.ordinaryReduce [1,datum] [datum] leaf).value.length==1
#check @TemplateValidation.Metered.validateWork_exact
#check @Metered.commonTest_steps
#check @ordinaryRows_steps
#check @reducedRows_steps
end MeteredCompilerKernelsSmoke
