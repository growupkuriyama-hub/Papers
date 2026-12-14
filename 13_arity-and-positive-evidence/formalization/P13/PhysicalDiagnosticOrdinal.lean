import P13.DiagnosticSupport.TransitionConfigurationOutput
import P13.PackedOrdinalArithmetic

/-! Exact arithmetic on the ordinal of the diagnostic pair-walk
vertex. The two external codes and each running field agree with
the existing indexed virtual graph, not a new indexing scheme. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.PhysicalAdapter

private def productCode {u v : ℕ} {X Y : Type*} (f : Fin u ≃ X) (g : Fin v ≃ Y) :
    Fin (u*v)≃X×Y :=
  finProdFinEquiv.symm.trans (f.prodCongr g)

private theorem productCode_pair {u v : ℕ} {X Y : Type*} (f : Fin u≃X) (g : Fin v≃Y)
    (a : Fin u) (b : Fin v) : productCode f g (finProdFinEquiv (a,b))=(f a,g b) := by
  change (f.prodCongr g) (finProdFinEquiv.symm (finProdFinEquiv (a,b)))=_
  rw [Equiv.symm_apply_apply]
  rfl

private def optionCode {u : ℕ} {X : Type*} (f : Fin u≃X) : Fin (u+1)≃Option X :=
  (finSuccEquiv u).trans f.optionCongr

private theorem optionCode_succ {u : ℕ} {X : Type*} (f : Fin u≃X) (j : Fin u) :
    optionCode f j.succ=some (f j) := by
  change f.optionCongr (finSuccEquiv u j.succ)=_
  rw [finSuccEquiv_succ]
  rfl

private def decodedTicket (n m : ℕ) : Fin (ticketWidth n m)≃Ticket (Fin n) (Fin m) :=
  productCode (productCode (.refl _) (.refl _)) (productCode (.refl _) (productCode (.refl _) (.refl _)))

private def decodedVertex (n m b : ℕ) : Fin (vertexWidth n m b)≃Vertex (Fin n) (Fin m) b :=
  optionCode (optionCode (productCode (.refl _) (productCode (decodedTicket n m)
    (productCode (productCode (.refl _) (.refl _)) (.refl _)))))

private theorem vertex_code_eq (n m b : ℕ) : vertexCodec n m b=decodedVertex n m b := rfl

def ticketRank {n m : ℕ} (p q z : Fin n) (a r : Fin m) : Fin (ticketWidth n m) :=
  finProdFinEquiv (finProdFinEquiv (p,q),finProdFinEquiv (z,finProdFinEquiv (a,r)))

theorem ticket_rank_decode {n m : ℕ} (p q z : Fin n) (a r : Fin m) :
    decodedTicket n m (ticketRank p q z a r)=((p,q),z,a,r) := by
  change productCode (productCode (Equiv.refl (Fin n)) (Equiv.refl (Fin n)))
    (productCode (Equiv.refl (Fin n)) (productCode (Equiv.refl (Fin m)) (Equiv.refl (Fin m))))
    (finProdFinEquiv (finProdFinEquiv (p,q),finProdFinEquiv (z,finProdFinEquiv (a,r))))=_
  rw [productCode_pair (u:=n*n) (v:=n*(m*m))]
  simp only [productCode_pair,Equiv.refl_apply]

def runningRank {n m b : ℕ} (phase : Fin 3) (p q z : Fin n) (a r : Fin m)
    (x y : Fin n) (fuel : Fin (b+1)) : Fin (vertexWidth n m b) :=
  (finProdFinEquiv (phase,finProdFinEquiv (ticketRank p q z a r,
    finProdFinEquiv (finProdFinEquiv (x,y),fuel)))).succ.succ

theorem running_rank_decode {n m b : ℕ} (phase : Fin 3) (p q z : Fin n) (a r : Fin m)
    (x y : Fin n) (fuel : Fin (b+1)) :
    vertexCodec n m b (runningRank phase p q z a r x y fuel)=
      running phase ((p,q),z,a,r) (x,y) fuel := by
  rw [vertex_code_eq]
  let F := productCode (Equiv.refl (Fin 3)) (productCode (decodedTicket n m)
    (productCode (productCode (Equiv.refl (Fin n)) (Equiv.refl (Fin n))) (Equiv.refl (Fin (b+1)))))
  let j : Fin (3*(ticketWidth n m*((n*n)*(b+1)))) :=
    finProdFinEquiv (phase,finProdFinEquiv (ticketRank p q z a r,
      finProdFinEquiv (finProdFinEquiv (x,y),fuel)))
  change optionCode (optionCode F) j.succ.succ=_
  rw [optionCode_succ,optionCode_succ]
  simp only [F,j,productCode_pair,ticket_rank_decode,running,Equiv.refl_apply]

theorem running_rank_value {n m b : ℕ} (phase : Fin 3) (p q z : Fin n) (a r : Fin m)
    (x y : Fin n) (fuel : Fin (b+1)) :
    (runningRank phase p q z a r x y fuel).val=
      2+fuel.val+(b+1)*(y.val+n*(x.val+n*(r.val+m*(a.val+m*(z.val+n*(q.val+n*(p.val+n*phase.val))))))) := by
  change fuel.val+(b+1)*(y.val+n*x.val)+((n*n)*(b+1))*
      ((r.val+m*a.val)+(m*m)*z.val+(n*(m*m))*(q.val+n*p.val))+
      (ticketWidth n m*((n*n)*(b+1)))*phase.val+1+1=_
  unfold ticketWidth
  ring

@[simp] theorem diagnostic_accept_zero (n m b : ℕ) : (lastIndex n m b).val=0 := by
  have hp : 0<vertexWidth n m b := by unfold vertexWidth; omega
  suffices h : lastIndex n m b=(⟨0,hp⟩ : Fin (vertexWidth n m b)) by rw [h]
  apply (vertexCodec n m b).injective
  rw [lastIndex,Equiv.apply_symm_apply,vertex_code_eq]
  rfl

@[simp] theorem diagnostic_start_one (n m b : ℕ) : (firstIndex n m b).val=1 := by
  have hp : 1<vertexWidth n m b := by unfold vertexWidth; omega
  suffices h : firstIndex n m b=(⟨1,hp⟩ : Fin (vertexWidth n m b)) by rw [h]
  apply (vertexCodec n m b).injective
  rw [firstIndex,Equiv.apply_symm_apply,vertex_code_eq]
  rfl

end P13.Diagnostics.Indexed.TransitionTape
