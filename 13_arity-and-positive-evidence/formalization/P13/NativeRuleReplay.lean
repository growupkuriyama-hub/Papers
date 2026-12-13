import P13.NativeReducedInventory

/-! Replay a certified named rule or root start in the actual finite
native hypothesis. This is the tree-level interface of the witness
argument; the target annotations supply its premises. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))
variable (hf : 0<f) (M : RowSource A f) (R : ℕ)

theorem native_test_rule {r : ℕ} (hr : r≤R) {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) (hp : p.val.body∈M r src dst)
    (x : Objects A f dst) (ys : ∀ j, Objects A f (src j))
    (pass : (x,ys)∈namesTable B s c K p) :
    let a : Case A f := ⟨r,src,dst,(p,x,ys)⟩
    testedRule B s c K a pass∈compiledTable B s c K hf M R := by
  let a : Case A f := ⟨r,src,dst,(p,x,ys)⟩
  have ha : a∈catalogue B s c K M R :=
    catalogue_complete B s c K M R hr p hp (x,ys) pass
  let q : {a : Case A f // a∈catalogue B s c K M R} := ⟨a,ha⟩
  apply Finset.mem_union_left _
  apply Finset.mem_union_left _
  exact Finset.mem_image.mpr ⟨q,Finset.mem_attach _ _,rfl⟩

theorem native_start_rule (x : Tuple A 1) (hx : ∀ i,(x i).val∈B) (hc : c (x 0).val∈K) :
    startLink B hf x hx∈compiledTable B s c K hf M R := by
  apply Finset.mem_union_right _
  let q : {x : Tuple A 1 // x∈(tuples B 1).filter (fun (x : Tuple A 1) => c (x 0).val∈K)} :=
    ⟨x,Finset.mem_filter.mpr ⟨(tuple_exact B x).mpr hx,hc⟩⟩
  exact Finset.mem_image.mpr ⟨q,Finset.mem_attach _ _,rfl⟩

theorem replay_start (x : Tuple A 1) (hx : ∀ i,(x i).val∈B) (hc : c (x 0).val∈K)
    (t : Tree (compiled B s c K hf M R).grammar (named B (root hf) x hx)) :
    (t.eval (show Fin (fan B (named B (root hf) x hx)) from (0 : Fin 1))).val∈
      (compiled B s c K hf M R).lang := by
  let C := compiled B s c K hf M R
  let rt := (startLink B hf x hx).2
  have hr : rt∈C.grammar.rules C.start := native_start_rule B s c K hf M R x hx hc
  let y : Tree C.grammar C.start := .node rt hr (fun _ => t)
  refine ⟨y,?_⟩
  change (t.eval (0 : Fin 1)).val*1=(t.eval (0 : Fin 1)).val
  exact mul_one _

set_option maxHeartbeats 1000000 in
theorem replay_test {r : ℕ} (hr : r≤R) {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) (hp : p.val.body∈M r src dst)
    (x : Objects A f dst) (ys : ∀ j, Objects A f (src j))
    (pass : (x,ys)∈namesTable B s c K p)
    (hX : ∀ i,(x i).val∈B) (hY : ∀ j i,(ys j i).val∈B)
    (kids : ∀ j, Tree (compiled B s c K hf M R).grammar (named B (src j) (ys j) (hY j))) :
    ∃ t : Tree (compiled B s c K hf M R).grammar (named B dst x hX),
      t.eval=p.val.eval (fun j => (kids j).eval) := by
  let a : Case A f := ⟨r,src,dst,(p,x,ys)⟩
  let rr := testedRule B s c K a pass
  have hR : rr∈compiledTable B s c K hf M R :=
    native_test_rule B s c K hf M R hr p hp x ys pass
  refine ⟨.node rr.2 hR kids,?_⟩
  rfl

end P13.MCFG.TupleLearning.NativeLearner
