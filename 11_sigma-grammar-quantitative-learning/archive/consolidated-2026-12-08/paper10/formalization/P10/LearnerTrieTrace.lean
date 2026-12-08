import P10.LearnerTrieBudget

namespace P10.Reconstruction

theorem subtreeList_length {S : Signature.{0}} (t : Term S) :
    (subtreeList t).length = t.nodes := by
  induction t with
  | node f cs ih =>
    simp [subtreeList,Term.nodes,List.map_ofFn,Function.comp_def,ih,Nat.add_comm]

def subtreeRequests {S : Signature.{0}} (D : List (Term S)) (label : S.Symbol → Nat)
    (id : Term S → Nat) : List (List Nat) :=
  (D.flatMap subtreeList).reverse.map (subtreeWords label id)

theorem subtreeRequests_length {S : Signature.{0}} (D : List (Term S))
    (label : S.Symbol → Nat) (id : Term S → Nat) :
    (subtreeRequests D label id).length = (D.map Term.nodes).sum := by
  simp [subtreeRequests,List.length_flatMap,Function.comp_def,subtreeList_length]

theorem subtreeRequests_width {S : Signature.{0}} (D : List (Term S))
    (label : S.Symbol → Nat) (id : Term S → Nat)
    (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    ∀ q ∈ subtreeRequests D label id, q.length ≤ r+1 := by
  unfold subtreeRequests
  intro q hq
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
  cases t with
  | node f cs =>
    simp [subtreeWords]
    exact hr f

/-- Ghost context trace for the top-down pass. An executable preorder visit
keeps the parent identifier and the branch frame, not a full context term. -/
def contextRequestsAt {S : Signature.{0}} (label : S.Symbol → Nat) (id : Term S → Nat)
    (ctxId : Context S → Nat) (parentContext : Context S) (key : List Nat) :
    Term S → List (List Nat)
  | .node f cs => key :: (List.ofFn fun j =>
      let c := parentContext.compose (.step f j (fun i _ => cs i) .hole)
      let childKey := contextWords label id (ctxId parentContext) f j (fun i _ => cs i)
      contextRequestsAt label id ctxId c childKey (cs j)).flatten

theorem contextRequestsAt_length {S : Signature.{0}} (label : S.Symbol → Nat) (id : Term S → Nat)
    (ctxId : Context S → Nat) (c : Context S) (key : List Nat) (t : Term S) :
    (contextRequestsAt label id ctxId c key t).length = t.nodes := by
  induction t generalizing c key with
  | node f cs ih =>
    simp [contextRequestsAt,Term.nodes,List.map_ofFn,Function.comp_def,ih,Nat.add_comm]

theorem contextRequestsAt_width {S : Signature.{0}} (label : S.Symbol → Nat) (id : Term S → Nat)
    (ctxId : Context S → Nat) (r : Nat) (hr : ∀ f, S.arity f ≤ r)
    (t : Term S) (c : Context S) (key : List Nat) (hk : key.length ≤ r+3) :
    ∀ q ∈ contextRequestsAt label id ctxId c key t, q.length ≤ r+3 := by
  induction t generalizing c key with
  | node f cs ih =>
    intro q hq
    simp only [contextRequestsAt,List.mem_cons,List.mem_flatten,List.mem_ofFn] at hq
    rcases hq with rfl | ⟨l,⟨i,rfl⟩,hq⟩
    · exact hk
    · exact ih i _ _ (by simpa only [contextWords_length] using Nat.add_le_add_right (hr f) 3) q hq

def contextRequests {S : Signature.{0}} (D : List (Term S)) (label : S.Symbol → Nat)
    (id : Term S → Nat) (ctxId : Context S → Nat) : List (List Nat) :=
  D.flatMap (contextRequestsAt label id ctxId .hole [])

theorem contextRequests_length {S : Signature.{0}} (D : List (Term S)) (label : S.Symbol → Nat)
    (id : Term S → Nat) (ctxId : Context S → Nat) :
    (contextRequests D label id ctxId).length = (D.map Term.nodes).sum := by
  simp [contextRequests,List.length_flatMap,Function.comp_def,contextRequestsAt_length]

theorem contextRequests_width {S : Signature.{0}} (D : List (Term S)) (label : S.Symbol → Nat)
    (id : Term S → Nat) (ctxId : Context S → Nat) (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    ∀ q ∈ contextRequests D label id ctxId, q.length ≤ r+3 := by
  intro q hq
  obtain ⟨t,_,hq⟩ := List.mem_flatMap.mp hq
  exact contextRequestsAt_width label id ctxId r hr t .hole [] (by simp) q hq

def bucketRequests {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (D : List (Term S)) (ctxId : Context S → Nat) (observerId : A → Nat) : List (List Nat) :=
  (sampleRows D).map (fun x => [ctxId x.1,observerId (x.2.eval a)])

theorem bucketRequests_length {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (D : List (Term S)) (ctxId : Context S → Nat) (observerId : A → Nat) :
    (bucketRequests a D ctxId observerId).length = (D.map Term.nodes).sum := by
  simp [bucketRequests,sampleRows_length]

theorem bucketRequests_width {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (D : List (Term S)) (ctxId : Context S → Nat) (observerId : A → Nat) :
    ∀ q ∈ bucketRequests a D ctxId observerId, q.length ≤ 2 := by
  intro q hq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
  rfl

theorem learnerTraceBudget {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (D : List (Term S)) (label : S.Symbol → Nat) (id : Term S → Nat) (ctxId : Context S → Nat)
    (observerId : A → Nat) (r H : Nat) (hr : ∀ f, S.arity f ≤ r)
    (hH : (D.map Term.nodes).sum ≤ H) :
    let n := (D.map Term.nodes).sum
    learnerWordBudget n r (keyWordWidth H) (subtreeRequests D label id)
      (contextRequests D label id ctxId) (bucketRequests a D ctxId observerId) ≤
      100*(r+1)*n*keyWordWidth H := by
  dsimp only
  apply learnerWordBudget_le _ _ _ _ _ _ hH
  · exact (subtreeRequests_length D label id).le
  · exact (contextRequests_length D label id ctxId).le
  · exact (bucketRequests_length a D ctxId observerId).le
  · exact subtreeRequests_width D label id r hr
  · exact contextRequests_width D label id ctxId r hr
  · exact bucketRequests_width a D ctxId observerId

end P10.Reconstruction
