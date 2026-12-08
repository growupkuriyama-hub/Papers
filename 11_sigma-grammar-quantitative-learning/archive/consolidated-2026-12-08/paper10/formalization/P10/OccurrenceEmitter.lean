import P10.PostorderPositions
import Mathlib.Data.List.Forall2

namespace P10.Reconstruction

structure RawTreeRow where
  symbol : Nat
  children : List Nat
deriving Repr, DecidableEq

structure RawParentLink where
  child : Nat
  parent : Nat
  slot : Nat
deriving Repr, DecidableEq

/-- The two channels are reverse node rows and an unordered parent-link
stream. Delaying the parent links avoids computing subtree sizes or
revisiting any subtree during emission. -/
structure OccurrenceEmission where
  next : Nat
  rows : List RawTreeRow
  links : List RawParentLink
  work : Nat
deriving Repr

def OccurrenceEmission.empty : OccurrenceEmission := ⟨0,[],[],0⟩

def pushTreeRow (e : OccurrenceEmission) (f : Nat) (children : List Nat) : OccurrenceEmission :=
  ⟨e.next+1, ⟨f,children⟩ :: e.rows,
    children.zipIdx.foldl (fun acc (i,j) => ⟨i,e.next,j⟩ :: acc) e.links,
    e.work + (6*children.length+8)⟩

def emitBatch : List (OccurrenceEmission → OccurrenceEmission) → OccurrenceEmission →
    OccurrenceEmission × List Nat
  | [], e => (e,[])
  | step :: tail, e =>
    let e' := step e
    let rest := emitBatch tail e'
    (rest.1,(e'.next-1) :: rest.2)

theorem emitBatch_length (fs : List (OccurrenceEmission → OccurrenceEmission))
    (e : OccurrenceEmission) : (emitBatch fs e).2.length = fs.length := by
  induction fs generalizing e with
  | nil => rfl
  | cons f fs ih => simp [emitBatch,ih]

theorem emitBatch_meter (fs : List (OccurrenceEmission → OccurrenceEmission))
    (sz : List Nat) (e : OccurrenceEmission) (h : List.Forall₂
      (fun f m => ∀ s : OccurrenceEmission, (f s).next = s.next + m ∧
        (f s).rows.length = s.rows.length + m ∧
        (f s).work + 6 ≤ s.work + 14*m) fs sz) :
    (emitBatch fs e).1.next = e.next + sz.sum ∧
    (emitBatch fs e).1.rows.length = e.rows.length + sz.sum ∧
    (emitBatch fs e).1.work + 6*fs.length ≤ e.work + 14*sz.sum := by
  induction h generalizing e with
  | nil => simp [emitBatch]
  | @cons step m fs sz hstep htail ih =>
    obtain ⟨hn,hr,hw⟩ := ih (step e)
    obtain ⟨hnext,hrows,hwork⟩ := hstep e
    simp only [emitBatch,List.sum_cons,List.length_cons]
    refine ⟨by omega,by omega,by omega⟩

def emitTerm {S : Signature.{0}} (label : S.Symbol → Nat) (t : Term S) :
    OccurrenceEmission → OccurrenceEmission :=
  match t with
  | .node f cs => fun e =>
    let out := emitBatch (List.ofFn (fun j => emitTerm label (cs j))) e
    pushTreeRow out.1 (label f) out.2
termination_by structural t

theorem emitTerm_meter {S : Signature.{0}} (label : S.Symbol → Nat) (t : Term S)
    (e : OccurrenceEmission) :
    (emitTerm label t e).next = e.next + t.nodes ∧
    (emitTerm label t e).rows.length = e.rows.length + t.nodes ∧
    (emitTerm label t e).work + 6 ≤ e.work + 14*t.nodes := by
  induction t generalizing e with
  | node f cs ih =>
    let fs := List.ofFn (fun j => emitTerm label (cs j))
    let sz := List.ofFn (fun j => (cs j).nodes)
    have h : List.Forall₂ (fun step m => ∀ s : OccurrenceEmission,
      (step s).next = s.next + m ∧ (step s).rows.length = s.rows.length + m ∧
      (step s).work + 6 ≤ s.work + 14*m) fs sz := by
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp [fs,sz],fun i hi hj => ?_⟩
      simpa only [fs,sz,List.get_eq_getElem,List.getElem_ofFn] using ih ⟨i,by simpa [fs] using hi⟩
    obtain ⟨hn,hr,hw⟩ := emitBatch_meter fs sz e h
    have hl := emitBatch_length fs e
    rw [emitTerm]
    change (pushTreeRow (emitBatch fs e).1 (label f) (emitBatch fs e).2).next = e.next + (1 + sz.sum) ∧
      (pushTreeRow (emitBatch fs e).1 (label f) (emitBatch fs e).2).rows.length = e.rows.length + (1 + sz.sum) ∧
      (pushTreeRow (emitBatch fs e).1 (label f) (emitBatch fs e).2).work + 6 ≤ e.work + 14*(1 + sz.sum)
    simp only [pushTreeRow,List.length_cons]
    exact ⟨by omega,by omega,by omega⟩

def emitForest {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    OccurrenceEmission :=
  (emitBatch (D.map (emitTerm label)) OccurrenceEmission.empty).1

theorem emitForest_meter {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    (emitForest label D).next = (D.map Term.nodes).sum ∧
    (emitForest label D).rows.length = (D.map Term.nodes).sum ∧
    (emitForest label D).work + 6*D.length ≤ 14*(D.map Term.nodes).sum := by
  have h : List.Forall₂ (fun step m => ∀ s : OccurrenceEmission,
    (step s).next = s.next + m ∧ (step s).rows.length = s.rows.length + m ∧
    (step s).work + 6 ≤ s.work + 14*m) (D.map (emitTerm label)) (D.map Term.nodes) := by
    induction D with
    | nil => exact .nil
    | cons t ts ih => exact .cons (emitTerm_meter label t) ih
  simpa [emitForest,OccurrenceEmission.empty] using emitBatch_meter _ _ OccurrenceEmission.empty h


def OccurrenceEmission.linksOrdered (e : OccurrenceEmission) : Prop :=
  ∀ l ∈ e.links, l.child < l.parent ∧ l.parent < e.next

theorem addParentMarks_ordered (ids : List (Nat × Nat)) (p : Nat)
    (links : List RawParentLink)
    (hi : ∀ ij ∈ ids, ij.1 < p)
    (hp : ∀ l ∈ links, l.child < l.parent ∧ l.parent < p+1) :
    ∀ l ∈ ids.foldl (fun acc ij => ⟨ij.1,p,ij.2⟩ :: acc) links,
      l.child < l.parent ∧ l.parent < p+1 := by
  induction ids generalizing links with
  | nil => exact hp
  | cons ij ids ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro xy hxy
      exact hi xy (List.mem_cons_of_mem _ hxy)
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨hi ij List.mem_cons_self,Nat.lt_succ_self _⟩
      · exact hp l hl

theorem pushTreeRow_ordered (e : OccurrenceEmission) (f : Nat) (children : List Nat)
    (he : e.linksOrdered) (hc : ∀ i ∈ children, i < e.next) :
    (pushTreeRow e f children).linksOrdered := by
  unfold OccurrenceEmission.linksOrdered
  change ∀ l ∈ (children.zipIdx.foldl (fun acc ij => ⟨ij.1,e.next,ij.2⟩ :: acc) e.links),
    l.child < l.parent ∧ l.parent < e.next+1
  apply addParentMarks_ordered
  · intro ij hij
    apply hc
    rw [← List.zipIdx_map_fst 0 children]
    exact List.mem_map.mpr ⟨ij,hij,rfl⟩
  · intro l hl
    obtain ⟨h₁,h₂⟩ := he l hl
    exact ⟨h₁,h₂.trans (Nat.lt_succ_self _)⟩

theorem emitBatch_ordered (fs : List (OccurrenceEmission → OccurrenceEmission))
    (e : OccurrenceEmission)
    (hf : ∀ f ∈ fs, ∀ s : OccurrenceEmission,
      s.next < (f s).next ∧ (s.linksOrdered → (f s).linksOrdered))
    (he : e.linksOrdered) :
    e.next ≤ (emitBatch fs e).1.next ∧ (emitBatch fs e).1.linksOrdered ∧
      ∀ i ∈ (emitBatch fs e).2, i < (emitBatch fs e).1.next := by
  induction fs generalizing e with
  | nil => simp [emitBatch,he]
  | cons f rem ih =>
    obtain ⟨hnext,hf'⟩ := hf f List.mem_cons_self e
    obtain ⟨hn,ho,hi⟩ := ih (f e) (fun g hm => hf g (List.mem_cons_of_mem _ hm)) (hf' he)
    refine ⟨hnext.le.trans hn,ho,?_⟩
    intro i hm
    simp only [emitBatch,List.mem_cons] at hm
    rcases hm with h | h
    · rw [h]
      exact (show (f e).next - 1 < (f e).next by omega).trans_le hn
    · exact hi _ h

theorem emitTerm_ordered {S : Signature.{0}} (label : S.Symbol → Nat) (t : Term S)
    (e : OccurrenceEmission) (he : e.linksOrdered) :
    (emitTerm label t e).linksOrdered := by
  induction t generalizing e with
  | node f cs ih =>
    rw [emitTerm]
    have q := emitBatch_ordered (List.ofFn (fun i => emitTerm label (cs i))) e
      (by
        intro g hg s
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
        exact ⟨by rw [(emitTerm_meter label (cs j) s).1]
                  exact Nat.lt_add_of_pos_right (cs j).nodes_pos,ih j s⟩) he
    exact pushTreeRow_ordered _ _ _ q.2.1 q.2.2

theorem emitForest_ordered {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    (emitForest label D).linksOrdered := by
  exact (emitBatch_ordered _ OccurrenceEmission.empty (by
    intro f hf e
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨by rw [(emitTerm_meter label t e).1]
              exact Nat.lt_add_of_pos_right t.nodes_pos,emitTerm_ordered label t e⟩)
    (by simp [OccurrenceEmission.linksOrdered,OccurrenceEmission.empty])).2.1


def checkedIndex (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i,h⟩ else none

def patchParent {n : Nat} (ps : Vector (Option (Fin n × Nat)) n)
    (l : RawParentLink) : Option (Vector (Option (Fin n × Nat)) n) := do
  let i ← checkedIndex n l.child
  let j ← checkedIndex n l.parent
  if (regRead ps i).isNone then
    pure (ps.set i (some (j,l.slot)))
  else none

def rawParents (e : OccurrenceEmission) (n : Nat) :
    Option (Vector (Option (Fin n × Nat)) n) :=
  e.links.foldlM patchParent (Vector.replicate n none)

def toCheckedFlat (e : OccurrenceEmission) (n : Nat) : Option (FlatForest n) := do
  let ps ← rawParents e n
  let rows := e.rows.reverse.toArray
  if h : rows.size = n then
    let result ← (List.ofFn (fun i : Fin n => i)).mapM (fun i => do
      let row := rows[i.val]'(by simp [h])
      let children ← row.children.mapM (checkedIndex n)
      pure ({symbol := row.symbol,children,parent := regRead ps i} : FlatOccurrence n))
    let out := result.toArray
    if ho : out.size = n then pure ⟨out,ho⟩ else none
  else none

/-- Initial integration boundary. Its remaining proof is that validation
always succeeds for the emitter and yields the reference occurrence
metadata (not just an in-bounds table). -/
def compileFlatSample {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    Option (FlatForest (D.map Term.nodes).sum) :=
  let e := emitForest label D
  (emitForest_meter label D).1 ▸ toCheckedFlat e e.next

def runTreeLearnerChecked {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S))
    (observe : Nat → List Nat → Nat) (r c : Nat) :
    Option (FlatLearnerOutput (D.map Term.nodes).sum) := do
  let F ← compileFlatSample label D
  let n := F.toArray.size
  pure (runCertifiedFlatLearner F observe r (n+c))


theorem pushTreeRow_linkCount (e : OccurrenceEmission) (f : Nat) (cs : List Nat) :
    (pushTreeRow e f cs).links.length = e.links.length + cs.length := by
  have aux (ids : List (Nat × Nat)) (ls : List RawParentLink) :
      (ids.foldl (fun acc ij => ⟨ij.1,e.next,ij.2⟩ :: acc) ls).length
        = ls.length + ids.length := by
    induction ids generalizing ls with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldl_cons,ih,List.length_cons]
      omega
  simp [pushTreeRow,aux,Nat.add_comm]

theorem emitBatch_linkCount (fs : List (OccurrenceEmission → OccurrenceEmission))
    (sz : List Nat) (e : OccurrenceEmission) (h : List.Forall₂
      (fun f m => ∀ s : OccurrenceEmission, (f s).links.length + 1 = s.links.length + m) fs sz) :
    (emitBatch fs e).1.links.length + fs.length = e.links.length + sz.sum := by
  induction h generalizing e with
  | nil => simp [emitBatch]
  | @cons step m fs sz hstep htail ih =>
    have htail := ih (step e)
    have hhead := hstep e
    simp only [emitBatch,List.length_cons,List.sum_cons]
    omega

theorem emitTerm_linkCount {S : Signature.{0}} (label : S.Symbol → Nat) (t : Term S)
    (e : OccurrenceEmission) :
    (emitTerm label t e).links.length + 1 = e.links.length + t.nodes := by
  induction t generalizing e with
  | node f cs ih =>
    let fs := List.ofFn (fun j => emitTerm label (cs j))
    let sz := List.ofFn (fun j => (cs j).nodes)
    have h : List.Forall₂ (fun step m => ∀ s : OccurrenceEmission,
      (step s).links.length + 1 = s.links.length + m) fs sz := by
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp [fs,sz],fun i hi hj => ?_⟩
      simpa only [fs,sz,List.get_eq_getElem,List.getElem_ofFn] using ih ⟨i,by simpa [fs] using hi⟩
    have hlinks := emitBatch_linkCount fs sz e h
    have hl := emitBatch_length fs e
    rw [emitTerm]
    change (pushTreeRow (emitBatch fs e).1 (label f) (emitBatch fs e).2).links.length + 1 =
      e.links.length + (1 + sz.sum)
    rw [pushTreeRow_linkCount,hl]
    omega

theorem emitForest_linkCount {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    (emitForest label D).links.length + D.length = (D.map Term.nodes).sum := by
  have h : List.Forall₂ (fun step m => ∀ s : OccurrenceEmission,
    (step s).links.length + 1 = s.links.length + m) (D.map (emitTerm label)) (D.map Term.nodes) := by
    induction D with
    | nil => exact .nil
    | cons t ts ih => exact .cons (emitTerm_linkCount label t) ih
  simpa [emitForest,OccurrenceEmission.empty] using emitBatch_linkCount _ _ OccurrenceEmission.empty h

end P10.Reconstruction
