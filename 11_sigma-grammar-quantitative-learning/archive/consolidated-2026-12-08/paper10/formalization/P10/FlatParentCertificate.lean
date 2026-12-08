import P10.CertifiedFlatOutput
import P10.SingleTree

namespace P10.Reconstruction

/-- Extend locally interned codes to a proof-only injection on all terms.
Unused terms receive fresh values; their codes are never built by the learner. -/
theorem extendInternedCodes {T : Type} (value : Fin n → T) (code : Fin n → Nat)
    (bounded : ∀ i, code i < n)
    (exactCodes : ∀ i j, code i = code j ↔ value i = value j)
    (fallback : T → Nat) (fallback_inj : Function.Injective fallback) :
    ∃ ext : T → Nat, Function.Injective ext ∧ ∀ i, ext (value i) = code i := by
  classical
  let ext (t : T) := if h : ∃ i, value i = t then code (Classical.choose h) else n + fallback t
  refine ⟨ext,?_,?_⟩
  · intro x y he
    by_cases hx : ∃ i, value i = x <;> by_cases hy : ∃ i, value i = y
    · have h : code (Classical.choose hx) = code (Classical.choose hy) := by simpa [ext,hx,hy] using he
      exact (Classical.choose_spec hx).symm.trans (((exactCodes _ _).mp h).trans (Classical.choose_spec hy))
    · have h := bounded (Classical.choose hx)
      simp only [ext,dif_pos hx,dif_neg hy] at he
      omega
    · have h := bounded (Classical.choose hy)
      simp only [ext,dif_neg hx,dif_pos hy] at he
      omega
    · simp only [ext,dif_neg hx,dif_neg hy,Nat.add_left_cancel_iff] at he
      exact fallback_inj he
  · intro i
    have h : ∃ j, value j = value i := ⟨i,rfl⟩
    simpa [ext,h] using (exactCodes _ i).mpr (Classical.choose_spec h)

structure FlatParentData {n : Nat} {S : Signature.{0}} {F : FlatForest n} {label : S.Symbol → Nat}
    (sub : FlatSubtrees F S label) where
  ctx : Fin n → Context S
  parent : Fin n → Option ((p : Fin n) × Fin (S.arity (sub.labelAt p)))
  stored : ∀ i, (F.node i).parent = (parent i).map (fun b => (b.1,b.2.val))
  ordered : ∀ i p j, parent i = some ⟨p,j⟩ → i < p
  rootCtx : ∀ i, parent i = none → ctx i = .hole
  branchCtx : ∀ i p j, parent i = some ⟨p,j⟩ →
    ctx i = (ctx p).compose (.step (sub.labelAt p) j (fun k _ => sub.value (sub.childAt p k)) .hole)

def FlatParentData.origin {n : Nat} {S : Signature.{0}} {F : FlatForest n} {label : S.Symbol → Nat}
    {sub : FlatSubtrees F S label} (P : FlatParentData sub) (i : Fin n) : ContextOrigin S n :=
  match P.parent i with
  | none => .root
  | some ⟨p,j⟩ => .branch p (sub.labelAt p) j (fun k _ => sub.value (sub.childAt p k))

theorem zipIdx_ofFn {α : Type} {n : Nat} (f : Fin n → α) :
    (List.ofFn f).zipIdx = List.ofFn (fun i : Fin n => (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

def FlatParentData.toContexts {n : Nat} {S : Signature.{0}} {F : FlatForest n}
    {label : S.Symbol → Nat} {sub : FlatSubtrees F S label} (P : FlatParentData sub)
    (id : Term S → Nat) (ids : Vector Nat n) (hs : ∀ i, regRead ids i = id (sub.value i)) :
    FlatContexts F S label id ids where
  value := P.ctx
  origin := P.origin
  hasValue i := by
    unfold FlatParentData.origin
    cases h : P.parent i with
    | none => exact P.rootCtx i h
    | some p => exact P.branchCtx i p.1 p.2 h
  parentBefore i p f j side he := by
    unfold FlatParentData.origin at he
    cases h : P.parent i with
    | none => simp [h] at he
    | some b =>
      have hp := P.ordered i b.1 b.2 h
      rw [h] at he
      cases b
      cases he
      exact hp
  parentStored i p s he := by
    rw [P.stored i] at he
    cases h : P.parent i with
    | none => simp [h] at he
    | some b =>
      rw [h] at he
      have hp := (Prod.mk.inj (Option.some.inj he)).1
      exact hp ▸ P.ordered i b.1 b.2 h
  wordsStored ctxIds i := by
    rw [preKey,P.stored]
    unfold FlatParentData.origin
    cases h : P.parent i with
    | none => rfl
    | some b =>
      rcases b with ⟨p,j⟩
      simp only [Option.map_some,ContextOrigin.words,contextWords,sub.symbolStored,sub.childrenStored,
        zipIdx_ofFn,List.map_ofFn]
      dsimp only [Option.map]
      simp only [List.cons.injEq,true_and]
      apply congrArg List.ofFn
      funext k
      change (if k.val = j.val then 0 else regRead ids (sub.childAt p k)) =
        (if h : k ≠ j then id (sub.value (sub.childAt p k)) else 0)
      by_cases he : k = j
      · simp [he]
      · have hn : k.val ≠ j.val := fun h => he (Fin.ext h)
        simp [he,hn,hs]


theorem FlatParentData.internedContexts {n : Nat} {S : Signature.{0}} {F : FlatForest n}
    {label : S.Symbol → Nat} {sub : FlatSubtrees F S label}
    (P : FlatParentData sub) (hl : Function.Injective label) (c : Nat)
    (order : ∀ i j, j ∈ (F.node i).children → j < i)
    (labelBound : ∀ i, (F.node i).symbol ≤ c) :
    let ids := (runFixedPost F (keyWordWidth (n+c))).tables
    ∃ ext : Term S → Nat, Function.Injective ext ∧
      ∃ inst : FlatContexts F S label ext ids, inst.value = P.ctx := by
  let w := keyWordWidth (n+c)
  let ids := (runFixedPost F w).tables
  letI : Encodable S.Symbol := Encodable.ofInj label hl
  have hpos : 0 < w := by simp [w,keyWordWidth]
  have hfit := runFixedPost_key_fit F c order labelBound
  obtain ⟨ext,hi,hcode⟩ := extendInternedCodes sub.value (regRead ids)
    (runFixedPost_id_lt F w order) (runFixedPost_subtrees sub hl w hpos order hfit)
    Term.code Term.code_injective
  exact ⟨ext,hi,P.toContexts ext ids (fun i => (hcode i).symm),rfl⟩

end P10.Reconstruction
