import KuriyamaMathlib.Paper09.FlatDeletion
import KuriyamaMathlib.CFG.IdealRestriction

/-! Exact untyped grammar and named frames in manuscript ex:flat(i).
The construction uses a separate start symbol; levels are 0 through n. -/
namespace KuriyamaMathlib.FlatDeletion
open LeanCfgProject.TCS1

abbrev FlatNT (n : Nat) := Option (Fin (n+1))

private theorem tag_tail_injective (i j : Nat) (u v : Word Letter)
    (h : List.replicate i Letter.a ++ Letter.tag :: u =
      List.replicate j Letter.a ++ Letter.tag :: v) : i=j ∧ u=v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      change Letter.tag :: u = Letter.tag :: v at h
      exact ⟨rfl,(List.cons.inj h).2⟩
    | succ j =>
      change Letter.tag :: u = Letter.a :: (List.replicate j Letter.a ++ Letter.tag :: v) at h
      cases (List.cons.inj h).1
  | succ i ih =>
    cases j with
    | zero =>
      change Letter.a :: (List.replicate i Letter.a ++ Letter.tag :: u) = Letter.tag :: v at h
      cases (List.cons.inj h).1
    | succ j =>
      change Letter.a :: (List.replicate i Letter.a ++ Letter.tag :: u) =
        Letter.a :: (List.replicate j Letter.a ++ Letter.tag :: v) at h
      obtain ⟨he,hv⟩ := ih j (List.cons.inj h).2
      exact ⟨congrArg Nat.succ he,hv⟩

theorem tag_append_injective (i j : Nat) (u v : Word Letter)
    (h : tagWord i ++ u = tagWord j ++ v) : i=j ∧ u=v := by
  simp only [tagWord,List.singleton_append,List.cons_append,List.append_assoc] at h
  exact tag_tail_injective i j u v (List.cons.inj h).2

theorem tag_frame_exact (n i : Nat) (hi : i≤n) :
    exemplars (language n) {(tagWord i,[])} = payload i := by
  ext w
  constructor
  · intro hw
    have h : tagWord i ++ w ∈ language n := by
      simpa using hw (tagWord i,[]) (by simp)
    rcases h with h | ⟨j,_,v,hv,he⟩
    · have ht : Letter.tag ∈ tagWord i ++ w := by simp [tagWord]
      exact False.elim (h.2 ht)
    · obtain ⟨rfl,rfl⟩ := tag_append_injective i j w v he
      exact hv
  · intro hw c hc
    have he : c=(tagWord i,[]) := hc
    subst c
    simpa only [List.append_nil] using
      (show tagWord i ++ w ∈ language n from Or.inr ⟨i,hi,w,hw,rfl⟩)

theorem payload_double (i : Nat) (u v : Word Letter)
    (hu : u∈payload i) (hv : v∈payload i) : u++v∈payload (i+1) := by
  change (u++v).length=2^(i+1) ∧ Letter.tag∉u++v
  refine ⟨?_,?_⟩
  · rw [List.length_append,hu.1,hv.1,pow_succ]
    omega
  · simp [hu.2,hv.2]

theorem payload_split (i : Nat) (w : Word Letter) (hw : w∈payload (i+1)) :
    ∃ u v, w=u++v ∧ u∈payload i ∧ v∈payload i := by
  let u := w.take (2^i)
  let v := w.drop (2^i)
  have hlen : w.length=2^i*2 := by simpa only [pow_succ] using hw.1
  have hle : 2^i≤w.length := by omega
  refine ⟨u,v,(List.take_append_drop _ _).symm,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · change (w.take (2^i)).length=2^i
    rw [List.length_take,min_eq_left hle]
  · intro h
    exact hw.2 (List.mem_of_mem_take h)
  · change (w.drop (2^i)).length=2^i
    rw [List.length_drop]
    omega
  · intro h
    exact hw.2 (List.mem_of_mem_drop h)

def taggedRhs (n : Nat) (A : Fin (n+1)) :
    List (MixedSymbol (FlatNT n) Letter) :=
  (tagWord A.val).map Sum.inr ++ [Sum.inl (some A)]

def flatRules (n : Nat) : MixedRules (FlatNT n) Letter :=
  fun A rhs => match A with
  | none => rhs=[Sum.inl (some (Fin.last n))] ∨ ∃ B, rhs=taggedRhs n B
  | some A =>
    (A.val=0 ∧ (rhs=[Sum.inr Letter.a] ∨ rhs=[Sum.inr Letter.b])) ∨
    ∃ B : Fin (n+1), A.val=B.val+1 ∧ rhs=[Sum.inl (some B),Sum.inl (some B)]

def flatFamily (n : Nat) : FlatNT n → Set (Word Letter)
  | none => language n
  | some A => payload A.val

private theorem realizes_term_prefix {β : Type} (X : β → Set (Word Letter))
    (p : Word Letter) (rhs : List (MixedSymbol β Letter)) (w : Word Letter) :
    RhsRealizes X (p.map Sum.inr ++ rhs) w ↔
      ∃ v, w=p++v ∧ RhsRealizes X rhs v := by
  induction p generalizing w with
  | nil =>
    constructor
    · intro h
      exact ⟨w,rfl,h⟩
    · rintro ⟨v,rfl,hv⟩
      exact hv
  | cons a p ih =>
    constructor
    · rintro ⟨t,rfl,ht⟩
      obtain ⟨v,rfl,hv⟩ := (ih t).mp ht
      exact ⟨v,rfl,hv⟩
    · rintro ⟨v,rfl,hv⟩
      exact ⟨p++v,rfl,(ih (p++v)).mpr ⟨v,rfl,hv⟩⟩

private theorem realizes_one_nt {β : Type} (X : β → Set (Word Letter))
    (A : β) (w : Word Letter) :
    RhsRealizes X [Sum.inl A] w ↔ w∈X A := by
  constructor
  · rintro ⟨x,y,rfl,hx,hy⟩
    have he : y=[] := hy
    simpa [he] using hx
  · intro h
    exact ⟨w,[],by simp,h,rfl⟩

theorem flatRules_closed (n : Nat) : GrammarClosed (flatRules n) (flatFamily n) := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  cases A with
  | none =>
    change rhs=[Sum.inl (some (Fin.last n))] ∨ ∃ B, rhs=taggedRhs n B at hr
    rcases hr with rfl | ⟨B,rfl⟩
    · exact Or.inl ((realizes_one_nt _ _ _).mp hw)
    · obtain ⟨v,rfl,hv⟩ := (realizes_term_prefix (flatFamily n) (tagWord B.val)
          [Sum.inl (some B)] w).mp hw
      exact Or.inr ⟨B.val,by have hb := B.isLt; omega,v,
        (realizes_one_nt _ _ _).mp hv,rfl⟩
  | some A =>
    change (A.val=0 ∧ (rhs=[Sum.inr Letter.a] ∨ rhs=[Sum.inr Letter.b])) ∨
      ∃ B : Fin (n+1), A.val=B.val+1 ∧ rhs=[Sum.inl (some B),Sum.inl (some B)] at hr
    change w∈payload A.val
    rcases hr with ⟨hA,rfl | rfl⟩ | ⟨B,hA,rfl⟩
    · rcases hw with ⟨t,rfl,ht⟩
      have he : t=[] := ht
      simp [he,payload,hA]
    · rcases hw with ⟨t,rfl,ht⟩
      have he : t=[] := ht
      simp [he,payload,hA]
    · rcases hw with ⟨u,v,rfl,hu,hv⟩
      rw [hA]
      exact payload_double B.val u v hu ((realizes_one_nt _ _ _).mp hv)

theorem payload_derives (n : Nat) (i : Nat) :
    ∀ (A : Fin (n+1)) (w : Word Letter), A.val=i → w∈payload i →
      w∈LeastClosedLanguage (flatRules n) (some A) := by
  induction i with
  | zero =>
    intro A w hA hw
    have hlen : w.length=1 := by simpa using hw.1
    cases w with
    | nil => simp at hlen
    | cons c t =>
      have ht : t=[] := by
        cases t with
        | nil => rfl
        | cons d t' =>
          simp only [List.length_cons] at hlen
          omega
      subst t
      have hc : c≠Letter.tag := by
        intro he
        exact hw.2 (by simp [he])
      apply leastClosed_closed (flatRules n) (some A)
      cases c with
      | a => exact ⟨[Sum.inr Letter.a],Or.inl ⟨hA,Or.inl rfl⟩,[],rfl,rfl⟩
      | b => exact ⟨[Sum.inr Letter.b],Or.inl ⟨hA,Or.inr rfl⟩,[],rfl,rfl⟩
      | tag => exact False.elim (hc rfl)
  | succ i ih =>
    intro A w hA hw
    obtain ⟨u,v,rfl,hu,hv⟩ := payload_split i w hw
    let B : Fin (n+1) := ⟨i,by have h := A.isLt; omega⟩
    apply leastClosed_closed (flatRules n) (some A)
    refine ⟨[Sum.inl (some B),Sum.inl (some B)],Or.inr ⟨B,hA,rfl⟩,?_⟩
    exact ⟨u,v,rfl,ih B u rfl hu,(realizes_one_nt _ _ _).mpr (ih B v rfl hv)⟩

theorem flatRules_level_yield (n : Nat) (A : Fin (n+1)) :
    LeastClosedLanguage (flatRules n) (some A) = payload A.val := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (flatRules_closed n) (some A)
  · intro w hw
    exact payload_derives n A.val A w rfl hw

theorem flatRules_start_yield (n : Nat) :
    LeastClosedLanguage (flatRules n) none = language n := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (flatRules_closed n) none
  · intro w hw
    apply leastClosed_closed (flatRules n) none
    rcases hw with hw | ⟨i,hi,v,hv,rfl⟩
    · refine ⟨[Sum.inl (some (Fin.last n))],Or.inl rfl,?_⟩
      apply (realizes_one_nt _ _ _).mpr
      rw [flatRules_level_yield]
      exact hw
    · let B : Fin (n+1) := ⟨i,by omega⟩
      refine ⟨taggedRhs n B,Or.inr ⟨B,rfl⟩,?_⟩
      apply (realizes_term_prefix _ (tagWord i) [Sum.inl (some B)] _).mpr
      refine ⟨v,rfl,(realizes_one_nt _ _ _).mpr ?_⟩
      rw [flatRules_level_yield]
      exact hv

theorem flatRules_language (n : Nat) :
    grammarLanguage (flatRules n) {none} = language n := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    have he : A=none := hA
    subst A
    rw [flatRules_start_yield] at hw
    exact hw
  · intro hw
    exact ⟨none,by simp,by rw [flatRules_start_yield]; exact hw⟩

def flatFrame (n : Nat) : FlatNT n → Context Letter
  | none => ([],[])
  | some A => (tagWord A.val,[])

theorem flatRules_exact_frames (n : Nat) (A : FlatNT n) :
    LeastClosedLanguage (flatRules n) A =
      exemplars (grammarLanguage (flatRules n) {none}) {flatFrame n A} := by
  rw [flatRules_language]
  cases A with
  | none =>
    rw [flatRules_start_yield]
    ext w
    constructor
    · intro hw c hc
      have he : c=([],[]) := hc
      subst c
      simpa [flatFrame] using hw
    · intro hw
      simpa using hw ([],[]) (by simp [flatFrame])
  | some A =>
    rw [flatRules_level_yield]
    exact (tag_frame_exact n A.val (by have h := A.isLt; omega)).symm

theorem flatRules_frame_length (n : Nat) (A : FlatNT n) :
    (flatFrame n A).1.length+(flatFrame n A).2.length≤n+2 := by
  cases A with
  | none => simp [flatFrame]
  | some A =>
    have h := A.isLt
    simp only [flatFrame,tagWord,List.length_append,List.length_singleton,
      List.length_replicate,List.length_nil]
    omega

theorem flatRules_rhs_bound (n : Nat) (A : FlatNT n)
    (rhs : List (MixedSymbol (FlatNT n) Letter)) (hr : flatRules n A rhs) :
    rhs.length≤n+3 := by
  cases A with
  | none =>
    rcases hr with rfl | ⟨B,rfl⟩
    · simp
    · have h := B.isLt
      simp only [taggedRhs,tagWord,List.length_append,List.length_map,
        List.length_singleton,List.length_replicate]
      omega
  | some A =>
    rcases hr with ⟨_,rfl | rfl⟩ | ⟨B,_,rfl⟩ <;> simp

theorem flatRules_start_absent (n : Nat) (A : FlatNT n)
    (rhs : List (MixedSymbol (FlatNT n) Letter)) (hr : flatRules n A rhs) :
    Sum.inl (none : FlatNT n) ∉ rhs := by
  cases A with
  | none =>
    rcases hr with rfl | ⟨B,rfl⟩
    · simp
    · simp [taggedRhs]
  | some A =>
    rcases hr with ⟨_,rfl | rfl⟩ | ⟨B,_,rfl⟩ <;> simp

end KuriyamaMathlib.FlatDeletion
