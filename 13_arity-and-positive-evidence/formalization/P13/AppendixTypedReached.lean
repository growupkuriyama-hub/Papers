import P13.AppendixBinaryReach

/-! Type the actual completed context with a chosen yield in the hole,
rather than searching again through its typed copies. -/
namespace P11.FixedTyping.NullableBinaryCFG.Context

open FreeMonoid
variable {N A M : Type*} {B : NullableBinaryCFG N A} [Monoid M]

def annotate (s : FreeMonoid A →* M) {X Y : N} (c : B.Context X Y) (p : B.Parse X) :
    (B.typed s).Context (X,s (ofList p.yield)) (Y,s (ofList (c.plug p).yield)) :=
  match c with
  | .hole => .hole
  | .step (X:=Y) (Y:=Z) (.unit h) d =>
    let v := s (ofList (d.plug p).yield)
    let e : (B.typed s).Edge (Y,v) (Z,v) := .unit ⟨h,rfl⟩
    .step e (d.annotate s p)
  | .step (X:=Y) (Y:=Z) (.left (Z:=U) h q) d =>
    let v := s (ofList (d.plug p).yield)
    let w := s (ofList q.yield)
    let z := s (ofList ((d.plug p).yield++q.yield))
    let e : (B.typed s).Edge (Y,z) (Z,v) :=
      .left (Z:=(U,w)) ⟨h,by exact map_mul s (ofList (d.plug p).yield) (ofList q.yield)⟩
        (q.annotate (s:=s))
    .step e (d.annotate s p)
  | .step (X:=Y) (Y:=Z) (.right (Y:=U) h q) d =>
    let v := s (ofList (d.plug p).yield)
    let w := s (ofList q.yield)
    let z := s (ofList (q.yield++(d.plug p).yield))
    let e : (B.typed s).Edge (Y,z) (Z,v) :=
      .right (Y:=(U,w)) ⟨h,by exact map_mul s (ofList q.yield) (ofList (d.plug p).yield)⟩
        (q.annotate (s:=s))
    .step e (d.annotate s p)

@[simp] theorem annotate_exterior (s : FreeMonoid A →* M) {X Y : N} (c : B.Context X Y) (p : B.Parse X) :
    (c.annotate s p).exterior=c.exterior := by
  induction c with
  | hole => rfl
  | step h d ih => cases h <;> simp [annotate,exterior,ih]

end P11.FixedTyping.NullableBinaryCFG.Context

namespace P13.AppendixLG

open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.OriginalThickness
open scoped BigOperators

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N] (G : GeneralCFG N A)

theorem original_context (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    {X Y : N} (h : Access G X Y) :
    ∃ c : G.binary.Context (old G Y) (old G X),exteriorLen c≤gsize G*max 1 T := by
  obtain ⟨r,hr⟩ := Route.simple_exists h
  obtain ⟨c,hC⟩ := reach_route G P hT r
  refine ⟨c,hC.trans (Nat.mul_le_mul_right _ ?_)⟩
  exact (r.expense_le hr (maxWidth G)).trans ((width_sum_bound G).trans (presentation_le_gsize G))

omit [DecidableEq N] [Fintype N] in
theorem parsed_terminal {ss : List (A⊕N)} {w : List A} (p : G.Parse ss w) {a : A}
    (ha : a∈w) : Sum.inl a∈ss ∨ a∈G.terminals := by
  induction p with
  | nil => simp at ha
  | letter _ ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact .inl List.mem_cons_self
    · exact (ih h).imp (List.mem_cons_of_mem _) id
  | step hr _ _ ihL ihR =>
    rcases List.mem_append.mp ha with h|h
    · rcases ihL h with hL|hL
      · exact .inr ((G.terminals_spec a).mpr ⟨_,hr,hL⟩)
      · exact .inr hL
    · exact (ihR h).imp (List.mem_cons_of_mem _) id

omit [Fintype N] in
theorem reached_wrapper_is_terminal {a : A}
    (h : G.binary.Reach (wrap G a)) (p : G.binary.Parse (wrap G a)) :
    a∈G.terminals := by
  obtain ⟨Y,hY,⟨c⟩⟩ := h
  have hA : p.yield=[a] := G.singleton_letter_yield (G.decode p)
  have hp : FreeMonoid.ofList (c.plug p).yield ∈ G.lang := by
    rw [← G.binary_lang]
    exact ⟨Y,hY,c.plug p,rfl⟩
  obtain ⟨X,_,w,hw,hEq⟩ := hp
  have hIn : a∈(c.plug p).yield := by
    have he := congrArg FreeMonoid.toList (c.plug_yield p)
    simp only [FreeMonoid.toList_ofList,FreeMonoid.toList_mul,hA] at he
    rw [he]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hIn' : a∈w := by rwa [FreeMonoid.ofList.injective hEq]
  exact (parsed_terminal G hw hIn').resolve_left (by simp)

theorem binary_short_context (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    {X : N} (access : ∀ Y,Access G X Y) {Y : G.Label}
    (p : G.binary.Parse Y) (hr : G.binary.Reach Y) :
    ∃ c : G.binary.Context Y (old G X),exteriorLen c≤2*gsize G*max 1 T := by
  have hLocal (r : G.RuleName) : r.val.2.length*max 1 T≤gsize G*max 1 T :=
    Nat.mul_le_mul_right _ (((Nat.le_succ _).trans (G.rhs_length_bound r)).trans (presentation_le_gsize G))
  rcases Y with Y|a|⟨r,ss,hs⟩
  · obtain ⟨c,hC⟩ := original_context G P hT (access Y)
    exact ⟨c,hC.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have ha := reached_wrapper_is_terminal G hr p
    obtain ⟨r,hR,hM⟩ := (G.terminals_spec a).mp ha
    obtain ⟨c,hC⟩ := original_context G P hT (access r.1)
    obtain ⟨d,hD⟩ := reach_slot G P hT ⟨r,hR⟩ hM
    refine ⟨c.comp d,?_⟩
    rw [comp_len,Nat.two_mul,Nat.add_mul]
    exact Nat.add_le_add hC (hD.trans (hLocal ⟨r,hR⟩))
  · obtain ⟨c,hC⟩ := original_context G P hT (access r.val.1)
    obtain ⟨d,hD⟩ := reach_suffix G P hT r ss hs
    refine ⟨c.comp d,?_⟩
    rw [comp_len,Nat.two_mul,Nat.add_mul]
    exact Nat.add_le_add hC (hD.trans (hLocal r))

theorem typed_label_short_exterior {S : Type*} [Semigroup S]
    (s : PosWord A →ₙ* S) (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    {X : N} (hX : X∈G.initial) (access : ∀ Y,Access G X Y)
    (Y : G.binary.TypedRetained (extendTyping s)) :
    ∃ (Z : G.Label×WithOne S) (c : (G.binary.typed (extendTyping s)).Context Y.val Z),
      Z∈(G.binary.typed (extendTyping s)).initial ∧ exteriorLen c≤2*gsize G*max 1 T := by
  obtain ⟨p⟩ := Y.property.1
  obtain ⟨c,hC⟩ := binary_short_context G P hT access p.eraseTypes Y.property.2.eraseTypes
  have hTy : extendTyping s (FreeMonoid.ofList p.eraseTypes.yield)=Y.val.2 := by
    rw [Parse.eraseTypes_yield]
    exact p.yield_type
  have hHead : (Y.val.1,extendTyping s (FreeMonoid.ofList p.eraseTypes.yield))=Y.val := Prod.ext rfl hTy
  let d := c.annotate (extendTyping s) p.eraseTypes
  refine ⟨_,hHead ▸ d,initial_old G X hX,?_⟩
  rw [cast_hole_len hHead d]
  simpa [exteriorLen,d] using hC

end P13.AppendixLG
