import P13.AppendixTypedReached
import P13.AppendixContextEvidence

/-! Retention preserves the outside words of an actual context as
well as the yield of a complete parse. -/
namespace P11.FixedTyping.NullableBinaryCFG.Context
variable {A N : Type*} {B : NullableBinaryCFG N A}

theorem exists_retained_context {X Y : N} (c : B.Context X Y) (p : B.Parse X) (hY : B.Reach Y) :
    ∃ d : B.retained.Context ⟨X,⟨⟨p⟩,hY.childContext c⟩⟩ ⟨Y,⟨⟨c.plug p⟩,hY⟩⟩,
      d.exterior=c.exterior := by
  induction c with
  | hole => exact ⟨.hole,rfl⟩
  | @step Y Z e d ih =>
    cases e with
    | unit h =>
      let hZ := hY.child (.unit h)
      let Q : B.Retained := ⟨Z,⟨⟨d.plug p⟩,hZ⟩⟩
      obtain ⟨q,hQ⟩ := ih hZ
      exact ⟨.step (.unit (Y:=Q) h) q,hQ⟩
    | left h p' =>
      let hZ := hY.child (.left h p')
      let hW := hY.child (.right h (d.plug p))
      let Q : B.Retained := ⟨Z,⟨⟨d.plug p⟩,hZ⟩⟩
      let R : B.Retained := ⟨_,⟨⟨p'⟩,hW⟩⟩
      obtain ⟨q,hQ⟩ := ih hZ
      refine ⟨.step (.left (Y:=Q) (Z:=R) h (p'.retain hW)) q,?_⟩
      simp [exterior,hQ]
    | right h p' =>
      let hZ := hY.child (.right h p')
      let hW := hY.child (.left h (d.plug p))
      let Q : B.Retained := ⟨Z,⟨⟨d.plug p⟩,hZ⟩⟩
      let R : B.Retained := ⟨_,⟨⟨p'⟩,hW⟩⟩
      obtain ⟨q,hQ⟩ := ih hZ
      refine ⟨.step (.right (Y:=R) (Z:=Q) h (p'.retain hW)) q,?_⟩
      simp [exterior,hQ]

end P11.FixedTyping.NullableBinaryCFG.Context

namespace P13.AppendixLG
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.OriginalThickness
variable {A N S : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
variable [Semigroup S] [Fintype S] [DecidableEq S] (G : GeneralCFG N A)

theorem retained_short_rep (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (h : LocalGroup S) {e : S} (he : e*e=e) (heK : e∈K.carrier)
    (hL : G.lang.Nonempty) {T : ℕ} (hT : G.HasShort T)
    (Y : G.binary.TypedRetained (extendTyping s)) :
    ∃ q : (G.binary.refinement (extendTyping s)).Parse Y,
      q.yield.length≤(1+P13.AppendixHeavy.constant S e*(Fintype.card S+1))*gsize G*max 1 T := by
  obtain ⟨p⟩ := Y.property.1
  obtain ⟨q,hQ,hBound⟩ := normalized_rep G s h he heK hL hT p.eraseTypes
  have hTy : extendTyping s (FreeMonoid.ofList q.yield)=Y.val.2 := by
    change extendTyping s (FreeMonoid.ofList q.yield)=_ at hQ
    rw [hQ,Parse.eraseTypes_yield]
    exact p.yield_type
  let r : (G.binary.typed (extendTyping s)).Parse Y.val :=
    (Prod.ext rfl hTy : (Y.val.1,extendTyping s (FreeMonoid.ofList q.yield))=Y.val) ▸ q.annotate
  have hR : r.yield=q.yield := by
    have cast_yield {Z Z'} (he : Z=Z') (p : (G.binary.typed (extendTyping s)).Parse Z) :
        (he ▸ p : (G.binary.typed (extendTyping s)).Parse Z').yield=p.yield := by
      subst Z'; rfl
    exact (cast_yield _ _).trans (q.annotate_yield (s:=extendTyping s))
  refine ⟨r.retain Y.property.2,?_⟩
  simpa only [Parse.retain_yield,hR] using hBound

omit [Fintype S] [DecidableEq S] in
theorem retained_short_context (s : PosWord A →ₙ* S) (P : Productive G) {T : ℕ} (hT : G.HasShort T)
    {X : N} (hX : X∈G.initial) (access : ∀ Y,Access G X Y)
    (Y : G.binary.TypedRetained (extendTyping s)) :
    ∃ (Z : G.binary.TypedRetained (extendTyping s))
      (c : (G.binary.refinement (extendTyping s)).Context Y Z),
      Z∈(G.binary.refinement (extendTyping s)).initial ∧ exteriorLen c≤2*gsize G*max 1 T := by
  obtain ⟨Z,c,hZ,hC⟩ := typed_label_short_exterior G s P hT hX access Y
  obtain ⟨p⟩ := Y.property.1
  let hReach : (G.binary.typed (extendTyping s)).Reach Z := ⟨Z,hZ,⟨.hole⟩⟩
  let Z' : G.binary.TypedRetained (extendTyping s) := ⟨Z,⟨⟨c.plug p⟩,hReach⟩⟩
  obtain ⟨q,hQ⟩ := c.exists_retained_context p hReach
  refine ⟨Z',q,hZ,?_⟩
  simpa only [exteriorLen,hQ] using hC

end P13.AppendixLG
