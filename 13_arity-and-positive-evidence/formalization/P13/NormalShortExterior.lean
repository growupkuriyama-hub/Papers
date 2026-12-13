import P13.ShortExteriorLearner
import P11.GeneralPositiveThickness

/-! Short exteriors use the original nullable grammar's labels,
not the typed labels or their potentially long shortest yields. -/
namespace P13.ShortExterior
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG FreeMonoid

variable {N A : Type*} {G : NullableBinaryCFG N A}

theorem Context.short_exterior {H X : N} {T : ℕ} (c : G.Context H X) (hT : G.HasShort T) :
    ∃ q : G.Context H X, exteriorSize q.exterior≤c.depth*T := by
  induction c with
  | hole => exact ⟨.hole,by simp [Context.exterior,exteriorSize,Context.depth]⟩
  | step e c ih =>
    obtain ⟨d,hd⟩ := ih
    cases e with
    | unit h =>
      exact ⟨.step (.unit h) d,hd.trans (by simp [Context.depth,Nat.add_mul])⟩
    | left h p =>
      obtain ⟨q,hq⟩ := hT p
      change (ofList q.yield).length≤T at hq
      refine ⟨.step (.left h q) d,?_⟩
      simp only [Context.exterior,exteriorSize,FreeMonoid.length_mul,
        Context.depth,Nat.add_mul,Nat.one_mul] at *
      omega
    | right h p =>
      obtain ⟨q,hq⟩ := hT p
      change (ofList q.yield).length≤T at hq
      refine ⟨.step (.right h q) d,?_⟩
      simp only [Context.exterior,exteriorSize,FreeMonoid.length_mul,
        Context.depth,Nat.add_mul,Nat.one_mul] at *
      omega

theorem short_reaching [Fintype N] {X : N} (reachable : G.Reach X)
    {T : ℕ} (short : G.HasShort T) :
    ∃ Y∈G.initial, ∃ c : G.Context X Y, exteriorSize c.exterior≤Fintype.card N*T := by
  obtain ⟨Y,hY,⟨c⟩⟩ := reachable
  obtain ⟨d,hd⟩ := c.exists_shortest_depth
  obtain ⟨e,he⟩ := Context.short_exterior d short
  exact ⟨Y,hY,e,he.trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hd))⟩

theorem retained_reaches (X : G.Retained) : G.retained.Reach X := by
  obtain ⟨p⟩ := G.retained_trail X
  induction p with
  | root h => exact ⟨_,h,⟨.hole⟩⟩
  | snoc _ edge ih =>
    cases edge with
    | unit h => exact ih.child (.unit h)
    | left h =>
      obtain ⟨q⟩ := G.retained_productive _
      exact ih.child (.left h q)
    | right h =>
      obtain ⟨q⟩ := G.retained_productive _
      exact ih.child (.right h q)

theorem nullable_short_of_positive {T : ℕ} (h : BinaryCFG.HasShort G.positive T) : G.HasShort T := by
  intro X p
  by_cases hp : p.yield=[]
  · exact ⟨p,by simp [hp]⟩
  obtain ⟨q,hq⟩ := p.toPositive hp
  obtain ⟨r,hr⟩ := h q
  obtain ⟨u,hu⟩ := positive_parse_lift r
  exact ⟨u,by rwa [hu]⟩

theorem typed_short_exteriors [Finite N] {M : Type*} [Monoid M] {s : Word A →* M}
    {T : ℕ} (short : G.retained.HasShort T) :
    letI : Fintype G.Retained := Fintype.ofFinite _
    Nonempty (Exteriors (G.refinement s) (Fintype.card G.Retained*T)) := by
  classical
  letI : Fintype G.Retained := Fintype.ofFinite _
  have get (X : G.TypedRetained s) :
      ∃ (c : Word A × Word A), exteriorSize c≤Fintype.card G.Retained*T ∧
        ∀ p : (G.refinement s).Parse X, plugWord c (ofList p.yield)∈(G.refinement s).lang := by
    obtain ⟨q⟩ := (G.typed s).retained_productive X
    let hR := X.property.2.eraseTypes
    let Y : G.Retained := ⟨X.val.1,⟨⟨q.forgetRetained.eraseTypes⟩,hR⟩⟩
    obtain ⟨Z,hZ,c,hc⟩ := short_reaching (retained_reaches Y) short
    refine ⟨c.exterior,hc,?_⟩
    intro p
    let q' : G.retained.Parse Y := p.forgetRetained.eraseTypes.retain hR
    have hy : q'.yield=p.yield := by simp [q']
    have hmem : ofList (c.plug q').yield∈G.retained.lang := ⟨Z,hZ,c.plug q',rfl⟩
    rw [Context.plug_yield,hy] at hmem
    rwa [refinement_lang,G.retained_lang] at *
  choose c hCost hAccept using get
  exact ⟨⟨c,hCost,fun p => hAccept _ p⟩⟩

end P13.ShortExterior
