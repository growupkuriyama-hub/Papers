import P10.MacroGrammar
import P10.RareFamily

namespace P10

def Template.ground {S : Signature.{0}} {X : Type} : Term S → Template S X
  | .node f cs => .node f (fun i => ground (cs i))

def Template.applyContext {S : Signature.{0}} {X : Type} :
    Context S → Template S X → Template S X
  | .hole, p => p
  | .step f j side c, p =>
    .node f fun i => if h : i = j then applyContext c p else ground (side i h)

def Template.applyPair {S : Signature.{0}} {X : Type}
    (r : Rooted2 S) (p q : Template S X) : Template S X :=
  .node r.symbol fun i =>
    if h : i = r.left then applyContext r.leftContext p
    else if k : i = r.right then applyContext r.rightContext q
    else ground (r.side i h k)

theorem Template.matches_ground {S : Signature.{0}} {X : Type}
    (L : X → Term S → Prop) (u t : Term S) :
    Matches L (ground u) t ↔ t = u := by
  induction u generalizing t with
  | node f cs ih =>
    constructor
    · intro hm
      cases t with
      | node g ds =>
        obtain ⟨e,hh⟩ := matches_node_inv hm
        subst g
        exact congrArg (Term.node f) (funext fun i => (ih i _).mp (hh i))
    · rintro rfl
      exact .node (fun i => (ih i _).mpr rfl)

theorem Template.matches_context {S : Signature.{0}} {X : Type}
    (L : X → Term S → Prop) (c : Context S) (p : Template S X) (t : Term S) :
    Matches L (applyContext c p) t ↔
      ∃ u, Matches L p u ∧ t = c.fill u := by
  induction c generalizing t with
  | hole => exact ⟨fun h => ⟨t,h,rfl⟩, fun ⟨u,h,he⟩ => he.symm ▸ h⟩
  | step f j side c ih =>
    constructor
    · intro h
      cases t with
      | node g ts =>
        obtain ⟨e,hh⟩ := matches_node_inv h
        subst g
        have hfocus : Matches L (applyContext c p) (ts j) := by
          have hj := hh j
          simpa only [dif_pos rfl] using hj
        obtain ⟨u,hu,hfu⟩ := (ih _).mp hfocus
        refine ⟨u,hu,?_⟩
        simp only [Context.fill]
        congr 1
        funext i
        by_cases hi : i=j
        · subst i
          simpa only [dif_pos rfl] using hfu
        · simpa only [dif_neg hi] using
            (matches_ground L (side i hi) (ts i)).mp (by
              have hi' := hh i
              simpa only [dif_neg hi] using hi')
    · rintro ⟨u,hu,rfl⟩
      apply Matches.node
      intro i
      by_cases hi : i=j
      · subst i
        simpa only [dif_pos rfl] using (ih (c.fill u)).mpr ⟨u,hu,rfl⟩
      · simpa only [dif_neg hi] using (matches_ground L (side i hi) (side i hi)).mpr rfl

theorem Template.matches_pair {S : Signature.{0}} {X : Type}
    (L : X → Term S → Prop) (r : Rooted2 S) (p q : Template S X) (t : Term S) :
    Matches L (applyPair r p q) t ↔
      ∃ u v, Matches L p u ∧ Matches L q v ∧ t = r.fill u v := by
  constructor
  · intro h
    cases t with
    | node g ts =>
      obtain ⟨e,hh⟩ := matches_node_inv h
      subst g
      have hl : Matches L (applyContext r.leftContext p) (ts r.left) := by
        simpa only [dif_pos rfl] using hh r.left
      have hr : Matches L (applyContext r.rightContext q) (ts r.right) := by
        simpa only [dif_neg (Ne.symm r.distinct), dif_pos rfl] using hh r.right
      obtain ⟨u,hu,huf⟩ := (matches_context L r.leftContext p _).mp hl
      obtain ⟨v,hv,hvf⟩ := (matches_context L r.rightContext q _).mp hr
      refine ⟨u,v,hu,hv,?_⟩
      simp only [Rooted2.fill]
      congr 1
      funext i
      by_cases hi : i = r.left
      · subst i
        simpa only [dif_pos rfl] using huf
      by_cases hj : i = r.right
      · subst i
        simpa only [dif_neg hi, dif_pos rfl] using hvf
      · simpa only [dif_neg hi, dif_neg hj] using
          (matches_ground L (r.side i hi hj) (ts i)).mp (by
            have hh' := hh i
            simpa only [dif_neg hi, dif_neg hj] using hh')
  · rintro ⟨u,v,hu,hv,rfl⟩
    apply Matches.node
    intro i
    by_cases hi : i = r.left
    · subst i
      simpa only [dif_pos rfl] using
        (matches_context L r.leftContext p _).mpr ⟨u,hu,rfl⟩
    by_cases hj : i = r.right
    · subst i
      simpa only [dif_neg hi, dif_pos rfl] using
        (matches_context L r.rightContext q _).mpr ⟨v,hv,rfl⟩
    · simpa only [dif_neg hi, dif_neg hj] using
        (matches_ground L (r.side i hi hj) (r.side i hi hj)).mpr rfl

def Template.spoil {S : Signature.{0}} {X : Type} (r : Rooted2 S)
    (good bad : Term S) (p : Template S X) : Template S X :=
  applyPair r (ground good) (applyPair r p (ground bad))

theorem Template.matches_spoil {S : Signature.{0}} {X : Type}
    (L : X → Term S → Prop) (r : Rooted2 S) (good bad : Term S)
    (p : Template S X) (t : Term S) :
    Matches L (spoil r good bad p) t ↔
      ∃ u, Matches L p u ∧ t = r.spoiler good bad u := by
  unfold spoil Rooted2.spoiler
  constructor
  · intro h
    obtain ⟨x,y,hx,hy,ht⟩ := (matches_pair L r _ _ _).mp h
    obtain ⟨u,v,hu,hv,hy'⟩ := (matches_pair L r _ _ _).mp hy
    have hx' := (matches_ground L good x).mp hx
    have hv' := (matches_ground L bad v).mp hv
    exact ⟨u,hu,by rw [ht,hx',hy',hv']⟩
  · rintro ⟨u,hu,rfl⟩
    apply (matches_pair L r _ _ _).mpr
    refine ⟨good,r.fill u bad,(matches_ground L good good).mpr rfl,?_,rfl⟩
    exact (matches_pair L r _ _ _).mpr ⟨u,bad,hu,(matches_ground L bad bad).mpr rfl,rfl⟩

end P10
