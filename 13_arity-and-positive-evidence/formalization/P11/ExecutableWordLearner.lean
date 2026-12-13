import P11.WordReconstructionTable
import P11.WordLearnerEvidence

/-! Semantic bridge from the finite factor table with unit edges
to the quotient grammar of the paper. This supplies an executable
Boolean membership test to the actual first-repeat word learner. -/
namespace P11.FixedTyping.DirectWordRec

open FreeMonoid NullableBinaryCFG

variable {A M : Type*} [Fintype A] [DecidableEq A] [Monoid M] [DecidableEq M]
variable {s : FreeMonoid A →* M} {D : Finset (List A)}

omit [Fintype A] [DecidableEq A] [DecidableEq M] in
private theorem edge_symm {x y : Observed (data D)} (h : edge s (data D) x y) :
    edge s (data D) y x := by
  obtain ⟨ht,l,r,hx,hy⟩ := h
  exact ⟨ht.symm,l,r,hy,hx⟩

/-- Unit bridges provide both directions for an entire generated
equivalence, not just for one pair of observations. -/
theorem wordTable_yield_iff_of_equiv {x y : Observed (data D)}
    (h : Relation.EqvGen (edge s (data D)) x y) (w : List A) :
    (∃ p : (wordTable s D).raw.Parse (wordName x), p.yield=w) ↔
      (∃ p : (wordTable s D).raw.Parse (wordName y), p.yield=w) := by
  induction h with
  | rel x y he =>
    have hxy : (wordTable s D).raw.single (wordName x) (wordName y) :=
      (wordTable_unit s _ _).mpr (by simpa using he)
    have hyx : (wordTable s D).raw.single (wordName y) (wordName x) :=
      (wordTable_unit s _ _).mpr (by simpa using edge_symm he)
    exact ⟨fun ⟨p,hp⟩ => ⟨.unit hyx p,hp⟩,fun ⟨p,hp⟩ => ⟨.unit hxy p,hp⟩⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem wordTable_parse_sound {X : WordName D} (p : (wordTable s D).raw.Parse X) :
    ∃ q : (grammar s (data D)).Parse (classOf s (observed X)), q.yield=p.yield := by
  induction p with
  | @empty X h =>
    have he := (wordTable_empty s X).mp h
    exact ⟨.empty ⟨observed X,by simp [observed,he],rfl⟩,rfl⟩
  | @leaf X a h =>
    have he := (wordTable_letter s X a).mp h
    exact ⟨.leaf (a := a) ⟨observed X,by simp [observed,he],rfl⟩,rfl⟩
  | @unit X Y h p ih =>
    have he : classOf s (observed X) = classOf s (observed Y) :=
      Quotient.sound (.rel _ _ ((wordTable_unit s X Y).mp h))
    rw [he]
    exact ih
  | @fork X Y Z h p q ihp ihq =>
    obtain ⟨p',hp'⟩ := ihp
    obtain ⟨q',hq'⟩ := ihq
    have he := (wordTable_pair s X Y Z).mp h
    have hx : (observed X).val = (observed Y).val*(observed Z).val := by
      simp [observed,he]
    exact ⟨.fork ⟨observed X,observed Y,observed Z,hx,rfl,rfl,rfl⟩ p' q',
      by simp [Parse.yield,hp',hq']⟩

private theorem lift_to_name {X : WordName D} {x : Observed (data D)} {w : List A}
    (h : classOf s x = classOf s (observed X))
    (p : (wordTable s D).raw.Parse (wordName x)) (hp : p.yield=w) :
    ∃ q : (wordTable s D).raw.Parse X, q.yield=w := by
  have he : Relation.EqvGen (edge s (data D)) x (observed X) := Quotient.exact h
  simpa only [wordName_observed] using (wordTable_yield_iff_of_equiv he w).mp ⟨p,hp⟩

theorem wordTable_parse_complete {c : Label s (data D)} (p : (grammar s (data D)).Parse c) :
    ∀ X : WordName D, classOf s (observed X)=c →
    ∃ q : (wordTable s D).raw.Parse X, q.yield=p.yield := by
  induction p with
  | empty h =>
    intro X hX
    obtain ⟨x,hx,hc⟩ := h
    have hp : (wordTable s D).raw.empty (wordName x) := (wordTable_empty s _).mpr
      (by simp [wordName,hx])
    exact lift_to_name (hc.trans hX.symm) (.empty hp) rfl
  | @leaf c a h =>
    intro X hX
    obtain ⟨x,hx,hc⟩ := h
    have hp : (wordTable s D).raw.terminal (wordName x) a := (wordTable_letter s _ a).mpr
      (by simp [wordName,hx])
    exact lift_to_name (hc.trans hX.symm) (.leaf hp) rfl
  | unit h _ _ => exact False.elim h
  | fork h p q ihp ihq =>
    intro X hX
    obtain ⟨x,y,z,hxyz,hxc,hyc,hzc⟩ := h
    obtain ⟨p',hp'⟩ := ihp (wordName y) (by simpa using hyc)
    obtain ⟨q',hq'⟩ := ihq (wordName z) (by simpa using hzc)
    have hpr : (wordTable s D).raw.pair (wordName x) (wordName y) (wordName z) :=
      (wordTable_pair s _ _ _).mpr (by simp [wordName,hxyz])
    exact lift_to_name (hxc.trans hX.symm) (.fork hpr p' q') (by simp [Parse.yield,hp',hq'])

theorem wordTable_lang (s : FreeMonoid A →* M) (D : Finset (List A)) :
    (wordTable s D).raw.lang = (grammar s (data D)).lang := by
  ext w
  constructor
  · rintro ⟨X,hX,p,rfl⟩
    obtain ⟨q,hq⟩ := wordTable_parse_sound p
    exact ⟨_,⟨observed X,(wordTable_initial s X).mp hX,rfl⟩,q,by rw [hq]⟩
  · rintro ⟨c,⟨x,hx,hc⟩,p,rfl⟩
    obtain ⟨q,hq⟩ := wordTable_parse_complete p (wordName x) (by simpa using hc)
    exact ⟨wordName x,(wordTable_initial s _).mpr hx,q,by rw [hq]⟩

omit [Fintype A] in
theorem data_of_image (D : Finset (FreeMonoid A)) :
    data (D.image FreeMonoid.toList) = (D : Set (FreeMonoid A)) := by
  ext w
  change w.toList ∈ D.image FreeMonoid.toList ↔ w ∈ D
  simp [FreeMonoid.toList.injective.eq_iff]

def accepts (s : FreeMonoid A →* M) (D : Finset (FreeMonoid A)) (w : FreeMonoid A) : Bool :=
  (wordTable s (D.image FreeMonoid.toList)).acceptsWord w.toList

theorem accepts_spec (s : FreeMonoid A →* M) (D : Finset (FreeMonoid A)) (w : FreeMonoid A) :
    accepts s D w = true ↔ w ∈ (grammar s (D : Set (FreeMonoid A))).lang := by
  rw [accepts,RuleTable.acceptsWord_spec,wordTable_lang,data_of_image,ofList_toList]

/-- Equality used by the executable learner compares word spellings. -/
def wordListDecEq : DecidableEq (FreeMonoid A) := fun x y =>
  decidable_of_iff (x.toList=y.toList) FreeMonoid.toList.injective.eq_iff

local instance : DecidableEq (FreeMonoid A) := wordListDecEq

/-- The runtime representation of a hypothesis is its finite data
code. Its interpretation is exactly the paper's reconstructed language. -/
def executableMachine (s : FreeMonoid A →* M) : TextLearner.Machine (FreeMonoid A) :=
  wordMachine s (accepts s) (accepts_spec s)

theorem executableMachine_txtEx {L : Set (FreeMonoid A)} {F : Finset (FreeMonoid A)}
    (hS : WordSubst L s) (hF : Characteristic s L F) :
    TxtExOn (executableMachine s).hyp (executableMachine s).lang L :=
  wordMachine_txtEx hS hF (accepts_spec s)

theorem executableMachine_cheapest_lock {L : Set (FreeMonoid A)} {F : Finset (FreeMonoid A)}
    (hL : L.Nonempty) (hF : Characteristic s L F) :
    ∃ a ∈ F, (∀ w ∈ F, a.length+1 ≤ w.length+1) ∧
      ∃ σ, SemanticLock (executableMachine s).hyp (executableMachine s).lang L σ ∧
        (σ.map fun w => w.length+1).sum = (∑ w ∈ F, (w.length+1)) + (a.length+1) :=
  (executableMachine s).locking_min_cost hF (characteristic_nonempty hL hF)
    (fun w => w.length+1)

end P11.FixedTyping.DirectWordRec
