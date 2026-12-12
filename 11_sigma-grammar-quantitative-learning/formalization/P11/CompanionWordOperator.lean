import P11.ExecutableWordLearner

/-! The companion's reconstruction grammar (arXiv:1409.6247v5,
§4.1) uses positive observed factors, literal unit edges, and a fresh
start. This module does not identify that syntax with the quotient
grammar; it compares their generated languages. -/
namespace P11.FixedTyping.Companion

open FreeMonoid NullableBinaryCFG DirectWordRec

variable {A S : Type*} [DecidableEq A] [Semigroup S]

abbrev Name (D : Finset (List A)) := {x : WordName D // x.val ≠ []}
abbrev Label (D : Finset (List A)) := Option (Name D)

def Name.word {D : Finset (List A)} (x : Name D) : PosWord A :=
  ⟨ofList x.val.val, fun h => x.property (FreeMonoid.ofList.injective h)⟩

/-- The companion's direct positive context edge, with both outer
words observed at the very same pair of cuts. -/
def linked (s : PosWord A →ₙ* S) (D : Finset (List A)) (x y : Name D) : Prop :=
  s x.word = s y.word ∧
    ∃ l r, l ++ x.val.val ++ r ∈ D ∧ l ++ y.val.val ++ r ∈ D

def lexical {D : Finset (List A)} (q : Label D) (a : A) : Prop :=
  match q with
  | some x => x.val.val = [a]
  | none => False

def unit (s : PosWord A →ₙ* S) (D : Finset (List A)) (p q : Label D) : Prop :=
  match p, q with
  | none, some y => y.val.val ∈ D
  | some x, some y => linked s D x y
  | _, _ => False

def concat {D : Finset (List A)} (p q r : Label D) : Prop :=
  match p, q, r with
  | some x, some y, some z => x.val.val = y.val.val ++ z.val.val
  | _, _, _ => False

/-- Literal rules B/U/L/S of the companion, keeping its own nonterminal
inventory and unique start. The only empty production is at that start,
and only when the empty datum has actually been observed. -/
def recGrammar (s : PosWord A →ₙ* S) (D : Finset (List A)) : NullableBinaryCFG (Label D) A where
  initial := {none}
  terminal := lexical
  single := unit s D
  pair := concat
  empty q := q=none ∧ [] ∈ D

theorem linked_iff (s : PosWord A →ₙ* S) (D : Finset (List A)) (x y : Name D) :
    linked s D x y ↔ edge (extendTyping s) (data D) (observed x.val) (observed y.val) := by
  have ht : extendTyping s (observed x.val).val = extendTyping s (observed y.val).val ↔
      s x.word = s y.word := by
    change extendTyping s x.word.val = extendTyping s y.word.val ↔ _
    rw [extendTyping_pos,extendTyping_pos]
    exact ⟨Option.some.inj,congrArg some⟩
  constructor
  · rintro ⟨h,l,r,hx,hy⟩
    exact ⟨ht.mpr h,ofList l,ofList r,by simpa [data,observed] using hx,
      by simpa [data,observed] using hy⟩
  · rintro ⟨h,l,r,hx,hy⟩
    exact ⟨ht.mp h,l.toList,r.toList,by simpa [data,observed] using hx,
      by simpa [data,observed] using hy⟩



section Bridge

variable [Fintype A] [DecidableEq S] {s : PosWord A →ₙ* S} {D : Finset (List A)}

local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

omit [Fintype A] [DecidableEq S] in
private theorem spelling_empty_of_type {x : WordName D}
    (h : extendTyping s (ofList x.val) = 1) : x.val=[] := by
  by_contra hx
  let p : Name D := ⟨x,hx⟩
  change extendTyping s p.word.val = 1 at h
  rw [extendTyping_pos] at h
  exact WithOne.coe_ne_one h

private theorem unit_empty_iff {x y : WordName D}
    (h : (wordTable (extendTyping s) D).raw.single x y) : x.val=[] ↔ y.val=[] := by
  have ht := ((wordTable_unit (extendTyping s) x y).mp h).1
  change extendTyping s (ofList x.val) = extendTyping s (ofList y.val) at ht
  constructor
  · intro hx
    rw [hx,ofList_nil,map_one] at ht
    exact spelling_empty_of_type ht.symm
  · intro hy
    rw [hy,ofList_nil,map_one] at ht
    exact spelling_empty_of_type ht

/-- In the raw word table the fresh empty name cannot mix with old
identity names or produce nonempty material. Conversely no positive
name can derive epsilon. -/
theorem raw_yield_nil_iff {x : WordName D} (p : (wordTable (extendTyping s) D).raw.Parse x) :
    p.yield=[] ↔ x.val=[] := by
  induction p with
  | empty h => simp [Parse.yield,(wordTable_empty (extendTyping s) _).mp h]
  | @leaf x a h => simp [Parse.yield,(wordTable_letter (extendTyping s) x a).mp h]
  | unit h _ ih => exact ih.trans (unit_empty_iff h).symm
  | fork h p q ihp ihq =>
    have he := (wordTable_pair (extendTyping s) _ _ _).mp h
    simp only [Parse.yield,he,List.append_eq_nil_iff,ihp,ihq]

/-- Eliminate empty splits and retain actual shared-context unit rules. -/
theorem raw_positive_to_companion {x : WordName D}
    (p : (wordTable (extendTyping s) D).raw.Parse x) (hx : x.val ≠ []) :
    ∃ q : (recGrammar s D).Parse (some ⟨x,hx⟩), q.yield = p.yield := by
  induction p with
  | empty h => exact (hx ((wordTable_empty (extendTyping s) _).mp h)).elim
  | @leaf x a h => exact ⟨.leaf ((wordTable_letter (extendTyping s) x a).mp h),rfl⟩
  | @unit x y h p ih =>
    have hy : y.val ≠ [] := fun hy => hx ((unit_empty_iff h).mpr hy)
    obtain ⟨q,hq⟩ := ih hy
    have hh := (wordTable_unit (extendTyping s) x y).mp h
    exact ⟨.unit (Y := some ⟨y,hy⟩) ((linked_iff s D ⟨x,hx⟩ ⟨y,hy⟩).mpr hh) q,hq⟩
  | @fork x y z h p q ihp ihq =>
    have he := (wordTable_pair (extendTyping s) x y z).mp h
    by_cases hy : y.val=[]
    · have hz : z.val≠[] := fun hz => hx (by simpa [hy,hz] using he)
      have hxz : x=z := Subtype.ext (by simpa [hy] using he)
      have hp := (raw_yield_nil_iff p).mpr hy
      obtain ⟨w,hw⟩ := ihq hz
      subst x
      exact ⟨w,by simp only [Parse.yield,hp,List.nil_append,hw]⟩
    · by_cases hz : z.val=[]
      · have hxy : x=y := Subtype.ext (by simpa [hz] using he)
        have hq := (raw_yield_nil_iff q).mpr hz
        obtain ⟨w,hw⟩ := ihp hy
        subst x
        exact ⟨w,by simp only [Parse.yield,hq,List.append_nil,hw]⟩
      · obtain ⟨p',hp⟩ := ihp hy
        obtain ⟨q',hq⟩ := ihq hz
        exact ⟨.fork (Y := some ⟨y,hy⟩) (Z := some ⟨z,hz⟩) he p' q', by simp only [Parse.yield,hp,hq]⟩

/-- Conversely each positive bracketed companion rule is literally
present in the undecorated word table. The synthetic start cannot
occur as an operand. -/
theorem companion_positive_to_raw {X : Label D} (p : (recGrammar s D).Parse X) :
    ∀ x : Name D, X=some x →
      ∃ q : (wordTable (extendTyping s) D).raw.Parse x.val, q.yield=p.yield := by
  induction p with
  | empty h =>
    intro x hx
    exact (Option.some_ne_none _ (hx.symm.trans h.1)).elim
  | @leaf X a h =>
    intro x hx
    subst X
    exact ⟨.leaf ((wordTable_letter (extendTyping s) x.val a).mpr h),rfl⟩
  | @unit X Y h p ih =>
    intro x hx
    subst X
    cases Y with
    | none => exact False.elim h
    | some y =>
      obtain ⟨q,hq⟩ := ih y rfl
      exact ⟨.unit ((wordTable_unit (extendTyping s) x.val y.val).mpr
        ((linked_iff s D x y).mp h)) q,hq⟩
  | @fork X Y Z h p q ihp ihq =>
    intro x hx
    subst X
    cases Y with
    | none => exact False.elim h
    | some y =>
      cases Z with
      | none => exact False.elim h
      | some z =>
        obtain ⟨u,hu⟩ := ihp y rfl
        obtain ⟨v,hv⟩ := ihq z rfl
        exact ⟨.fork ((wordTable_pair (extendTyping s) x.val y.val z.val).mpr h)
          u v, by simp only [Parse.yield,hu,hv]⟩

theorem companion_lang_eq_raw (s : PosWord A →ₙ* S) (D : Finset (List A)) :
    (recGrammar s D).lang = (wordTable (extendTyping s) D).raw.lang := by
  ext w
  constructor
  · rintro ⟨X,hX,p,rfl⟩
    have hx : X = none := Set.mem_singleton_iff.mp hX
    subst X
    cases p with
    | empty h =>
      let z : WordName D := ⟨[], factors_spec.mpr ⟨[],[],h.2⟩⟩
      exact ⟨z,(wordTable_initial (extendTyping s) z).mpr h.2,
        .empty ((wordTable_empty (extendTyping s) z).mpr rfl),rfl⟩
    | leaf h => exact False.elim h
    | @unit _ Y h p =>
      cases Y with
      | none => exact False.elim h
      | some y =>
        obtain ⟨q,hq⟩ := companion_positive_to_raw p y rfl
        exact ⟨y.val,(wordTable_initial (extendTyping s) y.val).mpr h,q,by rw [hq]; rfl⟩
    | fork h _ _ => exact False.elim h
  · rintro ⟨x,hx,p,rfl⟩
    have hi := (wordTable_initial (extendTyping s) x).mp hx
    have hnone : none ∈ (recGrammar s D).initial := Set.mem_singleton _
    by_cases hn : x.val=[]
    · exact ⟨none,hnone,.empty ⟨rfl,hn ▸ hi⟩,by rw [(raw_yield_nil_iff p).mpr hn]; rfl⟩
    · obtain ⟨q,hq⟩ := raw_positive_to_companion p hn
      exact ⟨none,hnone,.unit (Y := some ⟨x,hn⟩) hi q,by simp only [Parse.yield,hq]⟩

/-- Observing epsilon as a factor is not enough for the companion's
start epsilon production: epsilon must actually be a datum. -/
theorem companion_epsilon_iff (s : PosWord A →ₙ* S) (D : Finset (List A)) :
    (1 : FreeMonoid A) ∈ (recGrammar s D).lang ↔ [] ∈ D := by
  constructor
  · rw [companion_lang_eq_raw]
    rintro ⟨x,hx,p,hp⟩
    have hn : p.yield=[] := FreeMonoid.ofList.injective hp
    exact ((raw_yield_nil_iff p).mp hn) ▸ ((wordTable_initial (extendTyping s) x).mp hx)
  · intro hd
    exact ⟨none,Set.mem_singleton _,.empty ⟨rfl,hd⟩,rfl⟩

theorem companion_lang (s : PosWord A →ₙ* S) (D : Finset (List A)) :
    (recGrammar s D).lang = (DirectWordRec.grammar (extendTyping s) (data D)).lang :=
  (companion_lang_eq_raw s D).trans (wordTable_lang _ _)

end Bridge

end P11.FixedTyping.Companion
