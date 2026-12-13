import P11.DirectWordReconstruction
import P11.NullableWordChart

/-! Finite factors, observed contexts and unit-rule reconstruction.
The data and rule inventory are explicit; no quotient equality is
used to build the table. -/
namespace P11.FixedTyping.DirectWordRec

open FreeMonoid NullableBinaryCFG
variable {A M : Type*} [DecidableEq A] [Monoid M]

/-- The two endpoints, including both endpoint cuts and the single
cut of an empty datum, are part of the actual finite enumeration. -/
def cuts (w : List A) : Finset (List A × List A) :=
  (Finset.range (w.length+1)).image (fun i => (w.take i,w.drop i))

theorem cuts_spec {w u v : List A} : (u,v) ∈ cuts w ↔ u++v=w := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact List.take_append_drop i w
  · intro h
    subst w
    exact Finset.mem_image.mpr ⟨u.length,Finset.mem_range.mpr (by simp; omega),by simp⟩

def slices (w : List A) : Finset (List A × List A × List A) :=
  (cuts w).biUnion fun a => (cuts a.2).image fun b => (a.1,b.1,b.2)

theorem slices_spec {w l x r : List A} :
    (l,x,r) ∈ slices w ↔ l++x++r=w := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,ho,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨x',r'⟩,hp,he⟩ := Finset.mem_image.mp hi
    have he₁ : u=l := (Prod.mk.inj he).1
    have he₂ : x'=x := (Prod.mk.inj (Prod.mk.inj he).2).1
    have he₃ : r'=r := (Prod.mk.inj (Prod.mk.inj he).2).2
    subst u
    subst x'
    subst r'
    rw [List.append_assoc,cuts_spec.mp hp]
    exact cuts_spec.mp ho
  · intro h
    exact Finset.mem_biUnion.mpr ⟨(l,x++r),cuts_spec.mpr (by simpa only [List.append_assoc] using h),
      Finset.mem_image.mpr ⟨(x,r),cuts_spec.mpr rfl,rfl⟩⟩

def observations (D : Finset (List A)) : Finset (List A × List A × List A) :=
  D.biUnion slices

theorem observations_spec {D : Finset (List A)} {l x r : List A} :
    (l,x,r) ∈ observations D ↔ l++x++r ∈ D := by
  simp only [observations,Finset.mem_biUnion,slices_spec]
  exact ⟨fun ⟨_,h,e⟩ => e.symm ▸ h, fun h => ⟨_,h,rfl⟩⟩

def factors (D : Finset (List A)) : Finset (List A) :=
  (observations D).image (fun t => t.2.1)

def contexts (D : Finset (List A)) (x : List A) : Finset (List A × List A) :=
  ((observations D).filter (fun t => t.2.1=x)).image (fun t => (t.1,t.2.2))

theorem contexts_spec {D : Finset (List A)} {l x r : List A} :
    (l,r) ∈ contexts D x ↔ l++x++r ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨l',x',r'⟩,hm,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨ho,he⟩ := Finset.mem_filter.mp hm
    change x'=x at he
    subst x'
    exact observations_spec.mp ho
  · intro h
    exact Finset.mem_image.mpr ⟨(l,x,r),Finset.mem_filter.mpr
      ⟨observations_spec.mpr h,rfl⟩,rfl⟩

theorem factors_spec {D : Finset (List A)} {x : List A} :
    x ∈ factors D ↔ ∃ l r, l++x++r ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨l,y,r⟩,ho,hy⟩ := Finset.mem_image.mp h
    change y=x at hy
    subst y
    exact ⟨l,r, observations_spec.mp ho⟩
  · rintro ⟨l,r,h⟩
    exact Finset.mem_image.mpr ⟨(l,x,r),observations_spec.mpr h,rfl⟩

def data (D : Finset (List A)) : Set (FreeMonoid A) := {w | w.toList ∈ D}

theorem factor_data_spec {D : Finset (List A)} {x : List A} :
    Factor (data D) (ofList x) ↔ x ∈ factors D := by
  rw [factors_spec]
  constructor
  · rintro ⟨l,r,h⟩
    exact ⟨l.toList,r.toList,by simpa [data] using h⟩
  · rintro ⟨l,r,h⟩
    exact ⟨ofList l,ofList r,by simpa [data] using h⟩

abbrev WordName (D : Finset (List A)) := ↥(factors D)

def observed {D : Finset (List A)} (X : WordName D) : Observed (data D) :=
  ⟨ofList X.val, factor_data_spec.mpr X.property⟩

def wordName {D : Finset (List A)} (x : Observed (data D)) : WordName D :=
  ⟨x.val.toList, factor_data_spec.mp (by simpa using x.property)⟩

@[simp] theorem observed_wordName {D : Finset (List A)} (x : Observed (data D)) :
    observed (wordName x) = x := by
  apply Subtype.ext
  exact ofList_toList _

@[simp] theorem wordName_observed {D : Finset (List A)} (X : WordName D) :
    wordName (observed X) = X := Subtype.ext rfl

variable [DecidableEq M]

/-- Two recorded contexts must match in both their left and their
right words; sharing just one boundary is never enough. -/
def related (s : FreeMonoid A →* M) (D : Finset (List A)) (x y : List A) : Bool :=
  decide (s (ofList x) = s (ofList y)) && decide ((contexts D x ∩ contexts D y).Nonempty)

theorem related_spec (s : FreeMonoid A →* M) {D : Finset (List A)} (x y : WordName D) :
    related s D x.val y.val = true ↔ edge s (data D) (observed x) (observed y) := by
  simp only [related, Bool.and_eq_true, decide_eq_true_eq, edge, observed,
    Finset.Nonempty, Finset.mem_inter, Prod.exists, contexts_spec]
  constructor
  · rintro ⟨he,l,r,hx,hy⟩
    exact ⟨he,ofList l,ofList r,by simpa [data] using hx,by simpa [data] using hy⟩
  · rintro ⟨he,l,r,hx,hy⟩
    exact ⟨he,l.toList,r.toList,by simpa [data] using hx,by simpa [data] using hy⟩

variable [Fintype A]

/-- Simulate the generated equivalence by unit rules. The directed
edge relation is symmetric; cycles are intentional and the finite
membership chart handles them. Every literal or concatenation rule
uses exactly the factor candidates in the paper's quotient grammar. -/
def wordTable (s : FreeMonoid A →* M) (D : Finset (List A)) : RuleTable (WordName D) A where
  initial := Finset.univ.filter (fun X => X.val ∈ D)
  empty := Finset.univ.filter (fun X => X.val=[])
  letter := Finset.univ.filter (fun p => p.1.val=[p.2])
  unit := Finset.univ.filter (fun p => related s D p.1.val p.2.val = true)
  pair := Finset.univ.filter (fun p => p.1.val=p.2.1.val++p.2.2.val)

theorem wordTable_initial (s : FreeMonoid A →* M) {D : Finset (List A)} (X : WordName D) :
    X ∈ (wordTable s D).raw.initial ↔ X.val ∈ D := by simp [wordTable,RuleTable.raw]

theorem wordTable_empty (s : FreeMonoid A →* M) {D : Finset (List A)} (X : WordName D) :
    (wordTable s D).raw.empty X ↔ X.val=[] := by simp [wordTable,RuleTable.raw]

theorem wordTable_letter (s : FreeMonoid A →* M) {D : Finset (List A)} (X : WordName D) (a : A) :
    (wordTable s D).raw.terminal X a ↔ X.val=[a] := by simp [wordTable,RuleTable.raw]

theorem wordTable_unit (s : FreeMonoid A →* M) {D : Finset (List A)} (X Y : WordName D) :
    (wordTable s D).raw.single X Y ↔ edge s (data D) (observed X) (observed Y) := by
  simp [wordTable,RuleTable.raw,related_spec]

theorem wordTable_pair (s : FreeMonoid A →* M) {D : Finset (List A)} (X Y Z : WordName D) :
    (wordTable s D).raw.pair X Y Z ↔ X.val=Y.val++Z.val := by simp [wordTable,RuleTable.raw]

end P11.FixedTyping.DirectWordRec
