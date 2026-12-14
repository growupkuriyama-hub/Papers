import P13.WordRuntime.MeteredWordRules

/-! The metered compiler's labels are spelled words, not abstract
quotient codes. Its literal, unit and binary rules generate the same
language as the certified finite factor table, hence as Wrec. -/
namespace P11.WordWork.Factors

open FreeMonoid P11.FixedTyping P11.FixedTyping.DirectWordRec NullableBinaryCFG

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def SpelledRules.raw (R : SpelledRules A) : NullableBinaryCFG (List A) A where
  initial := {x | x ∈ R.initial}
  empty x := x ∈ R.empty
  terminal x a := (x,a) ∈ R.letter
  single x y := (x,y) ∈ R.unit
  pair x y z := (x,y,z) ∈ R.pair

variable {f : A → S} {ds : List (List A)}

private theorem name_iff {x : List A} :
    x ∈ (compile f ds).value.names ↔ x ∈ factors ds.toFinset := by
  simp only [compile_names, factors_spec, List.mem_toFinset]

variable [Fintype A]
private abbrev old (f : A → S) (ds : List (List A)) :=
  wordTable (tableTyping f) ds.toFinset

private theorem unit_iff (X Y : WordName ds.toFinset) :
    (old f ds).raw.single X Y ↔ (X.val,Y.val) ∈ (compile f ds).value.unit := by
  rw [wordTable_unit,compile_unit]
  simp only [edge,observed]
  constructor
  · rintro ⟨ht,l,r,hx,hy⟩
    exact ⟨ht,l.toList,r.toList,by simpa [data] using hx,by simpa [data] using hy⟩
  · rintro ⟨ht,l,r,hx,hy⟩
    exact ⟨ht,ofList l,ofList r,by simpa [data] using hx,by simpa [data] using hy⟩

private theorem parse_erase {X : WordName ds.toFinset} (p : (old f ds).raw.Parse X) :
    ∃ q : ((compile f ds).value.raw).Parse X.val, q.yield=p.yield := by
  induction p with
  | @empty X h =>
    exact ⟨.empty (compile_empty.mpr
      ⟨name_iff.mpr X.property,(wordTable_empty (tableTyping f) X).mp h⟩),rfl⟩
  | @leaf X a h =>
    exact ⟨.leaf (compile_letter.mpr
      ⟨name_iff.mpr X.property,(wordTable_letter (tableTyping f) X a).mp h⟩),rfl⟩
  | @unit X Y h _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.unit ((unit_iff X Y).mp h) q,hq⟩
  | @fork X Y Z h _ _ ihp ihq =>
    obtain ⟨p',hp'⟩ := ihp
    obtain ⟨q',hq'⟩ := ihq
    have h' : (X.val,Y.val,Z.val) ∈ (compile f ds).value.pair :=
      compile_pair.mpr ⟨name_iff.mpr X.property,((wordTable_pair (tableTyping f) X Y Z).mp h).symm⟩
    exact ⟨.fork h' p' q',by simp [Parse.yield,hp',hq']⟩

private theorem parse_refine {x : List A} (p : (compile f ds).value.raw.Parse x) :
    ∃ (X : WordName ds.toFinset), X.val=x ∧
      ∃ q : (old f ds).raw.Parse X, q.yield=p.yield := by
  induction p with
  | @empty x h =>
    obtain ⟨h₁,h₂⟩ := compile_empty.mp h
    let X : WordName ds.toFinset := ⟨x,name_iff.mp h₁⟩
    exact ⟨X,rfl,.empty ((wordTable_empty (tableTyping f) X).mpr h₂),rfl⟩
  | @leaf x a h =>
    obtain ⟨h₁,h₂⟩ := compile_letter.mp h
    let X : WordName ds.toFinset := ⟨x,name_iff.mp h₁⟩
    exact ⟨X,rfl,.leaf ((wordTable_letter (tableTyping f) X a).mpr h₂),rfl⟩
  | @unit x y h _ ih =>
    obtain ⟨Y,hy,q,hq⟩ := ih
    obtain ⟨_,l,r,hx,_⟩ := compile_unit.mp h
    let X : WordName ds.toFinset := ⟨x,factors_spec.mpr ⟨l,r,List.mem_toFinset.mpr hx⟩⟩
    have hm : (X.val,Y.val) ∈ (compile f ds).value.unit := by simpa only [X,hy] using h
    exact ⟨X,rfl,.unit ((unit_iff X Y).mpr hm) q,hq⟩
  | @fork x y z h _ _ ihp ihq =>
    obtain ⟨Y,hy,p',hp'⟩ := ihp
    obtain ⟨Z,hz,q',hq'⟩ := ihq
    obtain ⟨hx,he⟩ := compile_pair.mp h
    let X : WordName ds.toFinset := ⟨x,name_iff.mp hx⟩
    have hpr : (old f ds).raw.pair X Y Z := (wordTable_pair (tableTyping f) X Y Z).mpr
      (by simpa only [X,hy,hz] using he.symm)
    exact ⟨X,rfl,.fork hpr p' q',by simp [Parse.yield,hp',hq']⟩

theorem compile_lang (f : A → S) (ds : List (List A)) :
    (compile f ds).value.raw.lang = (grammar (tableTyping f) (data ds.toFinset)).lang := by
  rw [← wordTable_lang]
  ext w
  constructor
  · rintro ⟨x,hx,p,rfl⟩
    obtain ⟨X,hX,q,hq⟩ := parse_refine p
    have h : X.val ∈ ds := by simpa only [hX] using hx
    exact ⟨X,(wordTable_initial (tableTyping f) X).mpr (List.mem_toFinset.mpr h),q,by rw [hq]⟩
  · rintro ⟨X,hX,p,rfl⟩
    obtain ⟨q,hq⟩ := parse_erase p
    exact ⟨X.val,List.mem_toFinset.mp ((wordTable_initial (tableTyping f) X).mp hX),
      q,by rw [hq]⟩

end P11.WordWork.Factors
