import KuriyamaMathlib.Families.TreeMirror
import KuriyamaMathlib.Learning.DualRefutation

/-! The three root contexts used at the last reset in prop:dual-refutation.
For binary roots the retained sibling is marked. Exact singleton
quotients follow by prefix/suffix rigidity, with no assumption about
how the unknown word was generated. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

theorem binary_left_root_iff {n : Nat} {y : Word Letter}
    (hy : y ∈ fullLanguage n) (x : Word Letter) :
    binaryWord x y ∈ fullLanguage (n+1) ↔ x ∈ fullLanguage n := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨s,hs⟩ := hy
    cases t with
    | unary t =>
      change unaryOpen :: _ = binaryOpen :: _ at ht
      cases (List.cons.inj ht).1
    | binary l r =>
      change [binaryOpen]++l.serialize++r.serialize++[binaryClose] =
        [binaryOpen]++x++y++[binaryClose] at ht
      have he : l.serialize++r.serialize=x++s.serialize := by
        rw [hs]
        exact List.append_cancel_left (List.append_cancel_right
          (by simpa only [List.append_assoc] using ht :
            [binaryOpen]++(l.serialize++r.serialize)++[binaryClose]=
            [binaryOpen]++(x++y)++[binaryClose]))
      exact ⟨l,(r.suffix_rigid s l.serialize x he).2.2⟩
  · intro hx
    exact binaryWord_full hx hy

theorem binary_right_root_iff {n : Nat} {x : Word Letter}
    (hx : x ∈ fullLanguage n) (y : Word Letter) :
    binaryWord x y ∈ fullLanguage (n+1) ↔ y ∈ fullLanguage n := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨s,hs⟩ := hx
    cases t with
    | unary t =>
      change unaryOpen :: _ = binaryOpen :: _ at ht
      cases (List.cons.inj ht).1
    | binary l r =>
      change [binaryOpen]++l.serialize++r.serialize++[binaryClose] =
        [binaryOpen]++x++y++[binaryClose] at ht
      have he : l.serialize++r.serialize=s.serialize++y := by
        rw [hs]
        exact List.append_cancel_left (List.append_cancel_right
          (by simpa only [List.append_assoc] using ht :
            [binaryOpen]++(l.serialize++r.serialize)++[binaryClose]=
            [binaryOpen]++(x++y)++[binaryClose]))
      exact ⟨r,(l.prefix_rigid s r.serialize y he).2.2⟩
  · intro hy
    exact binaryWord_full hx hy

theorem binary_left_frame {n : Nat} {y : Word Letter}
    (hy : y ∈ deletedLanguage n) :
    exemplars (deletedLanguage (n+1))
      {(([binaryOpen],y++[binaryClose]) : Context Letter)} = fullLanguage n := by
  ext x
  constructor
  · intro hx
    have hh := (hx ([binaryOpen],y++[binaryClose]) (by simp)).1
    apply (binary_left_root_iff hy.1 x).mp
    simpa only [binaryWord,List.append_assoc] using hh
  · intro hx c hc
    have he : c=([binaryOpen],y++[binaryClose]) := hc
    subst c
    have hh := (binaryWord_deleted_iff hx hy.1).mpr (Or.inr hy.2)
    simpa only [binaryWord,List.append_assoc] using hh

theorem binary_right_frame {n : Nat} {x : Word Letter}
    (hx : x ∈ deletedLanguage n) :
    exemplars (deletedLanguage (n+1))
      {(([binaryOpen]++x,[binaryClose]) : Context Letter)} = fullLanguage n := by
  ext y
  constructor
  · intro hy
    have hh := (hy ([binaryOpen]++x,[binaryClose]) (by simp)).1
    exact (binary_right_root_iff hx.1 y).mp hh
  · intro hy c hc
    have he : c=([binaryOpen]++x,[binaryClose]) := hc
    subst c
    exact (binaryWord_deleted_iff hx.1 hy).mpr (Or.inl hx.2)

theorem root_context_of_datum (n : Nat) (w : Word Letter)
    (hw : w ∈ deletedLanguage (n+1)) :
    ∃ c : Context Letter,
      c ∈ ContextsOf ({w} : Set (Word Letter)) ∧
      exemplars (deletedLanguage (n+1)) {c}=fullLanguage n := by
  obtain ⟨t,ht⟩ := hw.1
  cases t with
  | unary t =>
    refine ⟨unaryFrame 1,⟨t.serialize,?_⟩,deletedLanguage_inner_frame n 0⟩
    exact ht
  | binary l r =>
    have hmark := (deleted_iff_marked hw.1).mp hw
    rw [← ht] at hmark
    have hm : unaryOpen ∈ l.serialize ∨ unaryOpen ∈ r.serialize := by
      simpa [Tree.serialize,List.mem_append] using hmark
    rcases hm with hl | hr
    · have hd : l.serialize ∈ deletedLanguage n :=
        (deleted_iff_marked (show l.serialize ∈ fullLanguage n from ⟨l,rfl⟩)).mpr hl
      exact ⟨([binaryOpen]++l.serialize,[binaryClose]),⟨r.serialize,ht⟩,binary_right_frame hd⟩
    · have hd : r.serialize ∈ deletedLanguage n :=
        (deleted_iff_marked (show r.serialize ∈ fullLanguage n from ⟨r,rfl⟩)).mpr hr
      refine ⟨([binaryOpen],r.serialize++[binaryClose]),⟨l.serialize,?_⟩,binary_left_frame hd⟩
      change [binaryOpen]++l.serialize++(r.serialize++[binaryClose])=w
      simpa only [Tree.serialize,List.append_assoc] using ht

theorem root_context_of_sample (D : Finset (Word Letter)) (n : Nat)
    (hne : D.Nonempty) (hD : (↑D : Set (Word Letter)) ⊆ deletedLanguage (n+1)) :
    ∃ c ∈ ContextsOf (↑D : Set (Word Letter)),
      exemplars (deletedLanguage (n+1)) {c}=fullLanguage n := by
  obtain ⟨w,hw⟩ := hne
  obtain ⟨c,⟨v,hv⟩,he⟩ := root_context_of_datum n w (hD hw)
  have hh : c.1++v++c.2=w := hv
  exact ⟨c,⟨v,hh.symm ▸ hw⟩,he⟩

end KuriyamaMathlib.BracketedDoubling
