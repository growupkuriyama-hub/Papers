import KuriyamaMathlib.CFG.RhsSplit
import KuriyamaMathlib.Families.MarkObservation

/-! The F_n start-rule templates of prop:untyped-frames.
At every ancestor of the chosen unary node the path turns left or right
through a binary node. E is a labelling function for the ordinary levels.
No unbounded grammar labels are needed by the later finite presentation. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
universe v
variable {N : Type v}

def unaryRhs (r : List (MixedSymbol N Letter)) : List (MixedSymbol N Letter) :=
  [Sum.inr unaryOpen] ++ r ++ [Sum.inr unaryClose]

def binaryRhs (r s : List (MixedSymbol N Letter)) : List (MixedSymbol N Letter) :=
  [Sum.inr binaryOpen] ++ r ++ s ++ [Sum.inr binaryClose]

inductive FirstMarkTemplate (E : Nat → N) : Nat → List (MixedSymbol N Letter) → Prop
  | here (i : Nat) : FirstMarkTemplate E (i+1) (unaryRhs [Sum.inl (E i)])
  | left {i : Nat} {r : List (MixedSymbol N Letter)} :
      FirstMarkTemplate E i r → FirstMarkTemplate E (i+1) (binaryRhs r [Sum.inl (E i)])
  | right {i : Nat} {r : List (MixedSymbol N Letter)} :
      FirstMarkTemplate E i r → FirstMarkTemplate E (i+1) (binaryRhs [Sum.inl (E i)] r)

theorem FirstMarkTemplate.length_bound {E : Nat → N} {n : Nat}
    {rhs : List (MixedSymbol N Letter)} (h : FirstMarkTemplate E n rhs) :
    rhs.length ≤ 3*n := by
  induction h with
  | here i => simp [unaryRhs] <;> omega
  | left h ih => simp [binaryRhs] <;> omega
  | right h ih => simp [binaryRhs] <;> omega

theorem FirstMarkTemplate.nonterminal_levels {E : Nat → N} {n : Nat}
    {rhs : List (MixedSymbol N Letter)} (h : FirstMarkTemplate E n rhs) :
    ∀ A, Sum.inl A ∈ rhs → ∃ i < n, A = E i := by
  induction h with
  | here i =>
    intro A hA
    simp [unaryRhs] at hA
    exact ⟨i,by omega,hA⟩
  | @left i r h ih =>
    intro A hA
    have hh : Sum.inl A ∈ r ∨ A = E i := by
      simpa [binaryRhs,List.mem_append] using hA
    rcases hh with hh | he
    · obtain ⟨j,hj,he⟩ := ih A hh
      exact ⟨j,by omega,he⟩
    · exact ⟨i,by omega,he⟩
  | @right i r h ih =>
    intro A hA
    have hh : A = E i ∨ Sum.inl A ∈ r := by
      simpa [binaryRhs,List.mem_append] using hA
    rcases hh with he | hh
    · exact ⟨i,by omega,he⟩
    · obtain ⟨j,hj,he⟩ := ih A hh
      exact ⟨j,by omega,he⟩

theorem rhs_unary_realizes (X : N → Set (Word Letter))
    (r : List (MixedSymbol N Letter)) (w : Word Letter) :
    RhsRealizes X (unaryRhs r) ([unaryOpen] ++ w ++ [unaryClose]) ↔
      RhsRealizes X r w := by
  constructor
  · intro h
    rcases h with ⟨tail,he,ht⟩
    have he' : tail = w ++ [unaryClose] := by
      exact (List.cons.inj he).2.symm
    subst tail
    obtain ⟨x,y,he,hx,hy⟩ := rhs_realizes_split X r [Sum.inr unaryClose] _ ht
    rcases hy with ⟨z,rfl,hz⟩
    have hz' : z = [] := hz
    subst z
    have hx' : w = x := List.append_cancel_right he
    simpa [hx'] using hx
  · intro h
    exact ⟨w ++ [unaryClose],rfl,rhs_realizes_append X r [Sum.inr unaryClose]
      w [unaryClose] h ⟨[],rfl,rfl⟩⟩

theorem rhs_unary_decompose (X : N → Set (Word Letter))
    (r : List (MixedSymbol N Letter)) (w : Word Letter)
    (h : RhsRealizes X (unaryRhs r) w) :
    ∃ x, w = [unaryOpen] ++ x ++ [unaryClose] ∧ RhsRealizes X r x := by
  rcases h with ⟨tail,rfl,ht⟩
  obtain ⟨x,y,rfl,hx,hy⟩ := rhs_realizes_split X r [Sum.inr unaryClose] tail ht
  rcases hy with ⟨z,rfl,hz⟩
  have hz' : z = [] := hz
  subst z
  exact ⟨x,by simp [List.append_assoc],hx⟩

theorem rhs_binary_decompose (X : N → Set (Word Letter))
    (r s : List (MixedSymbol N Letter)) (w : Word Letter)
    (h : RhsRealizes X (binaryRhs r s) w) :
    ∃ x y, w = [binaryOpen] ++ x ++ y ++ [binaryClose] ∧
      RhsRealizes X r x ∧ RhsRealizes X s y := by
  rcases h with ⟨tail,rfl,ht⟩
  obtain ⟨xy,z,rfl,hxy,hz⟩ :=
    rhs_realizes_split X (r++s) [Sum.inr binaryClose] tail ht
  rcases hz with ⟨e,rfl,he⟩
  have he' : e = [] := he
  subst e
  obtain ⟨x,y,rfl,hx,hy⟩ := rhs_realizes_split X r s xy hxy
  exact ⟨x,y,by simp [List.append_assoc],hx,hy⟩

theorem rhs_binary_build (X : N → Set (Word Letter))
    (r s : List (MixedSymbol N Letter)) (x y : Word Letter)
    (hx : RhsRealizes X r x) (hy : RhsRealizes X s y) :
    RhsRealizes X (binaryRhs r s) ([binaryOpen] ++ x ++ y ++ [binaryClose]) := by
  have h := rhs_realizes_append X (r++s) [Sum.inr binaryClose]
    (x++y) [binaryClose] (rhs_realizes_append X r s x y hx hy) ⟨[],rfl,rfl⟩
  exact ⟨x++y++[binaryClose],by simp [List.append_assoc],h⟩

theorem rhs_one_level (X : N → Set (Word Letter)) (A : N) (w : Word Letter) :
    RhsRealizes X [Sum.inl A] w ↔ w ∈ X A := by
  constructor
  · rintro ⟨x,y,rfl,hx,hy⟩
    have he : y = [] := hy
    simpa [he] using hx
  · intro hw
    exact ⟨w,[],by simp,hw,rfl⟩

theorem FirstMarkTemplate.sound {E : Nat → N} {n : Nat}
    {rhs : List (MixedSymbol N Letter)} (h : FirstMarkTemplate E n rhs)
    (X : N → Set (Word Letter)) :
    (∀ i < n, X (E i) ⊆ fullLanguage i) →
      ∀ w, RhsRealizes X rhs w → w ∈ deletedLanguage n := by
  induction h with
  | here i =>
    intro hX w hw
    obtain ⟨x,rfl,hx⟩ := rhs_unary_decompose X _ w hw
    have hm := hX i (by omega) ((rhs_one_level X _ _).mp hx)
    obtain ⟨t,rfl⟩ := hm
    exact (Tree.marked_iff_deleted (Tree.unary t)).mp rfl
  | @left i rhs h ih =>
    intro hX w hw
    obtain ⟨x,y,rfl,hx,hy⟩ := rhs_binary_decompose X _ _ w hw
    have hxm := ih (fun j hj => hX j (by omega)) x hx
    have hym := hX i (by omega) ((rhs_one_level X _ _).mp hy)
    obtain ⟨l,hl⟩ := hxm.1
    obtain ⟨r,hr⟩ := hym
    have hm : l.marked = true := l.marked_iff_deleted.mpr (by simpa only [hl] using hxm)
    exact (by simpa only [Tree.serialize,hl,hr] using
      (Tree.marked_iff_deleted (Tree.binary l r)).mp (by simp [Tree.marked,hm]))
  | @right i rhs h ih =>
    intro hX w hw
    obtain ⟨x,y,rfl,hx,hy⟩ := rhs_binary_decompose X _ _ w hw
    have hym := ih (fun j hj => hX j (by omega)) y hy
    have hxm := hX i (by omega) ((rhs_one_level X _ _).mp hx)
    obtain ⟨l,hl⟩ := hxm
    obtain ⟨r,hr⟩ := hym.1
    have hm : r.marked = true := r.marked_iff_deleted.mpr (by simpa only [hr] using hym)
    exact (by simpa only [Tree.serialize,hl,hr] using
      (Tree.marked_iff_deleted (Tree.binary l r)).mp (by simp [Tree.marked,hm]))

theorem Tree.firstMark_template {n : Nat} (t : Tree n) (E : Nat → N)
    (X : N → Set (Word Letter)) :
    (∀ i < n, fullLanguage i ⊆ X (E i)) → t.marked = true →
    ∃ rhs, FirstMarkTemplate E n rhs ∧ RhsRealizes X rhs t.serialize := by
  induction t with
  | leaf => intro _ h; cases h
  | @unary i t ih =>
    intro hX hm
    have hx := hX i (by omega) ⟨t,rfl⟩
    exact ⟨_,FirstMarkTemplate.here i,
      (rhs_unary_realizes X _ _).mpr ((rhs_one_level X _ _).mpr hx)⟩
  | @binary i l r ihl ihr =>
    intro hX hm
    have hChild : l.marked = true ∨ r.marked = true := by
      simpa [Tree.marked] using hm
    rcases hChild with hl | hr
    · obtain ⟨rhs,ht,hx⟩ := ihl (fun j hj => hX j (by omega)) hl
      have hy := (rhs_one_level X (E i) r.serialize).mpr (hX i (by omega) ⟨r,rfl⟩)
      exact ⟨_,FirstMarkTemplate.left ht,rhs_binary_build X _ _ _ _ hx hy⟩
    · obtain ⟨rhs,ht,hy⟩ := ihr (fun j hj => hX j (by omega)) hr
      have hx := (rhs_one_level X (E i) l.serialize).mpr (hX i (by omega) ⟨l,rfl⟩)
      exact ⟨_,FirstMarkTemplate.right ht,rhs_binary_build X _ _ _ _ hx hy⟩

end KuriyamaMathlib.BracketedDoubling
