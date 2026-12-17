import P11.CFGLiteralShortest

/-! The reduction from bounded-height factorization forests to a
bounded number of singleton or pure pieces. The existence theorem
for factorization forests is exposed as a hypothesis, not an axiom. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid
variable {A M : Type*} [Monoid M]

abbrev wordValue (s : FreeMonoid A →* M) (w : List A) : M := s (ofList w)

structure IdealPred (J : M → Prop) : Prop where
  mul_left : ∀ {x y}, J y → J (x*y)
  mul_right : ∀ {x y}, J x → J (x*y)

def PureFibre (s : FreeMonoid A →* M) (J : M → Prop) (eligible : A → Prop) : Prop :=
  ∀ w : List A, w≠[] →
    ¬J (wordValue s w) → wordValue s w*wordValue s w=wordValue s w →
    ∃ a, eligible a ∧ AllA a w

/-- Stop at the first multiway node. We retain the nonempty yields
and the common idempotent value of its children, but do not use
their own parse structure. -/
inductive ForestPrefix (s : FreeMonoid A →* M) : ℕ → List A → Prop
  | token (a : A) (n : ℕ) : ForestPrefix s n [a]
  | binary {n : ℕ} {x y : List A} :
      ForestPrefix s n x → ForestPrefix s n y → ForestPrefix s (n+1) (x++y)
  | wide (n : ℕ) (children : List (List A)) (e : M) :
      3≤children.length → e*e=e →
      (∀ u ∈ children, u≠[] ∧ wordValue s u=e) →
      ForestPrefix s (n+1) children.flatten

def Piece (eligible : A → Prop) (w : List A) : Prop :=
  w.length=1 ∨ ∃ a, eligible a ∧ AllA a w

structure PieceCover (eligible : A → Prop) (w : List A) (B : ℕ) where
  pieces : List (List A)
  nonempty : ∀ u ∈ pieces, u≠[]
  admissible : ∀ u ∈ pieces, Piece eligible u
  spell : pieces.flatten=w
  count_le : pieces.length≤B

theorem flatten_const_value (s : FreeMonoid A →* M) {children : List (List A)} {e : M}
    (hne : children≠[]) (he : e*e=e) (hc : ∀ u ∈ children, wordValue s u=e) :
    wordValue s children.flatten=e := by
  induction children with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    have hx := hc x List.mem_cons_self
    cases xs with
    | nil => simpa using hx
    | cons y ys =>
      have ht := ih (by simp) (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      change s (ofList (x ++ (y::ys).flatten))=e
      rw [ofList_append,map_mul]
      change wordValue s x*wordValue s (y::ys).flatten=e
      rw [hx,ht,he]

theorem forest_piece_cover (s : FreeMonoid A →* M) {J : M → Prop} (hJ : IdealPred J)
    {eligible : A → Prop} (hF : PureFibre s J eligible)
    {n : ℕ} {w : List A} (h : ForestPrefix s n w) (hw : ¬J (wordValue s w)) :
    Nonempty (PieceCover eligible w (2^n)) := by
  induction h with
  | token a n =>
    exact ⟨⟨[[a]],by simp,by simp [Piece],rfl,Nat.pow_pos (by decide)⟩⟩
  | @binary n x y _ _ ihx ihy =>
    have he : wordValue s (x++y)=wordValue s x*wordValue s y := by
      simp [wordValue,ofList_append]
    have hx : ¬J (wordValue s x) := fun h => hw (he ▸ hJ.mul_right h)
    have hy : ¬J (wordValue s y) := fun h => hw (he ▸ hJ.mul_left h)
    obtain ⟨u⟩ := ihx hx
    obtain ⟨v⟩ := ihy hy
    refine ⟨⟨u.pieces++v.pieces,?_,?_,by simp [u.spell,v.spell],?_⟩⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (u.nonempty _) (v.nonempty _)
    · intro t ht
      exact (List.mem_append.mp ht).elim (u.admissible _) (v.admissible _)
    · rw [List.length_append,pow_succ]
      have h₁ := u.count_le
      have h₂ := v.count_le
      omega
  | wide n cs e hcs he hc =>
    have hne : cs≠[] := by intro hh; rw [hh,List.length_nil] at hcs; omega
    have hnon : cs.flatten≠[] := by
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil cs hne
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil u (hc _ hu).1
      exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨u,hu,ha⟩)
    have ht := flatten_const_value s hne he (fun x hx => (hc x hx).2)
    have he' : wordValue s cs.flatten*wordValue s cs.flatten=wordValue s cs.flatten := by
      rw [ht,he]
    obtain ⟨a,ha,hp⟩ := hF cs.flatten hnon hw he'
    refine ⟨⟨[cs.flatten],?_,?_,by simp,Nat.pow_pos (by decide)⟩⟩
    · intro u hu
      rw [List.mem_singleton.mp hu]
      exact hnon
    · intro u hu
      rw [List.mem_singleton.mp hu]
      exact Or.inr ⟨a,ha,hp⟩

end P11.FixedTyping.BinaryCFG.LiteralExtension
