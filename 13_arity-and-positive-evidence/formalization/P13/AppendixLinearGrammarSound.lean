import P13.AppendixLinearGrammarTable
import P13.AppendixLinearSubstitution

/-! Language soundness for every nonterminal of the six-rule
family. The sentential-list invariant handles each real rule
application, not just the intended normal-form derivations. -/
namespace P13.AppendixLinear
open P11.FixedTyping
variable {A : Type*} [DecidableEq A]

def interpretation (a d : A) {q k : ℕ} : NT q k→List A→Prop
  | .inl j, y => ∃ i≤j.val,y=targetWord a d (2^k) j.val i
  | .inr (.inl j),y => y=List.replicate ((2^k)+2*j.val) a
  | .inr (.inr t),y => y=List.replicate (2^t.val) a

inductive Interprets (a d : A) {q k : ℕ} : List (A⊕NT q k)→List A→Prop
  | nil : Interprets a d [] []
  | lit {b xs u} : Interprets a d xs u→Interprets a d (Sum.inl b::xs) (b::u)
  | child {X xs u v} : interpretation a d X u → Interprets a d xs v →
      Interprets a d (Sum.inr X::xs) (u++v)

omit [DecidableEq A] in
theorem target_wrap (a d : A) (M q i : ℕ) :
    a::(targetWord a d M q i++[a])=targetWord a d M (q+1) (i+1) := by
  have hh : q+1-(i+1)=q-i := by omega
  simp only [targetWord,hh,List.replicate_succ,List.cons_append,List.append_assoc]
  rw [show List.replicate i a++[a]=List.replicate (i+1) a from (List.replicate_add i 1 a).symm]
  rfl

omit [DecidableEq A] in
theorem rep_wrap (a : A) (m : ℕ) :
    a::(List.replicate m a++[a])=List.replicate (m+2) a := by
  have h1 : List.replicate m a++[a]=List.replicate (m+1) a := (List.replicate_add m 1 a).symm
  rw [h1]
  rfl

omit [DecidableEq A] in
theorem row_interpret (a d : A) {q k : ℕ} {j : FamilyRule q k} {w : List A}
    (h : Interprets a d (row a d j).2 w) : interpretation a d (row a d j).1 w := by
  rcases j with (j|(j|(j|(j|(j|j)))))
  · cases h with
    | lit h =>
      cases h with
      | child ha h =>
        cases h with
        | lit h =>
          cases h
          exact ⟨0,Nat.zero_le _,by simp [interpretation,hLabel] at ha; simp [targetWord,ha]⟩
  · cases h with
    | lit h =>
      cases h with
      | child ha h =>
        cases h with
        | lit h =>
          cases h
          obtain ⟨i,hi,rfl⟩ := ha
          exact ⟨i+1,Nat.add_le_add_right hi 1,target_wrap ..⟩
  · cases h with
    | child ha hf =>
      cases hf
      have hv : (top k).val=k := rfl
      simpa [interpretation,hLabel,cLabel,hv] using ha
  · cases h with
    | lit h =>
      cases h with
      | child ha h =>
        cases h with
        | lit h =>
          cases h
          change _ = _ at ha
          change a::(_++[a])=List.replicate (2^k+2*(j.val+1)) a
          rw [ha,rep_wrap]
          congr 1
  · cases h with
    | lit h => cases h; rfl
  · cases h with
    | child hL h =>
      cases h with
      | child hR he =>
        cases he
        change _=List.replicate (2^j.val) a at hL hR
        change _=List.replicate (2^(j.val+1)) a
        rw [hL,hR,List.append_nil,←List.replicate_add,pow_succ,Nat.mul_two]

theorem parse_interprets (a d : A) {q k : ℕ} {ss w}
    (h : (linearGrammar a d q k).Parse ss w) : Interprets a d ss w := by
  induction h with
  | nil => exact .nil
  | letter h ih => exact .lit ih
  | @step X rhs ss u v hr _ _ ihL ihR =>
    obtain ⟨j,he⟩ := rules_covered a d hr
    have hX : (row a d j).1=X := congrArg Prod.fst he
    have hR : (row a d j).2=rhs := congrArg Prod.snd he
    exact .child (hX ▸ row_interpret a d (j:=j) (hR.symm ▸ ihL)) ihR

theorem grammar_language_subset (a d : A) (q k : ℕ) :
    (linearGrammar a d q k).lang⊆family a d (2^k) q := by
  rintro w ⟨X,hI,u,hu,rfl⟩
  have hStart : X=aLabel (top q) := Finset.mem_singleton.mp hI
  subst X
  have hP := parse_interprets a d hu
  cases hP with
  | child hp h =>
    cases h
    obtain ⟨i,hi,hw⟩ := hp
    exact ⟨i,hi,by simp [top,hw]⟩

end P13.AppendixLinear
