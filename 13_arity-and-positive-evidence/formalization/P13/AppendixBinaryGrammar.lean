import P13.AppendixBinaryAligned
import P13.GeneralRuleCostPotential
import P13.AppendixLinearGrammarTable

/-! Exact finite presentation of the two-weight block language. -/
namespace P13.AppendixBinary
open P11.FixedTyping P13.OriginalThickness
open scoped BigOperators

abbrev NT (m n : ℕ) := Fin (n+1) ⊕ Fin (m+1)
abbrev Tag (m n : ℕ) := Fin n ⊕ Unit ⊕ Unit ⊕ Fin m ⊕ Unit
def last (n : ℕ) : Fin (n+1) := ⟨n,Nat.lt_succ_self _⟩

def rule {m n : ℕ} : Tag m n→NT m n×List (Bool⊕NT m n)
  | .inl i => (.inl i.succ,[.inr (.inl i.castSucc),.inr (.inl i.castSucc)])
  | .inr (.inl _) => (.inl 0,[.inl true])
  | .inr (.inr (.inl _)) => (.inl 0,[.inr (.inr (last m))])
  | .inr (.inr (.inr (.inl j))) => (.inr j.succ,[.inr (.inr j.castSucc),.inr (.inr j.castSucc)])
  | .inr (.inr (.inr (.inr _))) => (.inr 0,[.inl false])

def grammar (m n : ℕ) : GeneralCFG (NT m n) Bool :=
  ⟨{.inl (last n)},(Finset.univ : Finset (Tag m n)).image rule⟩

theorem legal {m n : ℕ} (t : Tag m n) : rule t∈(grammar m n).rules :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem rule_cases {m n : ℕ} {r : NT m n×List (Bool⊕NT m n)}
    (h : r∈(grammar m n).rules) : ∃ t : Tag m n,rule t=r := by
  obtain ⟨t,_,he⟩ := Finset.mem_image.mp h
  exact ⟨t,he⟩

theorem rule_inj (m n : ℕ) : Function.Injective (rule (m:=m) (n:=n)) := by
  intro a b he
  rcases a with (a|(a|(a|(a|a)))) <;> rcases b with (b|(b|(b|(b|b)))) <;>
    simp [rule] at he ⊢
  all_goals exact he

def size (m n : ℕ) : ℕ :=
  Fintype.card (NT m n)+∑ r∈(grammar m n).rules,(1+P13.AppendixLinear.arity r.2+r.2.length)

theorem grammar_size (m n : ℕ) : size m n=6*m+6*n+9 := by
  unfold size grammar
  rw [Finset.sum_image (rule_inj m n).injOn]
  simp [NT,Tag,Fintype.sum_sum_type,rule,P13.AppendixLinear.arity]
  omega

theorem rank_positive {m n : ℕ} {r : NT m n×List (Bool⊕NT m n)}
    (h : r∈(grammar m n).rules) : P13.AppendixLinear.arity r.2≤2 ∧ r.2≠[] := by
  obtain ⟨t,rfl⟩ := rule_cases h
  rcases t with (t|(t|(t|(t|t)))) <;> simp [rule,P13.AppendixLinear.arity]

def Shapes (K N : ℕ) (w : List Bool) : Prop :=
  ∃ x : List (List Bool),x.flatten=w ∧ x.length=N ∧ ∀ y∈x,blockSet K y

theorem shapes_append {K N M : ℕ} {u v : List Bool} (hu : Shapes K N u) (hv : Shapes K M v) :
    Shapes K (N+M) (u++v) := by
  obtain ⟨x,hx,nx,hX⟩ := hu
  obtain ⟨y,hy,ny,hY⟩ := hv
  exact ⟨x++y,by simp [hx,hy],by simp [nx,ny],fun l hl => (List.mem_append.mp hl).elim (hX l) (hY l)⟩

theorem shapes_split {K N M : ℕ} {w : List Bool} (h : Shapes K (N+M) w) :
    ∃ u v,w=u++v ∧ Shapes K N u ∧ Shapes K M v := by
  obtain ⟨l,rfl,hLen,hL⟩ := h
  let u := l.take N
  let v := l.drop N
  have he : u++v=l := List.take_append_drop ..
  have hu : u.length=N := by simp [u,hLen,Nat.le_add_right]
  have hv : v.length=M := by simp [v,hLen]
  refine ⟨u.flatten,v.flatten,?_,⟨u,rfl,hu,?_⟩,⟨v,rfl,hv,?_⟩⟩
  · rw [←List.flatten_append,he]
  · exact fun x hx => hL x (List.mem_of_mem_take hx)
  · exact fun x hx => hL x (List.mem_of_mem_drop hx)

def meaning {m n : ℕ} : NT m n→List Bool→Prop
  | .inl i,w => Shapes (2^m) (2^i.val) w
  | .inr j,w => w=List.replicate (2^j.val) false

inductive Meaning {m n : ℕ} : List (Bool⊕NT m n)→List Bool→Prop
  | nil : Meaning [] []
  | letter {a ss w} : Meaning ss w→Meaning (Sum.inl a::ss) (a::w)
  | child {X ss u w} : meaning X u→Meaning ss w→Meaning (Sum.inr X::ss) (u++w)

theorem row_meaning {m n : ℕ} (t : Tag m n) {w : List Bool} (h : Meaning (rule t).2 w) :
    meaning (rule t).1 w := by
  rcases t with (i|(_|(_|(j|_))))
  · cases h with
    | child hL h =>
      cases h with
      | child hR h =>
        cases h
        change Shapes (2^m) (2^(i.val+1)) _
        rw [pow_succ,Nat.mul_two,List.append_nil]
        exact shapes_append hL hR
  · cases h with
    | letter h =>
      cases h
      exact ⟨[[true]],rfl,rfl,fun x hx => .inl (List.mem_singleton.mp hx)⟩
  · cases h with
    | child hC h =>
      cases h
      exact ⟨[_],by simp,rfl,fun x hx => .inr ((List.mem_singleton.mp hx).trans hC)⟩
  · cases h with
    | child hL h =>
      cases h with
      | child hR h =>
        cases h
        change _=List.replicate (2^j.val) false at hL hR
        change _=List.replicate (2^(j.val+1)) false
        rw [hL,hR,List.append_nil,←List.replicate_add,pow_succ,Nat.mul_two]
  · cases h with
    | letter h => cases h; rfl

theorem parse_meaning {m n : ℕ} {ss w} (p : (grammar m n).Parse ss w) : Meaning ss w := by
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter ih
  | @step X rhs ss u v hp _ _ ihL ihR =>
    obtain ⟨t,he⟩ := rule_cases hp
    have hX : (rule t).1=X := congrArg Prod.fst he
    have hR : (rule t).2=rhs := congrArg Prod.snd he
    exact .child (hX ▸ row_meaning t (hR.symm ▸ ihL)) ihR

theorem singleton_meaning {m n : ℕ} {X : NT m n} {w : List Bool} (p : (grammar m n).Parse [.inr X] w) :
    meaning X w := by
  have h := parse_meaning p
  cases h with
  | child ht hr => cases hr; simpa using ht

end P13.AppendixBinary
