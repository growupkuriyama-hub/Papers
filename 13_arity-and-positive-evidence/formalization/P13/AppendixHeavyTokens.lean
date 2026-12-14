import P11.GeneralCFG

/-! A token sequence describes exactly the simultaneous choices at
selected incomparable nonterminal occurrences in an arbitrary CFG.
Nullable production and replacement yields are allowed. -/
namespace P13.AppendixHeavy

open P11.FixedTyping
variable {A N : Type*}

inductive Token (A : Type*)
  | text (w : List A)
  | site (orig short : List A)

def Token.old : Token A → List A
  | .text w => w
  | .site w _ => w

def weight : Token A → ℕ
  | .text _ => 0
  | .site .. => 1

def countSites (xs : List (Token A)) : ℕ := (xs.map weight).sum
def oldTokens (xs : List (Token A)) : List A := (xs.map Token.old).flatten

@[simp] theorem count_cons (x : Token A) (xs : List (Token A)) :
    countSites (x::xs)=weight x+countSites xs := rfl

@[simp] theorem count_append (u v : List (Token A)) :
    countSites (u++v)=countSites u+countSites v := by
  simp [countSites,List.sum_append]

@[simp] theorem old_cons (x : Token A) (xs : List (Token A)) :
    oldTokens (x::xs)=x.old++oldTokens xs := rfl

@[simp] theorem old_append (u v : List (Token A)) :
    oldTokens (u++v)=oldTokens u++oldTokens v := by simp [oldTokens,List.flatten_append]

def Token.Good : Token A → Prop
  | .text _ => True
  | .site x y => y.length < x.length

def Token.Allows : Token A → List A → Prop
  | .text x,w => w=x
  | .site x y,w => w=x ∨ w=y

inductive Replay : List (Token A) → List A → Prop
  | nil : Replay [] []
  | cons {x xs u v} : x.Allows u → Replay xs v → Replay (x::xs) (u++v)

theorem Replay.old (xs : List (Token A)) : Replay xs (oldTokens xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    apply Replay.cons _ ih
    cases x with
    | text _ => rfl
    | site _ _ => exact .inl rfl

theorem Replay.append {xs ys : List (Token A)} {u v : List A}
    (h : Replay xs u) (h' : Replay ys v) : Replay (xs++ys) (u++v) := by
  induction h with
  | nil => exact h'
  | @cons x xs a b hx _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons hx ih

theorem Replay.split {xs ys : List (Token A)} {w : List A} (h : Replay (xs++ys) w) :
    ∃ u v,w=u++v ∧ Replay xs u ∧ Replay ys v := by
  induction xs generalizing w with
  | nil => exact ⟨[],w,rfl,.nil,h⟩
  | cons x xs ih =>
    cases h with
    | @cons _ _ u w hu hW =>
      obtain ⟨v,z,rfl,hV,hZ⟩ := ih hW
      exact ⟨u++v,z,(List.append_assoc ..).symm,.cons hu hV,hZ⟩

inductive Valid (G : GeneralCFG N A) : List (A ⊕ N) → List (Token A) → Prop
  | nil : Valid G [] []
  | letter {a rest rs} : Valid G rest rs → Valid G (.inl a::rest) (.text [a]::rs)
  | keep {X rhs rest ls rs} : (X,rhs)∈G.rules →
      Valid G rhs ls → Valid G rest rs → Valid G (.inr X::rest) (ls++rs)
  | select {X rest orig short rs} : G.Parse [.inr X] orig → G.Parse [.inr X] short →
      short.length < orig.length → Valid G rest rs → Valid G (.inr X::rest) (.site orig short::rs)

theorem Valid.good {G : GeneralCFG N A} {ss xs} (h : Valid G ss xs) :
    ∀ x∈xs,x.Good := by
  induction h with
  | nil => simp
  | letter _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hh
    · trivial
    · exact ih x hh
  | keep _ _ _ ihL ihR =>
    intro x hx
    exact (List.mem_append.mp hx).elim (ihL x) (ihR x)
  | select _ _ hs _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hh
    · exact hs
    · exact ih x hh

theorem Valid.replay {G : GeneralCFG N A} {ss xs} (h : Valid G ss xs) {w : List A} (hR : Replay xs w) :
    G.Parse ss w := by
  induction h generalizing w with
  | nil => cases hR; exact .nil
  | letter _ ih =>
    cases hR with
    | cons hOld hTail =>
      cases hOld
      exact .letter (ih hTail)
  | keep hP _ _ ihL ihR =>
    obtain ⟨u,v,rfl,hL,hR⟩ := hR.split
    exact .step hP (ihL hL) (ihR hR)
  | select hOld hNew _ _ ih =>
    cases hR with
    | cons hSite hTail =>
      rcases hSite with rfl|rfl
      · exact hOld.append (ih hTail)
      · exact hNew.append (ih hTail)

theorem count_le_letters (xs : List (Token A)) (h : ∀ x∈xs,x.Good) :
    countSites xs≤(oldTokens xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hTail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hW : weight x≤x.old.length := by
      cases x with
      | text _ => exact Nat.zero_le _
      | site _ _ => exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hx)
    rw [count_cons,old_cons,List.length_append]
    exact Nat.add_le_add hW hTail

theorem split_site (xs : List (Token A)) (n : ℕ) (h : n<countSites xs) :
    ∃ u v x y,xs=u++Token.site x y::v ∧ countSites u=n ∧
      countSites xs=n+1+countSites v := by
  induction xs generalizing n with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons a xs ih =>
    cases a with
    | text w =>
      have ht : n<countSites xs := by simpa only [count_cons,weight,Nat.zero_add] using h
      obtain ⟨u,v,x,y,he,hu,hv⟩ := ih n ht
      refine ⟨.text w::u,v,x,y,?_,?_,?_⟩
      · rw [List.cons_append,←he]
      · simpa only [count_cons,weight,Nat.zero_add] using hu
      · simpa only [count_cons,weight,Nat.zero_add] using hv
    | site x y =>
      cases n with
      | zero => exact ⟨[],xs,x,y,rfl,rfl,rfl⟩
      | succ n =>
        have ht : n<countSites xs := by
          change n+1<1+countSites xs at h
          omega
        obtain ⟨u,v,x',y',he,hu,hv⟩ := ih n ht
        refine ⟨.site x y::u,v,x',y',?_,?_,?_⟩
        · rw [List.cons_append,←he]
        · simp [weight,hu,Nat.add_comm]
        · simp only [count_cons,weight,hv]; omega

end P13.AppendixHeavy
