import P11.CFGMarkCompile

/-! A finite positive binary grammar for the nonempty literal
suffixes of a fixed word. The position at the end has no parse. -/

namespace P11.FixedTyping.BinaryCFG.LiteralSuffix

variable {A : Type*}
abbrev Label (r : List A) := A ⊕ Fin (r.length+1)

inductive Pair (r : List A) : Label r → Label r → Label r → Prop
  | step {i j : Fin (r.length+1)} {a : A} :
      r.drop i=a::r.drop j → Pair r (.inr i) (.inl a) (.inr j)

def grammar (r : List A) : BinaryCFG (Label r) A where
  initial := ∅
  terminal
    | .inl b, a => b=a
    | .inr i, a => r.drop i=[a]
  single := fun _ _ => False
  pair := Pair r

def value (r : List A) : Label r → List A
  | .inl a => [a]
  | .inr i => r.drop i

theorem sound {r : List A} {X : Label r} (p : (grammar r).Parse X) :
    p.yield=value r X := by
  induction p with
  | @leaf X a h =>
    cases X with
    | inl b => exact congrArg (fun z => [z]) h.symm
    | inr i => exact h.symm
  | unit rule p ih => exact rule.elim
  | fork rule p q hp hq =>
    cases rule with
    | step h => simpa only [Parse.yield,hp,hq,value,List.singleton_append] using h.symm

theorem complete {r : List A} {i : Fin (r.length+1)} (h : r.drop i ≠ []) :
    ∃ p : (grammar r).Parse (.inr i), p.yield=r.drop i := by
  let P (n : ℕ) := ∀ j : Fin (r.length+1), (r.drop j).length=n →
    r.drop j ≠ [] → ∃ p : (grammar r).Parse (.inr j), p.yield=r.drop j
  suffices hP : ∀ n, P n from hP _ i rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj hn
    cases hw : r.drop j with
    | nil => exact (hn hw).elim
    | cons a w =>
      cases w with
      | nil => exact ⟨.leaf (a:=a) hw,rfl⟩
      | cons b bs =>
        have hjlt : j.val < r.length := by
          have e := congrArg List.length hw
          simp only [List.length_drop,List.length_cons] at e
          omega
        let k : Fin (r.length+1) := ⟨j.val+1,by omega⟩
        have hk : r.drop k=b::bs := by
          have hd := congrArg (List.drop 1) hw
          simpa [k,List.drop_drop,Nat.add_comm] using hd
        obtain ⟨q,hq⟩ := ih (b::bs).length
          (by rw [hw] at hj; simp only [List.length_cons] at *; omega)
          k (congrArg List.length hk) (by simp [hk])
        have rule : (grammar r).pair (.inr j) (.inl a) (.inr k) :=
          .step (by rw [hw,hk])
        exact ⟨.fork rule (.leaf (a:=a) rfl) q,by simp [Parse.yield,hq,hk]⟩

theorem hasShort (r : List A) :
    HasShort (grammar r) (max 1 r.length) := by
  intro X p
  refine ⟨p,?_⟩
  rw [sound p]
  cases X <;> simp [value,List.length_drop]

end P11.FixedTyping.BinaryCFG.LiteralSuffix
