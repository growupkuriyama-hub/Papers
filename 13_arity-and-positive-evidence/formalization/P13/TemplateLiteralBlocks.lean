import P13.TemplateEnumeration
import P13.MCFGSubstring

/-! Group the literal letters of each row between variable
occurrences. The gap representation is lossless and counts at most
one block per variable plus one per row. Empty blocks can be dropped. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping FreeMonoid

variable {A : Type*} {n d : ℕ} {arity : Fin n→ℕ}

structure Row (A : Type*) {n : ℕ} (arity : Fin n→ℕ) where
  first : Word A
  following : List (Var arity × Word A)

def encode : List (Symbol A arity)→Row A arity
  | [] => ⟨1,[]⟩
  | .inl a::tail =>
    let p := encode tail
    ⟨of a*p.first,p.following⟩
  | .inr v::tail =>
    let p := encode tail
    ⟨1,(v,p.first)::p.following⟩

def decode (c : Row A arity) : List (Symbol A arity) :=
  c.first.toList.map Sum.inl ++
    c.following.flatMap (fun q => Sum.inr q.1 :: q.2.toList.map Sum.inl)

theorem decode_encode (row : List (Symbol A arity)) :
    decode (encode row)=row := by
  induction row with
  | nil => rfl
  | cons z tail ih =>
    cases z with
    | inl a =>
      change Sum.inl a::decode (encode tail)=_
      rw [ih]
    | inr v =>
      change Sum.inr v::decode (encode tail)=_
      rw [ih]

theorem variables_eq (row : List (Symbol A arity)) :
    (encode row).following.map Prod.fst=readVars row := by
  induction row with
  | nil => rfl
  | cons z tail ih =>
    cases z with
    | inl a => exact ih
    | inr v => exact congrArg (v::·) ih

def words (c : Row A arity) : List (Word A) :=
  c.first::c.following.map Prod.snd

theorem block_count (row : List (Symbol A arity)) :
    (words (encode row)).length=1+(readVars row).length := by
  have h := congrArg List.length (variables_eq row)
  simp only [List.length_map] at h
  simp only [words,List.length_cons,List.length_map,h,Nat.add_comm]

private theorem readVars_append (p q : List (Symbol A arity)) :
    readVars (p++q)=readVars p++readVars q := by
  induction p with
  | nil => rfl
  | cons z p ih => cases z <;> simp only [List.cons_append,readVars,ih]

private theorem readVars_flat (ls : List (List (Symbol A arity))) :
    readVars ls.flatten=(ls.map readVars).flatten := by
  induction ls with
  | nil => rfl
  | cons p q ih => simp only [List.flatten_cons,List.map_cons,readVars_append,ih]

/-- Including empty placeholders can only increase the count.
At fixed fan-out f and rank n there are at most f*n+f slots
for literal blocks over all rows of a rule. -/
theorem entire_block_count (r : Rule A d arity) :
    (∑ i, (words (encode (r.body i))).length)=d+∑ j : Fin n, arity j := by
  simp only [block_count,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  congr 1
  have h := r.linear.length_eq
  rw [readVars_flat,List.length_flatten,List.map_map,List.map_ofFn,Function.comp_def,List.sum_ofFn] at h
  change (∑ i, (readVars (r.body i)).length) = (enumerate arity).length at h
  rw [h]
  simp only [enumerate,List.length_flatten,List.map_ofFn,Function.comp_def,List.length_ofFn,List.sum_ofFn]

theorem entire_block_cap (r : Rule A d arity) (f : ℕ)
    (hOut : d≤f) (hIn : ∀ i, arity i≤f) :
    (∑ i, (words (encode (r.body i))).length)≤f*n+f := by
  rw [entire_block_count]
  have hs : (∑ j : Fin n,arity j)≤n*f := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      using (Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hIn j))
  have he : n*f=f*n := Nat.mul_comm ..
  omega

private theorem spell_literals (xs : (i : Fin n)→Tuple A (arity i)) (w : List A) :
    spell xs (w.map Sum.inl)=ofList w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change of a*spell xs (w.map Sum.inl)=of a*ofList w
    rw [ih]

private def links (cs : List (Var arity × Word A)) : List (Symbol A arity) :=
  cs.flatMap (fun q => Sum.inr q.1 :: q.2.toList.map Sum.inl)

private theorem link_spell (xs : (i : Fin n)→Tuple A (arity i))
    (z : Var arity×Word A) (cs : List (Var arity×Word A)) :
    spell xs (links (z::cs))=Symbol.render xs (.inr z.1)*z.2*spell xs (links cs) := by
  change spell xs ((Sum.inr z.1 :: z.2.toList.map Sum.inl)++links cs)=_
  rw [spell_append,spell_cons,spell_literals,ofList_toList]

private theorem link_factor (xs : (i : Fin n)→Tuple A (arity i))
    (cs : List (Var arity×Word A)) (u : Word A) (h : u∈cs.map Prod.snd) :
    Substring.Factor u (spell xs (links cs)) := by
  induction cs with
  | nil => contradiction
  | cons z cs ih =>
    rw [link_spell]
    rcases List.mem_cons.mp h with he|he
    · subst u
      exact ⟨Symbol.render xs (.inr z.1),spell xs (links cs),rfl⟩
    · exact (ih he).trans ⟨Symbol.render xs (.inr z.1)*z.2,1,by simp only [mul_one]⟩

/-- Literal blocks needed by a test are substrings of its realized
output. A finite inventory of observed substrings suffices for the
ordinary (unreduced) reconstruction. -/
theorem literal_block_factor (xs : (i : Fin n)→Tuple A (arity i))
    (row : List (Symbol A arity)) (u : Word A) (h : u∈words (encode row)) :
    Substring.Factor u (spell xs row) := by
  rw [←decode_encode row]
  change Substring.Factor u
    (spell xs ((encode row).first.toList.map Sum.inl++links (encode row).following))
  rw [spell_append,spell_literals,ofList_toList]
  rcases List.mem_cons.mp h with he|he
  · subst u
    exact ⟨1,spell xs (links (encode row).following),by simp only [one_mul]⟩
  · exact (link_factor xs _ u he).trans ⟨(encode row).first,1,by simp only [mul_one]⟩

end P13.MCFG.LiteralBlocks
