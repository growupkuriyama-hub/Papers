import P13.WordRuntime.MeteredWordFactors
import P11.ExecutableWordObserver

/-! Compile the finite word reconstruction with charged list
operations. Typed merges come from a pair of *observations*, so no
unpriced search for a common context is hidden in the implementation. -/
namespace P11.WordWork.Factors

open FreeMonoid P11.FixedTyping
open P11.FixedTyping.DirectWordRec (multiplyLetters tableTyping multiplyLetters_spec)

variable {A S : Type*}

structure SpelledRules (A : Type*) where
  names : List (List A)
  initial : List (List A)
  empty : List (List A)
  letter : List (List A × A)
  unit : List (List A × List A)
  pair : List (List A × List A × List A)

section WordRules
variable [DecidableEq A] [Semigroup S] [DecidableEq S]

private abbrev Occ (A : Type*) := List A × List A × List A

private def factorWords (os : List (Occ A)) : Work (List (List A)) :=
  map (fun x => Work.ret x.2.1) os

private def letters (xs : List (List A)) : Work (List (List A × A)) :=
  flatMap (fun x => match x with
    | [a] => Work.ret [(x,a)]
    | _ => Work.ret []) xs

private def pairRules (xs : List (List A)) : Work (List (List A × List A × List A)) :=
  flatMap (fun x => (cuts x).thenDo (fun cs => map (fun p => Work.ret (x,p.1,p.2)) cs)) xs

private def testEdge (f : A → S) (p q : Occ A) : Work Bool :=
  let e₁ := eqWord p.1 q.1
  let e₂ := eqWord p.2.2 q.2.2
  let t₁ := multiplyLetters f p.2.1
  let t₂ := multiplyLetters f q.2.1
  let e₃ := @eqAtom (WithOne S) (inferInstanceAs (DecidableEq (Option S))) t₁.1 t₂.1
  ⟨e₁.value && e₂.value && e₃.value,
    e₁.steps+e₂.steps+t₁.2+t₂.2+e₃.steps+2⟩

private theorem testEdge_spec (f : A → S) (p q : Occ A) :
    (testEdge f p q).value=true ↔
      p.1=q.1 ∧ p.2.2=q.2.2 ∧
        tableTyping f (ofList p.2.1)=tableTyping f (ofList q.2.1) := by
  simp only [testEdge,Bool.and_eq_true,eqWord_spec,eqAtom,multiplyLetters_spec,decide_eq_true_eq]
  tauto

private def unitRules (f : A → S) (os : List (Occ A)) : Work (List (List A × List A)) :=
  flatMap (fun p => flatMap (fun q =>
    (testEdge f p q).thenDo (fun ok => Work.ret (if ok then [(p.2.1,q.2.1)] else []))) os) os

def compile (f : A → S) (ds : List (List A)) : Work (SpelledRules A) :=
  (occurrences ds).thenDo fun os =>
    let xs := factorWords os
    let es := filter (fun x => eqWord x []) xs.value
    let ls := letters xs.value
    let us := unitRules f os
    let ps := pairRules xs.value
    ⟨⟨xs.value,ds,es.value,ls.value,us.value,ps.value⟩,
      xs.steps+es.steps+ls.steps+us.steps+ps.steps+1⟩

variable {f : A → S} {ds : List (List A)}

theorem compile_names {x : List A} :
    x ∈ (compile f ds).value.names ↔ ∃ l r, l++x++r ∈ ds := by
  simp only [compile,Work.thenDo,factorWords,map_value,Work.ret,List.mem_map,Prod.exists,
    occurrences_mem]
  exact ⟨fun ⟨l,y,r,h,e⟩ => ⟨l,r,e ▸ h⟩,fun ⟨l,r,h⟩ => ⟨l,x,r,h,rfl⟩⟩

theorem compile_empty {x : List A} :
    x ∈ (compile f ds).value.empty ↔ x ∈ (compile f ds).value.names ∧ x=[] := by
  simp only [compile,Work.thenDo,filter_value,List.mem_filter,eqWord_spec]

theorem compile_letter {x : List A} {a : A} :
    (x,a) ∈ (compile f ds).value.letter ↔ x ∈ (compile f ds).value.names ∧ x=[a] := by
  change _ ↔ x ∈ (factorWords (occurrences ds).value).value ∧ x=[a]
  simp only [compile,Work.thenDo,letters,flatMap_value,List.mem_flatMap]
  constructor
  · rintro ⟨y,hy,h⟩
    cases y with
    | nil => simp [Work.ret] at h
    | cons b ys =>
      cases ys with
      | nil =>
        simp only [Work.ret,List.mem_singleton,Prod.mk.injEq] at h
        exact ⟨h.1 ▸ hy,h.1.trans (congrArg (fun z => [z]) h.2.symm)⟩
      | cons c ys => simp [Work.ret] at h
  · rintro ⟨h,rfl⟩
    exact ⟨[a],h,by simp [Work.ret]⟩

theorem compile_pair {x y z : List A} :
    (x,y,z) ∈ (compile f ds).value.pair ↔ x ∈ (compile f ds).value.names ∧ y++z=x := by
  change _ ↔ x ∈ (factorWords (occurrences ds).value).value ∧ y++z=x
  simp only [compile,Work.thenDo,pairRules,flatMap_value,List.mem_flatMap,map_value,Work.ret,
    List.mem_map,Prod.exists,Prod.mk.injEq,cuts_mem]
  constructor
  · rintro ⟨t,ht,u,v,h,rfl,rfl,rfl⟩
    exact ⟨ht,h⟩
  · rintro ⟨ht,h⟩
    exact ⟨x,ht,y,z,h,rfl,rfl,rfl⟩

theorem compile_unit {x y : List A} :
    (x,y) ∈ (compile f ds).value.unit ↔
      tableTyping f (ofList x)=tableTyping f (ofList y) ∧
        ∃ l r, l++x++r ∈ ds ∧ l++y++r ∈ ds := by
  simp only [compile,Work.thenDo,unitRules,flatMap_value,List.mem_flatMap]
  constructor
  · rintro ⟨⟨l,a,r⟩,h₁,⟨l',b,r'⟩,h₂,h⟩
    split at h
    next hc =>
      obtain ⟨hl,hr,ht⟩ := (testEdge_spec f _ _).mp hc
      have hu : (x,y)=(a,b) := by simpa [Work.ret] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
      change l=l' at hl
      change r=r' at hr
      subst l'
      subst r'
      exact ⟨ht,l,r,(occurrences_mem ds l x r).mp h₁,(occurrences_mem ds l y r).mp h₂⟩
    next => simp [Work.ret] at h
  · rintro ⟨ht,l,r,hx,hy⟩
    have he := (testEdge_spec f (l,x,r) (l,y,r)).mpr ⟨rfl,rfl,ht⟩
    exact ⟨(l,x,r),(occurrences_mem ds l x r).mpr hx,
      (l,y,r),(occurrences_mem ds l y r).mpr hy,by simp [he,Work.ret]⟩

end WordRules

section Bounds
variable [DecidableEq A] [Semigroup S] [DecidableEq S]

omit [DecidableEq A] in
private theorem typedOccurrence_size (ds : List (List A)) {p : Occ A}
    (hp : p ∈ (occurrences ds).value) :
    p.1.length+1≤budget ds ∧ p.2.1.length+1≤budget ds ∧ p.2.2.length+1≤budget ds := by
  rcases p with ⟨l,x,r⟩
  have h := datum_le_budget ((occurrences_mem ds l x r).mp hp)
  simp only [List.length_append] at h
  change l.length+1≤budget ds ∧ x.length+1≤budget ds ∧ r.length+1≤budget ds
  exact ⟨by omega,by omega,by omega⟩

/-- Compiler steps and explicit output lengths. They include the
cost of comparing both exterior words and evaluating both types
for every candidate edge. -/
theorem compile_bounds (f : A → S) (ds : List (List A)) :
    let B := budget ds
    let P := compile f ds
    P.steps≤100*B^8 ∧ P.value.names.length≤B^3 ∧ P.value.initial.length≤B ∧
      P.value.empty.length≤B^3 ∧ P.value.letter.length≤B^3 ∧
      P.value.unit.length≤B^6 ∧ P.value.pair.length≤B^4 := by
  dsimp only
  let B := budget ds
  let os := (occurrences ds).value
  let xs := (factorWords os).value
  have hB : 1≤B := by dsimp [B,budget]; omega
  have mono {i j : ℕ} (h : i≤j) : B^i≤B^j := Nat.pow_le_pow_right hB h
  have hn₀ : 1≤B^8 := by simpa using Nat.pow_le_pow_left hB 8
  have hn₁ : B≤B^8 := by simpa using mono (show 1≤8 by decide)
  have hn₂ := mono (show 2≤8 by decide)
  have hn₃ := mono (show 3≤8 by decide)
  have hn₄ := mono (show 4≤8 by decide)
  have hn₅ := mono (show 5≤8 by decide)
  have hn₇ := mono (show 7≤8 by decide)
  obtain ⟨ho,hol⟩ := occurrences_bounds ds
  have hol' : os.length≤B^3 := hol
  have hxs : xs.length≤B^3 := by simpa [xs,factorWords,map_value] using hol'
  have hsz (x : List A) (hx : x ∈ xs) : x.length+1≤B := by
    have hx' : x ∈ (compile f ds).value.names := hx
    obtain ⟨l,r,h⟩ := compile_names.mp hx'
    have hh := datum_le_budget h
    simp only [List.length_append] at hh
    exact Nat.le_trans (by omega : x.length+1≤l.length+x.length+r.length+1) hh
  have htypes (p q : Occ A) (hp : p ∈ os) (hq : q ∈ os) : (testEdge f p q).steps≤7*B := by
    obtain ⟨hl,hx,hr⟩ := typedOccurrence_size ds hp
    have hb := eqWord_steps p.1 q.1
    have hc := eqWord_steps p.2.2 q.2.2
    obtain ⟨_,hy,_⟩ := typedOccurrence_size ds hq
    simp only [testEdge,multiplyLetters_spec,eqAtom]
    omega
  have hx := (map_steps (fun x : Occ A => Work.ret x.2.1) os 1 (fun _ _ => Nat.le_refl 1)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hol') _)
  have he := (filter_steps (fun x : List A => eqWord x []) xs B
    (fun x hx => (eqWord_steps _ _).trans (hsz x hx))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hxs) _)
  have hel : (filter (fun x : List A => eqWord x []) xs).value.length≤B^3 := by
    rw [filter_value]
    exact (List.length_filter_le _ _).trans hxs
  obtain ⟨hlet,hletl⟩ := flatMap_bounds (fun x : List A => match x with
      | [a] => Work.ret [(x,a)] | _ => Work.ret []) xs 1 1 (by
    intro x _
    rcases x with _ | ⟨a,_ | ⟨b,x⟩⟩ <;> simp [Work.ret])
  have hlet' : (letters xs).steps≤1+B^3*3 := hlet.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hxs) _)
  have hletl' : (letters xs).value.length≤B^3 := by
    simpa using hletl.trans (Nat.mul_le_mul_right 1 hxs)
  have hpstep (x : List A) (hx : x ∈ xs) :
      ((cuts x).thenDo (fun cs => map (fun p => Work.ret (x,p.1,p.2)) cs)).steps≤7*B^2 ∧
      ((cuts x).thenDo (fun cs => map (fun p => Work.ret (x,p.1,p.2)) cs)).value.length≤B := by
    have len := hsz x hx
    have ht := (cuts_steps x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len 2))
    have hm := (map_steps (fun p : List A × List A => Work.ret (x,p.1,p.2)) (cuts x).value 1
      (fun _ _ => Nat.le_refl 1)).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by simpa [cuts_length] using len)) _)
    have hB2 : B≤B^2 := by simpa using mono (show 1≤2 by decide)
    simp only [Work.thenDo,map_value,List.length_map,cuts_length]
    exact ⟨by nlinarith only [ht,hm,hB,hB2],len⟩
  obtain ⟨hp,hpl⟩ := flatMap_bounds _ xs (7*B^2) B hpstep
  have hp' : (pairRules xs).steps≤1+B^3*(7*B^2+B+1) := hp.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hxs) _)
  have hpl' : (pairRules xs).value.length≤B^4 :=
    (hpl.trans (Nat.mul_le_mul_right _ hxs)).trans_eq (by ring)
  have step (p q : Occ A) (hp : p ∈ os) (hq : q ∈ os) :
      ((testEdge f p q).thenDo (fun ok =>
        Work.ret (if ok then [(p.2.1,q.2.1)] else []))).steps≤9*B ∧
      ((testEdge f p q).thenDo (fun ok =>
        Work.ret (if ok then [(p.2.1,q.2.1)] else []))).value.length≤1 := by
    have ht := htypes p q hp hq
    simp only [Work.thenDo,Work.ret]
    refine ⟨by omega,?_⟩
    split <;> simp
  have inner (p : Occ A) (hp : p ∈ os) :
      (flatMap (fun q => (testEdge f p q).thenDo (fun ok =>
        Work.ret (if ok then [(p.2.1,q.2.1)] else []))) os).steps≤13*B^4 ∧
      (flatMap (fun q => (testEdge f p q).thenDo (fun ok =>
        Work.ret (if ok then [(p.2.1,q.2.1)] else []))) os).value.length≤B^3 := by
    obtain ⟨hh,hl⟩ := flatMap_bounds _ os (9*B) 1 (fun q hq => step p q hp hq)
    have hc := hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hol') _)
    have hB3 : B^3≤B^4 := mono (by decide)
    have h34 : 1≤B^4 := by simpa using mono (show 0≤4 by decide)
    exact ⟨by nlinarith only [hc,hB3,h34],by simpa using hl.trans (Nat.mul_le_mul_right 1 hol')⟩
  obtain ⟨hu,hul⟩ := flatMap_bounds _ os (13*B^4) (B^3) inner
  have hu' : (unitRules f os).steps≤1+B^3*(13*B^4+B^3+1) :=
    hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hol') _)
  have hul' : (unitRules f os).value.length≤B^6 :=
    (hul.trans (Nat.mul_le_mul_right _ hol')).trans_eq (by ring)
  have hn₆ := mono (show 6≤8 by decide)
  change (occurrences ds).steps+((factorWords os).steps+
      (filter (fun x : List A => eqWord x []) xs).steps+
      (letters xs).steps+(unitRules f os).steps+(pairRules xs).steps+1)+1 ≤ _ ∧ _
  -- Expand the cost in its actual order, keeping the output-length bounds separate.
  refine ⟨?_,hxs,length_le_budget ds,hel,hletl',hul',hpl'⟩
  have hx' : (factorWords os).steps≤1+B^3*2 := hx
  have he' : (filter (fun x : List A => eqWord x []) xs).steps≤1+B^3*(B+1) := he
  change (occurrences ds).steps≤20*B^4 at ho
  nlinarith only [ho,hx',he',hlet',hu',hp',hn₀,hn₃,hn₄,hn₅,hn₆,hn₇]

end Bounds

end P11.WordWork.Factors
