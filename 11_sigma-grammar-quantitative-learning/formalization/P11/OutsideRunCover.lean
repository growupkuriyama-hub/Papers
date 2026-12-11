import P11.OutsideFactorPieces
import P11.OrderedIdempotentFactor

/-! Condition (F) gives a bounded piece cover outside the minimal
ideal without a full factorization forest. Cut off a constant-letter
run together with the first different letter, and repeat. A long
sequence of these chunks would contain an idempotent interval of
chunks. That factor is not pure, a contradiction. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid
variable {A M : Type*} [Monoid M]

private def RunChunk (u : List A) : Prop :=
  ∃ a b : A, ∃ n : ℕ, 0<n ∧ b≠a ∧ u=List.replicate n a ++ [b]

private theorem split_const (a : A) (u : List A) :
    ∃ n t, u=List.replicate n a++t ∧
      (t=[] ∨ ∃ b v, t=b::v ∧ b≠a) := by
  classical
  induction u with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | cons b u ih =>
    by_cases h : b=a
    · obtain ⟨n,t,ht,hret⟩ := ih
      exact ⟨n+1,t,by rw [h,ht,List.replicate_succ,List.cons_append],hret⟩
    · exact ⟨0,b::u,rfl,Or.inr ⟨b,u,rfl,h⟩⟩

private theorem runs_and_tail (u : List A) :
    ∃ cs : List (List A), ∃ t : List A,
      cs.flatten++t=u ∧ (∀ w∈cs, RunChunk w) ∧
      (t=[] ∨ ∃ a n, t=List.replicate n a) := by
  generalize he : u.length = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    cases u with
    | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
    | cons a u =>
      obtain ⟨k,t,h,ht⟩ := split_const a u
      rcases ht with ht | ⟨b,v,hb,hne⟩
      · subst t
        refine ⟨[], List.replicate (k+1) a, ?_, by simp, Or.inr ⟨a,k+1,rfl⟩⟩
        simp [h,List.replicate_succ]
      · subst t
        have hl : v.length<n := by
          simp [h] at he
          omega
        obtain ⟨cs,t,heq,hcs,ht⟩ := ih v.length hl v rfl
        refine ⟨(List.replicate (k+1) a++[b])::cs,t,?_,?_,ht⟩
        · simp only [List.flatten_cons,List.append_assoc, List.singleton_append, List.replicate_succ,
            List.cons_append, ← heq]
          rw [h]
          simp [heq]
        · intro w hw
          rcases List.mem_cons.mp hw with hh | hh
          · exact ⟨a,b,k+1,by omega,hne,hh⟩
          · exact hcs w hh

private theorem outside_middle (s : FreeMonoid A →* M) {J : M → Prop} (hJ : IdealPred J)
    (p u q : List A) (h : ¬J (wordValue s (p++u++q))) :
    ¬J (wordValue s u) := by
  intro hu
  have hl : J (wordValue s p * wordValue s u) := hJ.mul_left hu
  have hr : J ((wordValue s p * wordValue s u)*wordValue s q) := hJ.mul_right hl
  apply h
  simpa only [wordValue,ofList_append,map_mul] using hr

private theorem wordValue_flatten (s : FreeMonoid A →* M) (cs : List (List A)) :
    wordValue s cs.flatten=(cs.map (wordValue s)).prod := by
  induction cs with
  | nil => simp [wordValue]
  | cons c cs ih =>
    simp only [List.flatten_cons, List.map_cons, List.prod_cons, wordValue, ofList_append, map_mul]
    rw [← ih]

private theorem interval_flatten_factor {cs : List (List A)} (i j : ℕ) :
    (cs.take i).flatten ++ (intervalFactor cs i j).flatten ++
      ((cs.drop i).drop (j-i)).flatten = cs.flatten := by
  simp only [List.append_assoc, ← List.flatten_append, intervalFactor,
    List.take_append_drop]

private theorem chunk_has_two {cs : List (List A)} (hc : ∀ c ∈ cs, RunChunk c)
    (hne : cs≠[]) : ∃ a b : A, a∈cs.flatten ∧ b∈cs.flatten ∧ b≠a := by
  obtain ⟨c,hm⟩ := List.exists_mem_of_ne_nil cs hne
  obtain ⟨a,b,k,hk,hne,rfl⟩ := hc c hm
  refine ⟨a,b, List.mem_flatten.mpr ⟨_,hm,?_⟩, List.mem_flatten.mpr ⟨_,hm,by simp⟩, hne⟩
  exact List.mem_append_left _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hk,rfl⟩)

private theorem count_chunks [Fintype M] (s : FreeMonoid A →* M)
    {J : M → Prop} (hJ : IdealPred J) {eligible : A → Prop}
    (hF : PureFibre s J eligible) {cs : List (List A)} (hc : ∀ c∈cs, RunChunk c)
    {t : List A} (hword : ¬J (wordValue s (cs.flatten++t))) :
    cs.length < idempotentIntervalBound (Fintype.card M) := by
  by_contra h
  have hl : idempotentIntervalBound (Fintype.card M) ≤
      (cs.map (wordValue s)).length := by simpa using Nat.le_of_not_lt h
  obtain ⟨i,j,hij,hj,he⟩ := exists_idempotent_interval _ hl
  let u := intervalFactor cs i j
  have hup : (cs.take i).flatten ++ u.flatten ++ (((cs.drop i).drop (j-i)).flatten++t) =
      cs.flatten++t := by rw [← List.append_assoc, interval_flatten_factor]
  have hout : ¬J (wordValue s u.flatten) :=
    outside_middle s hJ _ _ _ (hup.symm ▸ hword)
  have hnon : u≠[] := by
    intro ht
    have hh : 0 < u.length := by
      have hj' : j ≤ cs.length := by simpa using hj
      simp [u,intervalFactor]
      omega
    simp [ht] at hh
  obtain ⟨a,b,ha,hb,hab⟩ := chunk_has_two
    (fun c hm => hc c (List.mem_of_mem_drop (List.mem_of_mem_take hm))) hnon
  have hu : wordValue s u.flatten = (intervalFactor (cs.map (wordValue s)) i j).prod := by
    rw [wordValue_flatten]
    simp only [u,intervalFactor,List.map_drop,List.map_take]
  obtain ⟨d,_,hd⟩ := hF u.flatten (List.ne_nil_of_mem ha) hout (hu.symm ▸ he)
  exact hab ((hd b hb).trans (hd a ha).symm)

private def singletonCover (eligible : A → Prop) (w : List A) (k : ℕ) (h : w.length≤k) :
    PieceCover eligible w k where
  pieces := w.map (fun a => [a])
  nonempty := by simp
  admissible := by simp [Piece]
  spell := by
    clear h
    induction w with
    | nil => rfl
    | cons a w ih => simp [ih]
  count_le := by simpa using h

private def appendCover {eligible : A → Prop} {v w : List A} {m n : ℕ}
    (x : PieceCover eligible v m) (y : PieceCover eligible w n) :
    PieceCover eligible (v++w) (m+n) where
  pieces := x.pieces++y.pieces
  nonempty := fun u hu => (List.mem_append.mp hu).elim (x.nonempty _) (y.nonempty _)
  admissible := fun u hu => (List.mem_append.mp hu).elim (x.admissible _) (y.admissible _)
  spell := by rw [List.flatten_append,x.spell,y.spell]
  count_le := by simpa using Nat.add_le_add x.count_le y.count_le

private theorem wordValue_replicate (s : FreeMonoid A →* M) (a : A) (k : ℕ) :
    wordValue s (List.replicate k a)=(wordValue s [a])^k := by
  induction k with
  | zero => simp [wordValue]
  | succ k ih =>
    have h : List.replicate (k+1) a = [a] ++ List.replicate k a := by
      simp [List.replicate_succ]
    rw [h,pow_succ']
    simpa only [wordValue,ofList_append,map_mul] using
      congrArg (fun v => (wordValue s [a])*v) ih

private theorem cover_run (s : FreeMonoid A →* M) {J : M → Prop} (hJ : IdealPred J)
    {eligible : A → Prop} (hF : PureFibre s J eligible) {r : ℕ} (hr : 0<r)
    (hp : ∀ a : A, IsIdempotentElem ((wordValue s [a])^r))
    (a : A) (n : ℕ) (hout : ¬J (wordValue s (List.replicate n a))) :
    Nonempty (PieceCover eligible (List.replicate n a) r) := by
  by_cases hn : n≤r
  · exact ⟨singletonCover _ _ _ (by simpa using hn)⟩
  have hh : List.replicate r a ++ List.replicate (n-r) a = List.replicate n a := by
    rw [← List.replicate_add,show r+(n-r)=n by omega]
  have hOut : ¬J (wordValue s (List.replicate r a)) := by
    apply outside_middle s hJ [] _ (List.replicate (n-r) a)
    simpa only [List.nil_append,hh] using hout
  have hIdem : IsIdempotentElem (wordValue s (List.replicate r a)) := by
    rw [wordValue_replicate]
    exact hp a
  have ha : a ∈ List.replicate r a := List.mem_replicate.mpr ⟨hr.ne',rfl⟩
  obtain ⟨b,hB,hpure⟩ := hF _ (List.ne_nil_of_mem ha) hOut hIdem
  have he := hpure a ha
  have heleg : eligible a := he.symm ▸ hB
  have hnon : List.replicate n a ≠ [] :=
    List.ne_nil_of_mem (List.mem_replicate.mpr ⟨by omega,rfl⟩)
  refine ⟨⟨[List.replicate n a],?_,?_,by simp,by simpa using hr⟩⟩
  · intro w hw
    rwa [List.mem_singleton.mp hw]
  · intro w hw
    rw [List.mem_singleton.mp hw]
    exact Or.inr ⟨a, heleg, fun x hx => (List.mem_replicate.mp hx).2⟩

private theorem cover_chunks (s : FreeMonoid A →* M) {J : M → Prop} (hJ : IdealPred J)
    {eligible : A → Prop} (hF : PureFibre s J eligible) {r : ℕ} (hr : 0<r)
    (hp : ∀ a : A, IsIdempotentElem ((wordValue s [a])^r))
    (cs : List (List A)) (hc : ∀ c∈cs, RunChunk c) (ho : ¬J (wordValue s cs.flatten)) :
    Nonempty (PieceCover eligible cs.flatten (cs.length*(r+1))) := by
  induction cs with
  | nil => exact ⟨singletonCover _ [] _ (Nat.zero_le _)⟩
  | cons c cs ih =>
    obtain ⟨a,b,n,hn,hne,he⟩ := hc c List.mem_cons_self
    have hOut₁ : ¬J (wordValue s (List.replicate n a)) := by
      apply outside_middle s hJ [] _ ([b]++cs.flatten)
      simpa [he,List.append_assoc] using ho
    obtain ⟨left⟩ := cover_run s hJ hF hr hp a n hOut₁
    have hOut₂ : ¬J (wordValue s cs.flatten) := by
      apply outside_middle s hJ c _ []
      simpa using ho
    obtain ⟨right⟩ := ih (fun w hw => hc w (List.mem_cons_of_mem _ hw)) hOut₂
    let mid := singletonCover eligible [b] 1 (by simp)
    have hlen : r+1+cs.length*(r+1)=(c::cs).length*(r+1) := by
      simp [Nat.succ_mul, Nat.add_comm]
    have out := appendCover (appendCover left mid) right
    rw [← he, ← List.flatten_cons, hlen] at out
    exact ⟨out⟩

def outsideRunCoverBound (colours r : ℕ) : ℕ :=
  idempotentIntervalBound colours * (r+1) + r

/-- The uniform piece bound holds for all words outside an ideal with
pure idempotent fibres, even for a noncommutative type monoid.
It is independent of the grammar and the word length. -/
theorem outside_pieceCover_of_pureFibre [Fintype M] (s : FreeMonoid A →* M)
    {J : M → Prop} (hJ : IdealPred J) {eligible : A → Prop}
    (hF : PureFibre s J eligible) {r : ℕ} (hr : 0<r)
    (hp : ∀ a : A, IsIdempotentElem ((wordValue s [a])^r)) (w : List A)
    (hOut : ¬J (wordValue s w)) :
    Nonempty (PieceCover eligible w (outsideRunCoverBound (Fintype.card M) r)) := by
  obtain ⟨cs,t,hw,hcs,ht⟩ := runs_and_tail w
  rw [← hw] at hOut ⊢
  have hn := count_chunks s hJ hF hcs hOut
  have hcOut : ¬J (wordValue s cs.flatten) := by
    exact outside_middle s hJ [] _ t (by simpa using hOut)
  have htOut : ¬J (wordValue s t) :=
    outside_middle s hJ cs.flatten t [] (by simpa using hOut)
  obtain ⟨c⟩ := cover_chunks s hJ hF hr hp cs hcs hcOut
  have ht' : Nonempty (PieceCover eligible t r) := by
    rcases ht with rfl | ⟨a,n,rfl⟩
    · exact ⟨singletonCover _ [] _ (Nat.zero_le _)⟩
    · exact cover_run s hJ hF hr hp a n htOut
  obtain ⟨v⟩ := ht'
  let p := appendCover c v
  refine ⟨⟨p.pieces, p.nonempty, p.admissible, p.spell, p.count_le.trans ?_⟩⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn.le) _

end P11.FixedTyping.BinaryCFG.LiteralExtension
