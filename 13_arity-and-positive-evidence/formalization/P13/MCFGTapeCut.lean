import P13.MCFGOuterTape

/-! A boundary read in the original word is a boundary of the
component tape whenever it does not divide a distinguished
component. Marks give such boundaries on both sides. -/
namespace P13.MCFG.TreeFrame
open P11.FixedTyping P13.Completion

variable {A : Type*} {d : ℕ}

def SafeCut (x : Tuple A d) (k : ℕ) (ps : List (Token A d)) : Prop :=
  ∀ pre i post, ps=pre++Token.hole i::post →
    ¬ ((spelling x pre).length<k ∧ k<(spelling x pre).length+(x i).val.length)

def AvoidsMark (x : Tuple A d) (k : ℕ) (ps : List (Token A d)) : Prop :=
  ∀ pre i post, ps=pre++Token.hole i::post →
    ¬ ((spelling x pre).length≤k ∧ k<(spelling x pre).length+(x i).val.length)

theorem AvoidsMark.before {x : Tuple A d} {k : ℕ} {ps : List (Token A d)}
    (m : AvoidsMark x k ps) : SafeCut x k ps := by
  intro pre i post hs ⟨h₁,h₂⟩
  exact m pre i post hs ⟨h₁.le,h₂⟩

theorem AvoidsMark.after {x : Tuple A d} {k : ℕ} {ps : List (Token A d)}
    (m : AvoidsMark x k ps) : SafeCut x (k+1) ps := by
  intro pre i post hs ⟨h₁,h₂⟩
  exact m pre i post hs ⟨by omega,by omega⟩

private theorem length_cons (x : Tuple A d) (z : Token A d) (ps : List (Token A d)) :
    (spelling x (z::ps)).length=(z.at x).length+(spelling x ps).length :=
  FreeMonoid.length_mul ..

/-- A cut at a measured position splits only the tape, not its
components. The resulting literal/marker lists can be reused with
other fillings even if the position of the boundary then shifts. -/
theorem safeCut_split {x : Tuple A d} (ps : List (Token A d)) (k : ℕ)
    (h : SafeCut x k ps) (bound : k≤(spelling x ps).length) :
    ∃ pre post, ps=pre++post ∧ (spelling x pre).length=k := by
  induction ps generalizing k with
  | nil =>
    change k≤0 at bound
    exact ⟨[],[],rfl,by exact (Nat.eq_zero_of_le_zero bound).symm⟩
  | cons z zs ih =>
    by_cases hk : k=0
    · exact ⟨[],z::zs,rfl,hk.symm⟩
    have hge : (z.at x).length≤k := by
      by_contra! H
      cases z with
      | letter c =>
        change (FreeMonoid.of c).length>k at H
        rw [FreeMonoid.length_of] at H
        omega
      | hole i =>
        apply h [] i zs rfl
        change 0<k ∧ k<0+(x i).val.length
        rw [Nat.zero_add]
        exact ⟨Nat.pos_of_ne_zero hk,H⟩
    have hsafe : SafeCut x (k-(z.at x).length) zs := by
      intro pre i post hs ⟨hl,hr⟩
      apply h (z::pre) i post (congrArg (z::·) hs)
      rw [length_cons]
      exact ⟨by omega,by omega⟩
    rw [length_cons] at bound
    obtain ⟨pre,post,he,hLen⟩ := ih _ hsafe (by omega)
    refine ⟨z::pre,post,congrArg (z::·) he,?_⟩
    rw [length_cons,hLen]
    omega

theorem safeCut_split_spell {x y : Tuple A d} (ps : List (Token A d)) (k : ℕ)
    (h : SafeCut x k ps) (bound : k≤(spelling x ps).length) :
    ∃ pre post, ps=pre++post ∧ (spelling x pre).length=k ∧
      spelling x ps=spelling x pre*spelling x post ∧
      spelling y ps=spelling y pre*spelling y post := by
  obtain ⟨pre,post,he,hl⟩ := safeCut_split ps k h bound
  exact ⟨pre,post,he,hl,he ▸ spelling_append x pre post,he ▸ spelling_append y pre post⟩


private theorem safeCut_suffix {x : Tuple A d} (pre tail : List (Token A d)) (k : ℕ)
    (h : SafeCut x ((spelling x pre).length+k) (pre++tail)) : SafeCut x k tail := by
  intro l i r hs ⟨hl,hr⟩
  apply h (pre++l) i r (by rw [hs,List.append_assoc])
  rw [spelling_append,FreeMonoid.length_mul]
  exact ⟨by omega,by omega⟩

def cutOffsets : List ℕ → List ℕ
  | [] => []
  | k::ns => k::(cutOffsets ns).map (k+·)

/-- A chosen factorization of the old word into consecutive
intervals, none of whose boundaries cut a hole, gives a common
factorization of the literal/component tape. -/
theorem cut_all {x : Tuple A d} (ps : List (Token A d)) (ns : List ℕ)
    (len : ns.sum=(spelling x ps).length)
    (good : ∀ k∈cutOffsets ns, SafeCut x k ps) :
    ∃ rows : List (List (Token A d)), rows.flatten=ps ∧
      (rows.map fun row => (spelling x row).length)=ns := by
  induction ns generalizing ps with
  | nil =>
    have hn : ps=[] := by
      cases ps with
      | nil => rfl
      | cons a ps =>
        change 0=(spelling x (a::ps)).length at len
        rw [length_cons] at len
        cases a with
        | letter c =>
          change 0=(FreeMonoid.of c).length+(spelling x ps).length at len
          rw [FreeMonoid.length_of] at len
          omega
        | hole i =>
          exact ((x i).property (FreeMonoid.length_eq_zero.mp (by
            change 0=(x i).val.length+(spelling x ps).length at len
            omega))).elim
    exact ⟨[],hn.symm,rfl⟩
  | cons k ns ih =>
    have hk : k≤(spelling x ps).length := by simp only [List.sum_cons] at len; omega
    obtain ⟨pre,post,he,hpre⟩ := safeCut_split ps k (good k List.mem_cons_self) hk
    subst ps
    have hLen : ns.sum=(spelling x post).length := by
      rw [spelling_append,FreeMonoid.length_mul,hpre,List.sum_cons] at len
      omega
    have hGood : ∀ n∈cutOffsets ns, SafeCut x n post := by
      intro n hn
      apply safeCut_suffix pre
      rw [hpre]
      exact good (k+n) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n,hn,rfl⟩))
    obtain ⟨rows,hRows,hList⟩ := ih post hLen hGood
    exact ⟨pre::rows,by simp only [List.flatten_cons,hRows],
      by simp only [List.map_cons,hpre,hList]⟩


theorem safeCut_zero (x : Tuple A d) (ps : List (Token A d)) : SafeCut x 0 ps := by
  intro _ _ _ _ hh
  exact Nat.not_lt_zero _ hh.1

theorem safeCut_end (x : Tuple A d) (ps : List (Token A d)) :
    SafeCut x (spelling x ps).length ps := by
  intro pre i post hs ⟨_, hh⟩
  rw [hs,spelling_append,FreeMonoid.length_mul,length_cons] at hh
  change (spelling x pre).length+((x i).val.length+(spelling x post).length)<
    (spelling x pre).length+(x i).val.length at hh
  omega

private theorem word_pieces_unique (xs ys : List (Word A))
    (lengths : xs.map FreeMonoid.length=ys.map FreeMonoid.length)
    (equal : xs.prod=ys.prod) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,List.prod_cons] at lengths equal
      have he := congrArg FreeMonoid.toList equal
      rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul] at he
      have he₁ := congrArg (List.take x.length) he
      have he₂ := congrArg (List.drop x.length) he
      have hw : x.toList.length=x.length := rfl
      have hz : y.toList.length=x.length := lengths.1.symm
      rw [List.take_left' hw,List.take_left' hz] at he₁
      rw [List.drop_left' hw,List.drop_left' hz] at he₂
      rw [FreeMonoid.toList.injective he₁,ih ys lengths.2 (FreeMonoid.toList.injective he₂)]

/-- Preserve the exact factorization into source words, not just
the boundary coordinates. Applied to the original slot/run words,
it recovers their literal/marker template simultaneously for all
reset stages. -/
theorem cut_all_words {x : Tuple A d} (ps : List (Token A d)) (ws : List (Word A))
    (word : ws.prod=spelling x ps)
    (good : ∀ k∈cutOffsets (ws.map FreeMonoid.length), SafeCut x k ps) :
    ∃ rows : List (List (Token A d)), rows.flatten=ps ∧ rows.map (spelling x)=ws := by
  have hl : ∀ xs : List (Word A), (xs.map FreeMonoid.length).sum=xs.prod.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.prod_cons,FreeMonoid.length_mul,ih]
  obtain ⟨rows,he,hs⟩ := cut_all ps _ ((hl ws).trans (congrArg FreeMonoid.length word)) good
  refine ⟨rows,he,word_pieces_unique _ _ ?_ ?_⟩
  · simpa only [List.map_map,Function.comp_def] using hs
  · rw [←spelling_flatten,he,word]


/-- In particular the cuts on either side of marked letters are
legal whenever the selected components avoid those letters. The
two exterior cuts are always legal. -/
theorem cut_all_marked_words {x : Tuple A d} (ps : List (Token A d)) (ws : List (Word A))
    (word : ws.prod=spelling x ps)
    (cuts : ∀ k∈cutOffsets (ws.map FreeMonoid.length),
      k=0 ∨ k=(spelling x ps).length ∨ AvoidsMark x k ps ∨
        (∃ j, k=j+1 ∧ AvoidsMark x j ps)) :
    ∃ rows : List (List (Token A d)), rows.flatten=ps ∧ rows.map (spelling x)=ws := by
  apply cut_all_words ps ws word
  intro k hk
  rcases cuts k hk with rfl | rfl | h | ⟨j,rfl,h⟩
  · exact safeCut_zero x ps
  · exact safeCut_end x ps
  · exact h.before
  · exact h.after

end P13.MCFG.TreeFrame
