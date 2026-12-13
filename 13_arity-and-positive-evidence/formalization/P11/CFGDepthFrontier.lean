import P11.CFGFramedCell
import P11.CFGSentinelPositions

/-! Real occurrences at a specified depth. A retained list of
positions is compiled back to an actual marked antichain. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

namespace Parse

def markDepth {T : ℕ} (short : ShortChoice G T) (keep : ℕ → ℕ → Bool) :
    {X : N} → (p : Parse G X) → ℕ → ℕ → Option (Mark G p)
  | _, p, 0, off =>
    if keep off p.yield.length then some (.atRoot p (short p).val) else none
  | _, .leaf _, _+1, _ => none
  | _, .unit _ p, k+1, off => (markDepth short keep p k off).map Mark.unit
  | _, .fork _ p q, k+1, off =>
    match markDepth short keep p k off, markDepth short keep q k (off+p.yield.length) with
    | none, none => none
    | some m, none => some (.left m)
    | none, some n => some (.right n)
    | some m, some n => some (.both m n)

def depthSpans {T : ℕ} (short : ShortChoice G T) :
    {X : N} → Parse G X → ℕ → ℕ → List (Located G)
  | X, p, 0, off => [(off,⟨X,⟨p,(short p).val⟩⟩)]
  | _, .leaf _, _+1, _ => []
  | _, .unit _ p, k+1, off => depthSpans short p k off
  | _, .fork _ p q, k+1, off =>
    depthSpans short p k off ++ depthSpans short q k (off+p.yield.length)

theorem markDepth_locations {T : ℕ} (short : ShortChoice G T) (keep : ℕ → ℕ → Bool)
    (p : Parse G X) (k off : ℕ) :
    ((p.markDepth short keep k off).map (fun m => m.locations off)).getD [] =
      (p.depthSpans short k off).filter (fun z => keep z.1 z.width) := by
  induction p generalizing k off with
  | leaf =>
    cases k with
    | zero => simp [markDepth,depthSpans,Located.width,Mark.locations]; split <;> simp_all
    | succ k => rfl
  | unit _ p ih =>
    cases k with
    | zero => simp [markDepth,depthSpans,Located.width,Mark.locations]; split <;> simp_all
    | succ k =>
      have h := ih k off
      cases he : p.markDepth short keep k off <;> simpa [markDepth,he,depthSpans,Mark.locations] using h
  | fork _ p q ihp ihq =>
    cases k with
    | zero => simp [markDepth,depthSpans,Located.width,Mark.locations]; split <;> simp_all
    | succ k =>
      have h := congrArg₂ List.append (ihp k off) (ihq k (off+p.yield.length))
      cases he : p.markDepth short keep k off <;> cases hf : q.markDepth short keep k (off+p.yield.length) <;>
        simpa [markDepth,he,hf,Mark.locations,depthSpans,List.filter_append] using h

theorem depthSpans_short {T : ℕ} (short : ShortChoice G T) (p : Parse G X) (k off : ℕ) :
    ∀ z ∈ p.depthSpans short k off, z.2.2.after.yield.length≤T := by
  induction p generalizing k off with
  | leaf =>
    cases k <;> simp [depthSpans]
    exact (short _).property
  | unit _ p ih =>
    cases k
    · simp [depthSpans]
      exact (short _).property
    · exact ih _ _
  | fork _ p q ihp ihq =>
    cases k
    · simp [depthSpans]
      exact (short _).property
    · intro z hz
      rcases List.mem_append.mp hz with hl | hr
      · exact ihp _ _ _ hl
      · exact ihq _ _ _ hr

theorem depthSpans_geometry {T : ℕ} (short : ShortChoice G T) (p : Parse G X) (k off : ℕ) :
    (p.depthSpans short k off).Pairwise (fun z w => z.1+z.width≤w.1) ∧
      ∀ z ∈ p.depthSpans short k off, off≤z.1 ∧ z.1+z.width≤off+p.yield.length := by
  have hm := p.markDepth_locations short (fun _ _ => true) k off
  rw [List.filter_true] at hm
  cases h : p.markDepth short (fun _ _ => true) k off with
  | none => simp [h] at hm; rw [hm]; simp
  | some m =>
    simp only [h,Option.map_some,Option.getD_some] at hm
    rw [← hm]
    exact ⟨m.location_disjoint off,fun _ hz => m.location_bounds off hz⟩

/-- If every depth has at most W long occurrences, then the yield
is covered by at most 1+2WH short subtrees, where H is the height. -/
theorem length_of_depth_width {T W : ℕ} (short : ShortChoice G T)
    (p : Parse G X) (hT : 1≤T) (off : ℕ)
    (hwidth : ∀ k, ((p.depthSpans short k off).filter fun z => decide (T<z.width)).length ≤ W) :
    p.yield.length ≤ (1+2*W*p.height)*T := by
  let count {Y : N} (q : Parse G Y) (k j : ℕ) :=
    ((q.depthSpans short k j).filter fun z => decide (T<z.width)).length
  have aux {Y : N} (q : Parse G Y) (j : ℕ) :
      q.yield.length ≤ (1+2*(∑ k ∈ Finset.range q.height, count q k j))*T := by
    induction q generalizing j with
    | leaf =>
      change 1 ≤ _
      refine hT.trans ?_
      exact Nat.le_mul_of_pos_left _ (by omega)
    | unit h q ih =>
      simp only [yield,height,Finset.sum_range_succ',count,depthSpans]
      exact (ih j).trans (Nat.mul_le_mul_right _ (by dsimp only [count]; omega))
    | fork h q r ihq ihr =>
      let f (k : ℕ) := count q k j
      let g (k : ℕ) := count r k (j+q.yield.length)
      let n := max q.height r.height
      rw [height,Finset.sum_range_succ']
      have he : (∑ k ∈ Finset.range n, count (Parse.fork h q r) (k+1) j) =
          (∑ k ∈ Finset.range n, f k)+(∑ k ∈ Finset.range n, g k) := by
        simp only [depthSpans,List.filter_append,List.length_append,count,f,g,Finset.sum_add_distrib]
      rw [he]
      by_cases hsmall : (Parse.fork h q r).yield.length≤T
      · exact hsmall.trans (Nat.le_mul_of_pos_left _ (by omega))
      · have hroot : count (Parse.fork h q r) 0 j=1 := by
          simp [count,depthSpans,Located.width,Nat.lt_of_not_ge hsmall]
        rw [hroot]
        have hf : (∑ k ∈ Finset.range q.height, f k) ≤ ∑ k ∈ Finset.range n, f k :=
          Finset.sum_le_sum_of_subset (fun _ hx => Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le (Nat.le_max_left ..)))
        have hg : (∑ k ∈ Finset.range r.height, g k) ≤ ∑ k ∈ Finset.range n, g k :=
          Finset.sum_le_sum_of_subset (fun _ hx => Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le (Nat.le_max_right ..)))
        have hq := (ihq j).trans (Nat.mul_le_mul_right T (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hf) 1))
        have hr := (ihr (j+q.yield.length)).trans
          (Nat.mul_le_mul_right T (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hg) 1))
        simp only [yield,List.length_append]
        refine (Nat.add_le_add hq hr).trans ?_
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  have hn : (∑ k ∈ Finset.range p.height, count p k off) ≤ p.height*W := by
    simpa only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.range p.height) (fun (i : ℕ) _ => hwidth i))
  refine (aux p off).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left 2 hn).trans_eq (by ac_rfl)) 1

end Parse
end P11.FixedTyping.BinaryCFG
