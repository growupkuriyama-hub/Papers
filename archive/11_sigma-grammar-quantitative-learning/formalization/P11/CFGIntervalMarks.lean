import P11.BinaryCFG

/-! An actual positive binary parse contains a subtree carrying a
balanced number of marked terminal positions. Marks are on absolute
word coordinates, not on labels or on an abstract binary tree. -/

namespace P11.FixedTyping.BinaryCFG.Parse

variable {N A : Type*} {G : BinaryCFG N A}

/-- Count marked leaf positions, with the base taken in the root word. -/
def markedCount (mark : ℕ → Bool) : {X : N} → Parse G X → ℕ → ℕ
  | _, .leaf _, base => if mark base then 1 else 0
  | _, .unit _ p, base => markedCount mark p base
  | _, .fork _ p q, base =>
      markedCount mark p base + markedCount mark q (base+p.yield.length)

/-- The recursive count is exactly the count on the half-open
interval occupied by the word of this parse. -/
theorem markedCount_eq_countP {X : N} (p : Parse G X)
    (mark : ℕ → Bool) (base : ℕ) :
    p.markedCount mark base = (List.range' base p.yield.length).countP mark := by
  induction p generalizing base with
  | leaf h => simp [markedCount, yield, List.range'_succ, List.countP_cons]
  | unit h p ih => exact ih base
  | fork h p q ihp ihq =>
    rw [markedCount, yield, List.length_append, ← List.range'_append, List.countP_append]
    simp only [Nat.one_mul, ihp, ihq]

/-- Record an actual replaceable subderivation with between t and 2t
marked leaves. This permits unit rules and is independent of the
positions of the marked codewords. -/
theorem balanced_marked_subtree {X : N} (p : Parse G X)
    (mark : ℕ → Bool) {t : ℕ} (ht : 0<t) (base : ℕ)
    (hmarks : t ≤ p.markedCount mark base) :
    ∃ (Y : N) (q : Parse G Y) (c : ParseContext G Y X),
      c.plug q = p ∧
      t ≤ q.markedCount mark (base+c.prefixWord.length) ∧
      q.markedCount mark (base+c.prefixWord.length) ≤ 2*t := by
  have root {Y : N} (p : Parse G Y) (base : ℕ)
      (h₁ : t ≤ p.markedCount mark base) (h₂ : p.markedCount mark base ≤ 2*t) :
      ∃ (Z : N) (q : Parse G Z) (c : ParseContext G Z Y),
        c.plug q = p ∧
        t ≤ q.markedCount mark (base+c.prefixWord.length) ∧
        q.markedCount mark (base+c.prefixWord.length) ≤ 2*t :=
    ⟨Y,p,.hole,rfl,by simpa [ParseContext.prefixWord] using h₁,
      by simpa [ParseContext.prefixWord] using h₂⟩
  induction p generalizing base with
  | leaf h =>
    refine root (.leaf h) base hmarks ?_
    simp only [markedCount]
    split <;> omega
  | unit h p ih =>
    have hcount : t ≤ p.markedCount mark base := hmarks
    obtain ⟨Z,q,c,hc,hlo,hhi⟩ := ih base hcount
    exact ⟨Z,q,.unit h c,by simp only [ParseContext.plug,hc],hlo,hhi⟩
  | fork h p q ihp ihq =>
    by_cases hb : (.fork h p q : Parse G _).markedCount mark base ≤ 2*t
    · exact root (.fork h p q) base hmarks hb
    · simp only [markedCount] at hb
      by_cases hl : t ≤ p.markedCount mark base
      · obtain ⟨Z,w,c,hc,hlo,hhi⟩ := ihp base hl
        exact ⟨Z,w,.left h c q,by simp only [ParseContext.plug,hc],hlo,hhi⟩
      · have hr : t ≤ q.markedCount mark (base+p.yield.length) := by omega
        obtain ⟨Z,w,c,hc,hlo,hhi⟩ := ihq (base+p.yield.length) hr
        exact ⟨Z,w,.right h p c,by simp only [ParseContext.plug,hc],
          by simpa only [ParseContext.prefixWord,List.length_append,Nat.add_assoc] using hlo,
          by simpa only [ParseContext.prefixWord,List.length_append,Nat.add_assoc] using hhi⟩

end P11.FixedTyping.BinaryCFG.Parse
