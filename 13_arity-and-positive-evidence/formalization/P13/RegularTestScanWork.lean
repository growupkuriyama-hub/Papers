import P13.RegularTestLocalBranch

namespace P13.RegularTestGraph

variable {Q A : Type} (step : Q → A → Q)

/-- Count matching labels without constructing a filtered list. Charge four
indexed operations for a label (transition, component read, comparison,
counter update), in addition to the scan control and input-label read. -/
def countLabels (r : Q × Q) (target : Nat) (component : Q × Q → Nat) :
    List A → Nat × Nat
  | [] => (0, 1)
  | a :: as =>
    let next := countLabels r target component as
    (next.1 + (if component (pairStep step r a) = target then 1 else 0), next.2 + 6)

theorem countLabels_exact (r : Q × Q) (target : Nat) (component : Q × Q → Nat)
    (L : List A) :
    countLabels step r target component L =
      ((L.filter fun a => decide (component (pairStep step r a) = target)).length,
       1 + 6 * L.length) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [countLabels, ih, List.filter_cons, List.length_cons]
    split <;> simp_all <;> omega

/-- Metered final scan, with indexed, already-built marks and component
labels. It scans each candidate once and short circuits on success. -/
def scanWork (L : List A) (marked : Q × Q → Bool)
    (component : Q × Q → Nat) : List (Q × Q) → Bool × Nat
  | [] => (false, 1)
  | r :: rs =>
    if marked r then
      let hit := countLabels step r (component r) component L
      if 2 ≤ hit.1 then (true, hit.2 + 6)
      else
        let tail := scanWork L marked component rs
        (tail.1, tail.2 + hit.2 + 6)
    else
      let tail := scanWork L marked component rs
      (tail.1, tail.2 + 3)

theorem scanWork_exact (L : List A) (marked : Q × Q → Bool)
    (component : Q × Q → Nat) (S : List (Q × Q)) :
    (scanWork step L marked component S).1 = scan step S L marked component := by
  induction S with
  | nil => rfl
  | cons r rs ih =>
    simp only [scanWork, countLabels_exact, scan, List.any_cons]
    by_cases h : marked r = true
    · simp only [h, if_true, Bool.true_and, ih]
      split
      · rename_i hit
        simp [hit]
      · rename_i miss
        have hmiss : ¬ 2 ≤ (List.filter (fun a =>
          decide (component (pairStep step r a) = component r)) L).length := by omega
        simp [hmiss, scan]
    · have h' : marked r = false := Bool.eq_false_iff.mpr h
      simp [h', ih, scan]

theorem scanWork_bound (L : List A) (marked : Q × Q → Bool)
    (component : Q × Q → Nat) (S : List (Q × Q)) :
    (scanWork step L marked component S).2 ≤ 1 + S.length * (7 + 6 * L.length) := by
  induction S with
  | nil => simp [scanWork]
  | cons r rs ih =>
    rw [List.length_cons, Nat.succ_mul]
    simp only [scanWork, countLabels_exact]
    split
    · split <;> simp only [] <;> omega
    · omega

end P13.RegularTestGraph
