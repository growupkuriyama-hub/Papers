import P13.WordRuntime.MeteredWordQuery
import Mathlib.Tactic.Linarith

/-! A deliberately coarse polynomial for a complete membership
query. Candidate generation, literal checks, comparison of spelled
labels and the complete saturation schedule are all charged. -/
namespace P11.WordWork.Span

open P11.WordWork.Factors P11.FixedTyping

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]

omit [DecidableEq A] in
private theorem posBounds (w : List A) (B : ℕ) (hb : w.length+1≤B) :
    (posPairs w).value.length≤B^2 ∧ (posPairs w).steps≤9*B^2 ∧
    (posTriples w).value.length≤B^3 ∧ (posTriples w).steps≤20*B^3 := by
  let is := (pos w).value
  have hi : is.length≤B := by simpa [is,pos] using hb
  have h₀ : 1≤B := by omega
  have h₁ : B≤B^2 := by simpa using Nat.pow_le_pow_right h₀ (show 1≤2 by decide)
  have h₂ : B^2≤B^3 := Nat.pow_le_pow_right h₀ (by decide)
  obtain ⟨hcost,hlen⟩ := cross_bounds is is
  have hc := hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul hi (by omega : 3*is.length+2≤3*B+2)) _)
  have hl : (cross is is).value.length≤B^2 := hlen.trans (by rw [pow_two]; exact Nat.mul_le_mul hi hi)
  obtain ⟨Hc,Hl⟩ := cross_bounds is (cross is is).value
  have HC := Hc.trans (Nat.add_le_add_left (Nat.mul_le_mul hi
    (by omega : 3*(cross is is).value.length+2≤3*B^2+2)) _)
  have HL : (cross is (cross is is).value).value.length≤B^3 :=
    (Hl.trans (Nat.mul_le_mul hi hl)).trans_eq (by ring)
  have hc' : (pos w).steps≤B+1 := by simp only [pos]; omega
  have hP : (posPairs w).steps≤9*B^2 := by
    change (pos w).steps+(cross is is).steps+1≤_
    nlinarith only [hc,hc',h₀,h₁]
  have hT : (posTriples w).steps≤20*B^3 := by
    change (pos w).steps+((cross is is).steps+(cross is (cross is is).value).steps+1)+1≤_
    nlinarith only [hc,HC,hc',h₀,h₁,h₂]
  exact ⟨hl,hP,HL,hT⟩

private theorem terminalSteps (w : List A) (a : A) (i j : Boundary w) (B : ℕ) (hb : w.length+1≤B) :
    (terminalTest w a i j).steps≤6*B := by
  have hi := i.isLt
  have hj := j.isLt
  have hl : (slice w i j).length≤w.length :=
    by simp only [slice,List.length_take,List.length_drop]; omega
  have he := eqWord_steps (slice w i j) [a]
  simp only [terminalTest,sliced,Work.thenDo,both,eqAtom]
  omega

private theorem emitterBounds {C : Type*} (p : Work Bool) (r : Chart.Rule C) :
    (emit p r).steps≤p.steps+2 ∧ (emit p r).value.length≤1 := by
  cases h : p.value <;> simp [emit,Work.thenDo,Work.ret,h]

private theorem crossEmitBounds {α β C : Type*} (as : List α) (bs : List β)
    (emitRule : α×β → Work (List (Chart.Rule C))) (a b k : ℕ)
    (ha : as.length≤a) (hb : bs.length≤b)
    (h : ∀ x, (emitRule x).steps≤k ∧ (emitRule x).value.length≤1) :
    let R := (cross as bs).thenDo (flatMap emitRule)
    R.steps≤3+a*(3*b+2)+(a*b)*(k+2) ∧ R.value.length≤a*b := by
  let cs := cross as bs
  have hc : cs.steps≤1+a*(3*b+2) :=
    (cross_bounds as bs).1.trans (Nat.add_le_add_left
      (Nat.mul_le_mul ha (by omega : 3*bs.length+2≤3*b+2)) _)
  have hl : cs.value.length≤a*b :=
    (cross_bounds as bs).2.trans (Nat.mul_le_mul ha hb)
  obtain ⟨ht,hl'⟩ := flatMap_bounds emitRule cs.value k 1 (fun x _ => h x)
  have ht' := ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  change cs.steps+(flatMap emitRule cs.value).steps+1 ≤ _ ∧ _
  rw [show k+1+1=k+2 by omega] at ht'
  exact ⟨by omega,hl'.trans (by simpa using hl)⟩

theorem prepare_bounds (G : SpelledRules A) (w : List A) (B : ℕ) (hb : w.length+1≤B)
    (hn : G.names.length≤B^3) (hi : G.initial.length≤B)
    (he : G.empty.length≤B^3) (hl : G.letter.length≤B^3)
    (hu : G.unit.length≤B^6) (hp : G.pair.length≤B^4) :
    (pool G w).value.length≤B^5 ∧ (pool G w).steps≤18*B^5 ∧
    (combined G w).value.length≤4*B^9 ∧ (combined G w).steps≤150*B^10 ∧
    (finals G w).value.length≤B ∧ (finals G w).steps≤1+2*B := by
  have hB : 1≤B := by omega
  have leP {i j : ℕ} (h : i≤j) : B^i≤B^j := Nat.pow_le_pow_right hB h
  have h₀ {i : ℕ} : 1≤B^i := by simpa using Nat.pow_le_pow_left hB i
  obtain ⟨ij,ijc,ijk,ijkc⟩ := posBounds w B hb
  have hpos : (pos w).value.length≤B := by simpa [pos] using hb
  have hpoolL : (pool G w).value.length≤B^5 :=
    ((cross_bounds _ _).2.trans (Nat.mul_le_mul hn ij)).trans_eq (by ring)
  have hpoolC₀ := (cross_bounds G.names (posPairs w).value).1.trans
    (Nat.add_le_add_left (Nat.mul_le_mul hn (by omega : 3*(posPairs w).value.length+2≤3*B^2+2)) _)
  have hpoolC : (pool G w).steps≤18*B^5 := by
    unfold pool Work.thenDo at *
    nlinarith only [ijc,hpoolC₀,h₀ (i:=5),leP (show 2≤5 by decide),leP (show 3≤5 by decide)]
  have nulL : (cross G.empty (pos w).value).value.length≤B^4 :=
    ((cross_bounds _ _).2.trans (Nat.mul_le_mul he hpos)).trans_eq (by ring)
  have nulC := (cross_bounds G.empty (pos w).value).1.trans
    (Nat.add_le_add_left (Nat.mul_le_mul he (by omega : 3*(pos w).value.length+2≤3*B+2)) _)
  have hnullL : (nullRules G w).value.length≤B^4 := by
    simpa only [nullRules,Work.thenDo,map_value,List.length_map] using nulL
  have hnullC : (nullRules G w).steps≤14*B^4 := by
    unfold nullRules Work.thenDo
    have hh := (map_steps (fun p : List A × Boundary w => Work.ret ((p.1,p.2,p.2),([] : List (Cell w)))) (cross G.empty (pos w).value).value 1 (fun _ _ => Nat.le_refl 1)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ nulL) _)
    have hinit : (pos w).steps≤B+1 := by simpa [pos] using Nat.add_le_add_right hb 1
    have hweak : B≤B^4 := by simpa using leP (show 1≤4 by decide)
    nlinarith only [nulC,hh,hinit,hweak,h₀ (i:=4),leP (show 3≤4 by decide)]
  have ht := crossEmitBounds G.letter (posPairs w).value
    (fun p => emit (terminalTest w p.1.2 p.2.1 p.2.2) ((p.1.1,p.2.1,p.2.2),[]))
    (B^3) (B^2) (8*B) hl ij (fun p => by
      obtain ⟨h₁,h₂⟩ := emitterBounds (terminalTest w p.1.2 p.2.1 p.2.2)
        ((p.1.1,p.2.1,p.2.2),[])
      have h := terminalSteps w p.1.2 p.2.1 p.2.2 B hb
      exact ⟨h₁.trans (by omega),h₂⟩)
  have hu' := crossEmitBounds G.unit (posPairs w).value
    (fun p => emit ⟨decide (p.2.1≤p.2.2),1⟩ ((p.1.1,p.2.1,p.2.2),[(p.1.2,p.2.1,p.2.2)]))
    (B^6) (B^2) 3 hu ij (fun _ => emitterBounds _ _)
  have hp' := crossEmitBounds G.pair (posTriples w).value
    (fun p => emit ⟨decide (p.2.1≤p.2.2.1 ∧ p.2.2.1≤p.2.2.2),1⟩
      ((p.1.1,p.2.1,p.2.2.2),[(p.1.2.1,p.2.1,p.2.2.1),(p.1.2.2,p.2.2.1,p.2.2.2)]))
    (B^4) (B^3) 3 hp ijk (fun _ => emitterBounds _ _)
  obtain ⟨htc,htl⟩ := ht
  obtain ⟨huc,hul⟩ := hu'
  obtain ⟨hpc,hpl⟩ := hp'
  have htL : (termRules G w).value.length≤B^5 :=
    htl.trans_eq (by ring)
  have huL : (unitRules G w).value.length≤B^8 :=
    hul.trans_eq (by ring)
  have hpL : (forkRules G w).value.length≤B^7 :=
    hpl.trans_eq (by ring)
  have htC : (termRules G w).steps≤28*B^6 := by
    simp only [termRules,Work.thenDo] at htc ⊢
    nlinarith only [ijc,htc,h₀ (i:=6),leP (show 2≤6 by decide),leP (show 3≤6 by decide),
      leP (show 5≤6 by decide)]
  have huC : (unitRules G w).steps≤24*B^8 := by
    simp only [unitRules,Work.thenDo] at huc ⊢
    nlinarith only [ijc,huc,h₀ (i:=8),leP (show 2≤8 by decide),leP (show 6≤8 by decide)]
  have hpC : (forkRules G w).steps≤35*B^7 := by
    simp only [forkRules,Work.thenDo] at hpc ⊢
    nlinarith only [ijkc,hpc,h₀ (i:=7),leP (show 3≤7 by decide),leP (show 4≤7 by decide)]
  refine ⟨hpoolL,hpoolC,?_,?_,?_,?_⟩
  · simp only [combined,List.length_append]
    nlinarith only [hnullL,htL,huL,hpL,leP (show 4≤9 by decide),leP (show 5≤9 by decide),
      leP (show 8≤9 by decide),leP (show 7≤9 by decide)]
  · simp only [combined]
    nlinarith only [hnullC,htC,huC,hpC,hnullL,htL,huL,h₀ (i:=10),
      leP (show 4≤10 by decide),leP (show 5≤10 by decide),leP (show 6≤10 by decide),
      leP (show 7≤10 by decide),leP (show 8≤10 by decide)]
  · simpa only [finals,map_value,List.length_map] using hi
  · exact (map_steps _ G.initial 1 (fun _ _ => Nat.le_refl 1)).trans
      (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hi).trans_eq (by ring)) _)

end P11.WordWork.Span
