import P10.ThreeOverall
import P10.ThreeCorpus.AllRankBuckets
import P10.ThreeCorpus.AllQuotients

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace P10.ThreeLower

def upperBucketCodes : List Nat := capCodes ++ strictCodes ++ layerCodes ++ quotientCodes

-- The stable least-significant-bit passes reduce in the kernel.
def bitPass (k : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun n => !n.testBit k) ++ xs.filter (fun n => n.testBit k)

theorem bitPass_perm (k : Nat) (xs : List Nat) : (bitPass k xs).Perm xs := by
  unfold bitPass
  simpa using (List.filter_append_perm (fun n : Nat => !n.testBit k) xs)

def radixPasses : Nat → List Nat → List Nat
  | 0, xs => xs
  | k+1, xs => bitPass k (radixPasses k xs)

theorem radixPasses_perm (k : Nat) (xs : List Nat) : (radixPasses k xs).Perm xs := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (bitPass_perm k _).trans ih

theorem upperBucketCodes_sorted_eq : radixPasses 15 upperBucketCodes = centralCodes := by
  decide +kernel

theorem upperBucketCodes_partition : upperBucketCodes.Nodup ∧
    upperBucketCodes.Perm centralCodes := by
  have hp := radixPasses_perm 15 upperBucketCodes
  rw [upperBucketCodes_sorted_eq] at hp
  exact ⟨hp.nodup_iff.mp (centralCodes_sorted.imp (fun h => Nat.ne_of_lt h)),hp.symm⟩

theorem upperBucketCode_counts :
    capCodes.length=837 ∧ strictCodes.length=12 ∧ layerCodes.length=12 ∧ quotientCodes.length=216 :=
  ⟨capCatalog_counts.1,rankBucket_counts.1,rankBucket_counts.2,quotientCatalog_count.1⟩

def QuotientBucket (m : A → A → A) : Prop :=
  let a := namedBinaryObserver m
  ∃ e : ObserverCongruence a, ∃ b : Algebra (semigroupSignature A) B2,
    BooleanAffine b ∧ (∃ E : ObserverEmbedding e.quotAlg b, Function.Surjective E.fn) ∧
    CongruenceCancellationBound e 2 ∧ ¬ CongruenceCancellationBound e 1

theorem upperBucket_witnesses (n : Nat) (hn : n ∈ centralCodes) :
    let a := namedBinaryObserver (table n)
    (n ∈ capCodes ∧ CancellationBound a 3) ∨
    (n ∈ strictCodes ∧ ∃ ρ : A → Nat, (∀ p, ρ p≤2) ∧ CostRanking a ρ) ∨
    (n ∈ layerCodes ∧ ∃ ρ : A → Nat, (∀ p, ρ p≤2) ∧ RankAdmissible a ρ ∧
      ∀ k, LayerCancellationBound a ρ k 4) ∨
    (n ∈ quotientCodes ∧ QuotientBucket (table n)) := by
  have hc : n ∈ upperBucketCodes := upperBucketCodes_partition.2.mem_iff.mpr hn
  simp only [upperBucketCodes,List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  · exact Or.inl ⟨h,(capCatalog_verified.2 _ h).2⟩
  · exact Or.inr (Or.inl ⟨h,strictBucket_sound _ h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,layeredBucket_sound _ h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h,quotientCatalog_sound _ h⟩))

end P10.ThreeLower
