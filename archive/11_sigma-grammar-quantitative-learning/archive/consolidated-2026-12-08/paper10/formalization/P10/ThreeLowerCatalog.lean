import P10.ThreeLower

namespace P10.ThreeLower

def HasAbsolute (m : A → A → A) : Prop :=
  ∃ (d : TwoContext (semigroupSignature A)) (R : A → Prop),
    RelativeConjunction (d.eval (namedBinaryObserver m)) (fun _ => True) R

theorem accepts_absolute {r : Nat} (h : accepts r = true) (hP : supportCode r = 7) :
    HasAbsolute (table (tableCode r)) := by
  let m := table (tableCode r)
  let l := decodeProgram 5 (leftCode r)
  let ri := decodeProgram 5 (rightCode r)
  let out := decodeProgram 5 (outCode r)
  simp only [accepts,Bool.and_eq_true] at h
  have hrel := fastConjunction_sound (conjugatedBinary m l ri out) _ _ h.2
  have hmask : (fun x => x ∈ mask (supportCode r)) = (fun _ => True) := by
    rw [hP]
    have he : mask 7 = (Finset.univ : Finset A) := by decide
    simp [he]
  rw [hmask] at hrel
  refine ⟨conjunctionProgram l ri out,(fun x => x ∈ mask (rareCode r)),?_⟩
  have he := funext fun x => funext fun y => conjunctionProgram_eval m l ri out x y
  exact he.symm ▸ hrel

theorem Batch.accepts_of_mem (b : Batch) {r : Nat} (h : r ∈ b.rows) : accepts r = true := by
  have hc := b.checked
  simp only [certifiedBatch,Bool.and_eq_true] at hc
  have hh := (List.all_eq_true.mp hc.1.1.2) r h
  simp only [Bool.and_eq_true] at hh
  exact hh.1.1

def catalogCodes (l : List Batch) : List Nat :=
  l.flatMap (fun b => b.rows.map tableCode)

theorem catalogCodes_sorted (l : List Batch) (h : l.Pairwise (fun a b => a.hi ≤ b.lo)) :
    (catalogCodes l).Pairwise (· < ·) := by
  induction h with
  | nil => simp [catalogCodes]
  | @cons a l h1 _ ih =>
    simp only [catalogCodes,List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨a.sorted, ih, ?_⟩
    intro x hx y hy
    obtain ⟨xr,hxr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨yr,hyr,rfl⟩ := List.mem_map.mp hy
    exact ((a.sound xr hxr).2.2.1.trans_le (h1 b hb)).trans_le (b.sound yr hyr).2.1

theorem catalogCodes_nodup (l : List Batch) (h : l.Pairwise (fun a b => a.hi ≤ b.lo)) :
    (catalogCodes l).Nodup := (catalogCodes_sorted l h).imp (fun h => Nat.ne_of_lt h)

theorem catalogCodes_sound (l : List Batch) (code : Nat) (h : code ∈ catalogCodes l) :
    HasConjunctiveContext (namedBinaryObserver (table code)) := by
  obtain ⟨b,_,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  exact (b.sound r hr).1

theorem Batch.total (b : Batch) : b.rows.length = b.absolute+b.relative := by
  have he := b.rows.length_eq_length_filter_add (fun r => decide (supportCode r=7))
  have hc : (fun r => !decide (supportCode r=7)) = (fun r => decide (supportCode r≠7)) := by
    funext r
    simp
  rw [hc,b.counts.1,b.counts.2] at he
  exact he

theorem catalogCodes_total (l : List Batch) :
    (catalogCodes l).length = (l.map Batch.absolute).sum+(l.map Batch.relative).sum := by
  induction l with
  | nil => simp [catalogCodes]
  | cons b l ih =>
    rw [show catalogCodes (b::l) = b.rows.map tableCode ++ catalogCodes l from rfl]
    simp only [List.length_append,List.length_map,List.map_cons,List.sum_cons,ih,b.total]
    omega

end P10.ThreeLower
