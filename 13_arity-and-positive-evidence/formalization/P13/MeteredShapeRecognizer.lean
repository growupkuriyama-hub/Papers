import P13.MeteredBoundedInventory
import P13.CollectSharpRegular

/-! An exact polynomial recognizer for the collector's regular
codomain with a fixed list of skeletons. This avoids a hidden
complexity assumption on derivatives of a regular expression. -/
namespace P13.Collect.ShapeRecognizer

open P11.FixedTyping P11.WordWork P13.MeteredDependent
open P13.Collect.BoundedWordEnumeration.Metered
open P13.MCFG.TupleLearning.Candidates
variable {A : Type*} [DecidableEq A]

local instance shapeWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [DecidableEq A] in
private theorem length_mem_prod (xs : List (Word A)) (x : Word A) (h : x∈xs) :
    x.length≤xs.prod.length := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.prod_cons,FreeMonoid.length_mul]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right ..
    · exact (ih h).trans (Nat.le_add_left ..)

omit [DecidableEq A] in
private theorem exponent_bound {c k : ℕ} (f : Skeleton A c k) (e : Fin k→ℕ)
    (i : Fin k) (h : (f.1 i).2.1.val≠1) : e i≤(spell f e).length := by
  let xs := List.ofFn fun j => (f.1 j).spell (e j)
  have hL := length_mem_prod xs _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hp : 1≤(f.1 i).2.1.val.length :=
    Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr h)
  have hL' : (f.1 i).2.1.val.length*e i≤((f.1 i).spell (e i)).length := by
    rw [Frame.spell,FreeMonoid.length_mul,FreeMonoid.length_mul,P11.FixedTyping.LowerCodeWords.len_pow]
    omega
  change e i≤(xs.prod*f.2.val).length
  rw [FreeMonoid.length_mul]
  exact ((Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hp)).trans
    (hL'.trans (hL.trans (Nat.le_add_right ..)))

theorem shape_exponents {c k : ℕ} (w : Word A) :
    OnePowerShape c k w ↔ ∃ (g : Skeleton A c k) (powers : Fin k→Fin (w.length+1)),
      spell g (fun i => (powers i).val)=w := by
  constructor
  · rintro ⟨g,e,rfl⟩
    let powers (i : Fin k) : Fin ((spell g e).length+1) :=
      if he : (g.1 i).2.1.val=1 then ⟨0,Nat.succ_pos _⟩
      else ⟨e i,Nat.lt_succ_of_le (exponent_bound g e i he)⟩
    refine ⟨g,powers,?_⟩
    have hv (i : Fin k) : (g.1 i).spell (powers i).val=(g.1 i).spell (e i) := by
      by_cases h : (g.1 i).2.1.val=1 <;> simp [Frame.spell,powers,h]
    unfold spell
    simp only [hv]
  · rintro ⟨g,e,he⟩
    exact ⟨g,fun i => (e i).val,he⟩

def frameWork {c : ℕ} (f : Frame A c) (e : ℕ) : Work (Word A) :=
  let u := power f.2.1.val e
  ⟨f.1.val*u.value*f.2.2.val,u.steps+2*f.1.val.length+u.value.length+3⟩

omit [DecidableEq A] in
theorem frameWork_exact {c : ℕ} (f : Frame A c) (e : ℕ) :
    (frameWork f e).value=f.spell e := by
  simp only [frameWork,power_exact,Frame.spell]

def frameSpan (c n : ℕ) := (n+2)*c
def frameCharge (c n : ℕ) := 5+n*(n*c+2)+frameSpan c n

omit [DecidableEq A] in
theorem frameWork_bound {c : ℕ} (f : Frame A c) (e n : ℕ) (hn : e≤n) :
    (frameWork f e).steps≤frameCharge c n ∧ (frameWork f e).value.length≤frameSpan c n := by
  have h : (power f.2.1.val e).value.length≤n*c := by
    rw [power_exact,P11.FixedTyping.LowerCodeWords.len_pow]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul f.2.1.property hn
  have hS := (power_charge f.2.1.val e n hn).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.add_le_add_right
      (Nat.mul_le_mul_left n f.2.1.property) 2)) 1)
  have hp := f.1.property
  have hq := f.2.2.property
  unfold frameCharge frameSpan frameWork
  dsimp only
  simp only [FreeMonoid.length_mul,Nat.add_mul]
  exact ⟨by omega,by omega⟩

def spellFrames {c : ℕ} : List (Frame A c×ℕ)→Work (Word A)
  | [] => ⟨1,1⟩
  | (f,e)::xs =>
    let w := frameWork f e
    let r := spellFrames xs
    ⟨w.value*r.value,w.steps+r.steps+w.value.length+2⟩

omit [DecidableEq A] in
theorem spellFrames_exact {c : ℕ} (fs : List (Frame A c×ℕ)) :
    (spellFrames fs).value=(fs.map (fun p => p.1.spell p.2)).prod := by
  induction fs with
  | nil => rfl
  | cons p fs ih => rcases p with ⟨f,e⟩; simp only [spellFrames,frameWork_exact,List.map_cons,List.prod_cons,ih]

omit [DecidableEq A] in
theorem spellFrames_bound {c : ℕ} (fs : List (Frame A c×ℕ)) (n : ℕ)
    (h : ∀ p∈fs,p.2≤n) :
    (spellFrames fs).steps≤1+fs.length*(frameCharge c n+frameSpan c n+2) ∧
      (spellFrames fs).value.length≤fs.length*frameSpan c n := by
  induction fs with
  | nil => simp [spellFrames]
  | cons p ps ih =>
    rcases p with ⟨f,e⟩
    obtain ⟨hS,hL⟩ := frameWork_bound f e n (h _ List.mem_cons_self)
    obtain ⟨ht,hl⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [spellFrames,List.length_cons,Nat.add_mul,Nat.one_mul,FreeMonoid.length_mul]
    exact ⟨by omega,by omega⟩

def spellSkeleton {c k : ℕ} (g : Skeleton A c k) (e : Fin k→ℕ) : Work (Word A) :=
  let q := spellFrames (List.ofFn (fun i => (g.1 i,e i)))
  ⟨q.value*g.2.val,q.steps+q.value.length+k+2⟩

omit [DecidableEq A] in
theorem spellSkeleton_exact {c k : ℕ} (g : Skeleton A c k) (e : Fin k→ℕ) :
    (spellSkeleton g e).value=spell g e := by
  simp only [spellSkeleton,spellFrames_exact,List.map_ofFn,Function.comp_def,spell]

def skeletonCharge (c k n : ℕ) := 3+k*(frameCharge c n+2*frameSpan c n+3)

omit [DecidableEq A] in
theorem spellSkeleton_steps {c k : ℕ} (g : Skeleton A c k) (e : Fin k→ℕ) (n : ℕ) (h : ∀ i,e i≤n) :
    (spellSkeleton g e).steps≤skeletonCharge c k n := by
  have hb := spellFrames_bound (List.ofFn (fun i => (g.1 i,e i))) n (by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact h i)
  rw [List.length_ofFn] at hb
  unfold spellSkeleton skeletonCharge
  dsimp only
  obtain ⟨hS,hL⟩ := hb
  have hA : k*(frameCharge c n+2*frameSpan c n+3)=k*(frameCharge c n+frameSpan c n+2)+k*frameSpan c n+k := by ring
  omega

def recognizeShape {c k : ℕ} (gs : List (Skeleton A c k)) (w : Word A) : Work Bool :=
  let es := tupleList (fun _ : Fin k => List.finRange (w.length+1))
  let chk := any (fun g => any (fun e => (spellSkeleton g (fun i => (e i).val)).thenDo (wordCmp w)) es.value) gs
  ⟨chk.value,es.steps+chk.steps+w.length+2⟩

theorem recognizeShape_exact {c k : ℕ} (gs : List (Skeleton A c k)) (h : ∀ g,g∈gs) (w : Word A) :
    (recognizeShape gs w).value=true ↔ OnePowerShape c k w := by
  rw [shape_exponents]
  simp only [recognizeShape,any_spec,Work.thenDo,wordCmp_exact,spellSkeleton_exact,
    tupleList_mem,List.mem_finRange,forall_true_iff,true_and,h]
  constructor <;> rintro ⟨g,e,he⟩ <;> exact ⟨g,e,he.symm⟩

def shapeBudget (c k m n : ℕ) :=
  P13.MeteredDependent.debit (n+1) k+1+m*(2+(n+1)^k*(skeletonCharge c k n+n+3))+n+2

theorem recognizeShape_steps {c k : ℕ} (gs : List (Skeleton A c k)) (w : Word A) :
    (recognizeShape gs w).steps≤shapeBudget c k gs.length w.length := by
  let n := w.length
  let es := tupleList (fun _ : Fin k => List.finRange (n+1))
  let run := fun (g : Skeleton A c k) (e : Fin k→Fin (n+1)) =>
    (spellSkeleton g (fun i => (e i).val)).thenDo (wordCmp w)
  have hS : es.steps≤P13.MeteredDependent.debit (n+1) k := tupleList_steps _ _ (fun _ => by simp)
  have hL : es.value.length≤(n+1)^k := tupleList_len_le _ _ (fun _ => by simp)
  have hc (g : Skeleton A c k) (e : Fin k→Fin (n+1)) :
      (run g e).steps≤skeletonCharge c k n+n+2 := by
    have hK := spellSkeleton_steps g (fun i => (e i).val) n (fun i => Nat.le_of_lt_succ (e i).isLt)
    have hQ := eqWord_steps w.toList (spellSkeleton g (fun i => (e i).val)).value.toList
    change (wordCmp w (spellSkeleton g (fun i => (e i).val)).value).steps≤n+1 at hQ
    change _+_+1≤_
    omega
  have hN (g : Skeleton A c k) :
      (any (run g) es.value).steps≤1+(n+1)^k*(skeletonCharge c k n+n+3) :=
    (any_steps (run g) es.value _ (fun _ _ => hc _ _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _)
  have hh := any_steps (fun g => any (run g) es.value) gs _ (fun g _ => hN g)
  change es.steps+(any (fun g => any (run g) es.value) gs).steps+n+2≤_
  unfold shapeBudget
  have hAdd : 1+(n+1)^k*(skeletonCharge c k n+n+3)+1=2+(n+1)^k*(skeletonCharge c k n+n+3) := by omega
  rw [hAdd] at hh
  change _≤P13.MeteredDependent.debit (n+1) k+1+gs.length*(2+(n+1)^k*(skeletonCharge c k n+n+3))+n+2
  omega

end P13.Collect.ShapeRecognizer
