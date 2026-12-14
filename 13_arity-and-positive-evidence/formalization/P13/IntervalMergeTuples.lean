import P13.IntervalMergeRows
import P13.TupleContext

/-! Interval projection on actual positive tuples, conserving the
ordinary total yield length, including the fan-out-one start tuple. -/
namespace P13.IntervalMerge
open P11.FixedTyping
variable {A : Type*} {d : ℕ}

def widthOf (b : Cuts d) := widths (List.ofFn b)
def fanOf (b : Cuts d) := (widthOf b).length

theorem widthOf_sum (b : Cuts d) (hd : 0<d) : (widthOf b).sum=d := by
  rw [widthOf,widths_sum,List.length_ofFn]
  omega

theorem widthOf_pos (b : Cuts d) : ∀ n∈widthOf b,0<n := widths_pos _

theorem fanOf_pos (b : Cuts d) : 0<fanOf b :=
  List.length_pos_iff.mpr (widths_nonempty _)

theorem fanOf_le (b : Cuts d) (hd : 0<d) : fanOf b≤d := by
  have hh (xs : List ℕ) (h : ∀ n∈xs,0<n) : xs.length≤xs.sum := by
    induction xs with
    | nil => rfl
    | cons n xs ih =>
      have hN := h n List.mem_cons_self
      have hX := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      change xs.length+1≤n+xs.sum
      omega
  exact (hh _ (widthOf_pos b)).trans_eq (widthOf_sum b hd)

def tupleList (x : Tuple A d) := List.ofFn x

def chunks (b : Cuts d) (x : Tuple A d) := project (widthOf b) (tupleList x)

theorem chunks_length (b : Cuts d) (x : Tuple A d) : (chunks b x).length=fanOf b :=
  project_length ..

theorem chunks_flatten (b : Cuts d) (hd : 0<d) (x : Tuple A d) :
    (chunks b x).flatten=tupleList x :=
  project_flatten _ _ ((widthOf_sum b hd).trans (by simp [tupleList]))

theorem chunks_nonempty (b : Cuts d) (hd : 0<d) (x : Tuple A d) :
    ∀ z∈chunks b x,z≠[] :=
  project_nonempty_blocks _ _ ((widthOf_sum b hd).trans (by simp [tupleList])) (widthOf_pos b)

def wordProd (w : List (PosWord A)) : Word A := (w.map Subtype.val).prod

theorem wordProd_length (w : List (PosWord A)) :
    (wordProd w).length=(w.map (fun p => p.val.length)).sum := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    change (p.val*wordProd ps).length=p.val.length+(ps.map (fun p => p.val.length)).sum
    rw [FreeMonoid.length_mul,ih]

theorem wordProd_ne_one {w : List (PosWord A)} (hw : w≠[]) : wordProd w≠1 := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons p ps =>
    intro hh
    have h := congrArg FreeMonoid.length hh
    rw [wordProd_length,FreeMonoid.length_one,List.map_cons,List.sum_cons] at h
    exact p.property (FreeMonoid.length_eq_zero.mp (by omega))

def mergeTuple (b : Cuts d) (hd : 0<d) (x : Tuple A d) : Tuple A (fanOf b) := fun i =>
  let hI : i.val<(chunks b x).length := (chunks_length b x).symm ▸ i.isLt
  ⟨wordProd ((chunks b x)[i.val]'hI),wordProd_ne_one
    (chunks_nonempty b hd x _ (List.getElem_mem _))⟩

theorem mergeTuple_words (b : Cuts d) (hd : 0<d) (x : Tuple A d) :
    List.ofFn (fun i => (mergeTuple b hd x i).val)=(chunks b x).map wordProd := by
  apply List.ext_getElem
  · simp [chunks_length]
  · intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_map]
    rfl

theorem mergeTuple_totalLength (b : Cuts d) (hd : 0<d) (x : Tuple A d) :
    TupleContext.totalLength (mergeTuple b hd x)=TupleContext.totalLength x := by
  have eqLen (p : List (List (PosWord A))) :
      (p.map (fun v => (wordProd v).length)).sum=(p.flatten.map (fun v => v.val.length)).sum := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.map_append,List.sum_append]
      rw [wordProd_length,ih]
  have h := congrArg (fun ws : List (Word A) => (ws.map FreeMonoid.length).sum) (mergeTuple_words b hd x)
  simp only [List.map_ofFn,List.map_map,Function.comp_def] at h
  unfold TupleContext.totalLength
  rw [h,eqLen,chunks_flatten b hd x,tupleList,List.map_ofFn]
  rfl

theorem singleton_width (b : Cuts 1) : widthOf b=[1] := by
  have hh : List.ofFn b=[] := List.length_eq_zero_iff.mp (by rw [List.length_ofFn])
  simp [widthOf,hh,widths]

theorem singleton_merge (b : Cuts 1) (x : Tuple A 1) :
    List.ofFn (fun i => (mergeTuple b (by decide) x i).val)=[(x 0).val] := by
  rw [mergeTuple_words,chunks,singleton_width]
  have h : tupleList x=[x 0] := by
    apply List.ext_getElem <;> simp [tupleList]
  rw [h]
  simp [project,wordProd]

end P13.IntervalMerge
