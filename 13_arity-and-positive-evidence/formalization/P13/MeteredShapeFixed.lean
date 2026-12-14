import P13.MeteredShapeRecognizer
import P13.MeteredBoundedLists

/-! A fully executable precompilation of the fixed collector control.
Its cost is allowed to depend on the alphabet and block parameters,
but the repeated query budget is polynomial in the varying length. -/
namespace P13.Collect.ShapeRecognizer

open P11.FixedTyping P11.WordWork P13.MeteredDependent
open P13.Collect.BoundedWordEnumeration.Metered

variable {A : Type*} [DecidableEq A]

def shorts (alphabet : List A) (c : ℕ) : Work (List (ShortWord A c)) :=
  let rows := P13.MeteredBoundedLists.lists alphabet c
  let xs := rows.value.attach.map (fun p : {p // p∈rows.value} =>
    (⟨FreeMonoid.ofList p.val,(P13.MeteredBoundedLists.lists_mem alphabet c p.val).mp p.property |>.1⟩ :
      ShortWord A c))
  ⟨xs,rows.steps+2*rows.value.length+1⟩

omit [DecidableEq A] in
theorem shorts_full (alphabet : List A) (ha : ∀ a,a∈alphabet) (c : ℕ) (x : ShortWord A c) :
    x∈(shorts alphabet c).value := by
  let rows := (P13.MeteredBoundedLists.lists alphabet c).value
  have hm : x.val.toList∈rows := (P13.MeteredBoundedLists.lists_mem alphabet c _).mpr
    ⟨x.property,fun a _ => ha a⟩
  refine List.mem_map.mpr ⟨⟨x.val.toList,hm⟩,List.mem_attach _ _,?_⟩
  exact Subtype.ext (FreeMonoid.ofList_toList _)

def frames (ss : List (ShortWord A c)) : Work (List (Frame A c)) :=
  let ts := tupleList (fun _ : Fin 3 => ss)
  ⟨ts.value.map (fun p => (p 0,p 1,p 2)),ts.steps+2*ts.value.length+1⟩

omit [DecidableEq A] in
theorem frames_full {c : ℕ} (ss : List (ShortWord A c)) (h : ∀ x,x∈ss) (y : Frame A c) :
    y∈(frames ss).value := by
  let z : Fin 3→ShortWord A c := fun i => if i=0 then y.1 else if i=1 then y.2.1 else y.2.2
  refine List.mem_map.mpr ⟨z,(tupleList_mem _ z).mpr (fun i => h (z i)),?_⟩
  simp [z]

def skeletons (alphabet : List A) (c k : ℕ) : Work (List (Skeleton A c k)) :=
  let ss := shorts alphabet c
  let fs := frames ss.value
  let qs := tupleList (fun _ : Fin k => fs.value)
  let out := P11.WordWork.flatMap (fun q => P11.WordWork.map (fun z => Work.ret (q,z)) ss.value) qs.value
  ⟨out.value,ss.steps+fs.steps+qs.steps+out.steps+3⟩

omit [DecidableEq A] in
theorem skeletons_full (alphabet : List A) (ha : ∀ a,a∈alphabet) (c k : ℕ) (g : Skeleton A c k) :
    g∈(skeletons alphabet c k).value := by
  unfold skeletons
  simp only [flatMap_value,map_value,Work.ret,List.mem_flatMap,List.mem_map,tupleList_mem]
  exact ⟨g.1,fun i => frames_full _ (shorts_full alphabet ha c) (g.1 i),
    g.2,shorts_full alphabet ha c g.2,rfl⟩

def fixedRecognize (alphabet : List A) (c k : ℕ) (w : Word A) : Work Bool :=
  (skeletons alphabet c k).thenDo (fun roster => recognizeShape roster w)

theorem fixedRecognize_exact (alphabet : List A) (ha : ∀ a,a∈alphabet) (c k : ℕ) (w : Word A) :
    (fixedRecognize alphabet c k w).value=true ↔ OnePowerShape c k w :=
  recognizeShape_exact _ (skeletons_full alphabet ha c k) w

theorem shapeBudget_mono (c k m : ℕ) {n l : ℕ} (h : n≤l) :
    shapeBudget c k m n≤shapeBudget c k m l := by
  unfold shapeBudget P13.MeteredDependent.debit skeletonCharge frameCharge frameSpan
  gcongr

theorem fixedRecognize_steps (alphabet : List A) (c k : ℕ) (w : Word A) (l : ℕ) (h : w.length≤l) :
    (fixedRecognize alphabet c k w).steps≤(skeletons alphabet c k).steps+
      shapeBudget c k (skeletons alphabet c k).value.length l+1 :=
  Nat.add_le_add_right (Nat.add_le_add_left ((recognizeShape_steps _ _).trans (shapeBudget_mono _ _ _ h)) _) 1

def shapeBlocks (alphabet : List A) (c k : ℕ) : List (Word A) :=
  (List.replicate (3*k+1) ((shorts alphabet c).value.map Subtype.val)).flatten

omit [DecidableEq A] in
private theorem product_fits {bs : List (Word A)} (n : ℕ)
    (ps : List (P13.Scan.Piece A)) (hn : ps.length≤n) (hp : ∀ p∈ps,p.1∈bs) :
    Fits (List.replicate n bs).flatten (P13.Scan.product ps) := by
  induction n generalizing ps with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)]
    exact Fits.nil
  | succ n ih =>
    cases ps with
    | nil => exact Fits.empty _
    | cons p ps =>
      have h := ih ps (Nat.le_of_succ_le_succ hn) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      exact (fits_one (hp p List.mem_cons_self) p.2).append h

omit [DecidableEq A] in
theorem shapeBlocks_cover (alphabet : List A) (ha : ∀ a,a∈alphabet) {c k : ℕ} {w : Word A}
    (hw : OnePowerShape c k w) : Fits (shapeBlocks alphabet c k) w := by
  obtain ⟨ps,hL,hC,rfl⟩ := one_power_bounded hw
  apply product_fits (3*k+1) ps hL
  intro p hp
  exact List.mem_map.mpr ⟨⟨p.1,hC p hp⟩,shorts_full alphabet ha c _,rfl⟩

end P13.Collect.ShapeRecognizer
