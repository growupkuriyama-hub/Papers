import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Interval partitions used in Lemma 2.2. A component cut is a bit;
the positive widths and the actual grouped list are recovered from
those bits. Every possible sequence of positive widths is covered. -/
namespace P13.IntervalMerge
variable {A : Type*}

abbrev Cuts (d : ℕ) := Fin (d-1) → Bool

theorem cuts_card (d : ℕ) : Fintype.card (Cuts d)=2^(d-1) := by
  simp [Cuts,Fintype.card_pi_const]

def extendFirst (n : ℕ) (xs : List ℕ) : List ℕ :=
  match xs with
  | [] => [n]
  | a::as => (a+n)::as

def widths : List Bool → List ℕ
  | [] => [1]
  | true::xs => 1::widths xs
  | false::xs => extendFirst 1 (widths xs)

theorem widths_nonempty (b : List Bool) : widths b≠[] := by
  cases b with
  | nil => decide
  | cons x xs =>
    cases x
    · unfold widths
      cases widths xs <;> simp [extendFirst]
    · exact List.cons_ne_nil _ _

theorem widths_pos (b : List Bool) : ∀ n∈widths b,0<n := by
  induction b with
  | nil => simp [widths]
  | cons b xs ih =>
    cases b
    · simp only [widths]
      cases he : widths xs with
      | nil => exact (widths_nonempty xs he).elim
      | cons x xs' =>
        intro n hn
        rcases List.mem_cons.mp hn with rfl|hh
        · exact Nat.succ_pos _
        · exact ih n (by rw [he]; exact List.mem_cons_of_mem _ hh)
    · intro n hn
      exact (List.mem_cons.mp hn).elim (fun h => h ▸ Nat.one_pos) (ih n)

theorem widths_sum (b : List Bool) : (widths b).sum=b.length+1 := by
  induction b with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · cases he : widths xs with
      | nil => exact (widths_nonempty xs he).elim
      | cons n ns =>
        simp only [widths,he,List.sum_cons,extendFirst,List.length_cons] at ih ⊢
        omega
    · simp only [widths,List.sum_cons,List.length_cons]
      omega

theorem extendFirst_add (u v : ℕ) (xs : List ℕ) :
    extendFirst u (extendFirst v xs)=extendFirst (v+u) xs := by
  cases xs <;> simp [extendFirst,Nat.add_assoc]

theorem widths_false_prefix (n : ℕ) (bs : List Bool) :
    widths (List.replicate n false++bs)=extendFirst n (widths bs) := by
  induction n with
  | zero =>
    cases he : widths bs with
    | nil => exact (widths_nonempty bs he).elim
    | cons x xs => simp [he,extendFirst]
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,widths,ih,extendFirst_add]

def bits : List ℕ → List Bool
  | [] => []
  | [n] => List.replicate (n-1) false
  | n::m::ns => List.replicate (n-1) false++true::bits (m::ns)

theorem decode_encode {ns : List ℕ} (hn : ns≠[]) (hp : ∀ n∈ns,0<n) :
    widths (bits ns)=ns := by
  induction ns with
  | nil => exact (hn rfl).elim
  | cons n ns ih =>
    have hN := hp n List.mem_cons_self
    cases ns with
    | nil =>
      change widths (List.replicate (n-1) false)=[n]
      rw [←List.append_nil (List.replicate (n-1) false),widths_false_prefix]
      have h : 1+(n-1)=n := by omega
      exact congrArg (fun z => [z]) h
    | cons m ms =>
      change widths (List.replicate (n-1) false++true::bits (m::ms))=n::m::ms
      rw [widths_false_prefix,widths,ih (List.cons_ne_nil _ _) (fun y hy => hp y (List.mem_cons_of_mem _ hy))]
      have h : 1+(n-1)=n := by omega
      exact congrArg (fun z => z::m::ms) h

theorem bits_length {ns : List ℕ} (hn : ns≠[]) (hp : ∀ n∈ns,0<n) :
    (bits ns).length=ns.sum-1 := by
  have he := congrArg List.sum (decode_encode hn hp)
  rw [widths_sum] at he
  omega

theorem exists_cuts (d : ℕ) {ns : List ℕ} (hn : ns≠[]) (hp : ∀ n∈ns,0<n)
    (hS : ns.sum=d) : ∃ b : Cuts d,widths (List.ofFn b)=ns := by
  let bs := bits ns
  have hL : bs.length=d-1 := (bits_length hn hp).trans (congrArg (·-1) hS)
  let b : Cuts d := fun j => bs[j.val]'(hL.symm ▸ j.isLt)
  refine ⟨b,?_⟩
  have he : List.ofFn b=bs := by
    apply List.ext_getElem (by rw [List.length_ofFn,hL])
    intro i hi hj
    simp [b]
  rw [he]
  exact decode_encode hn hp

def project (ns : List ℕ) (w : List A) : List (List A) :=
  match ns with
  | [] => []
  | n::ns => w.take n :: project ns (w.drop n)

theorem project_recovers (blocks : List (List A)) :
    project (blocks.map List.length) blocks.flatten=blocks := by
  induction blocks with
  | nil => rfl
  | cons x xs ih =>
    change (x++xs.flatten).take x.length::
      project (xs.map List.length) ((x++xs.flatten).drop x.length)=x::xs
    rw [List.take_append_of_le_length le_rfl,List.take_length,
      show (x++xs.flatten).drop x.length=xs.flatten from by simp,ih]

theorem project_flatten (ns : List ℕ) (w : List A) (h : ns.sum=w.length) :
    (project ns w).flatten=w := by
  induction ns generalizing w with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons n ns ih =>
    have he : ns.sum=(w.drop n).length := by
      simp only [List.sum_cons] at h
      rw [List.length_drop]
      omega
    exact (congrArg (w.take n++·) (ih (w.drop n) he)).trans (List.take_append_drop ..)

theorem interval_cover (d : ℕ) (xs : List (List A)) (hN : xs≠[]) (hP : ∀ x∈xs,x≠[])
    (hd : xs.flatten.length=d) :
    ∃ b : Cuts d,project (widths (List.ofFn b)) xs.flatten=xs := by
  let ns := xs.map List.length
  have hne : ns≠[] := by simpa [ns] using hN
  have hPos (n : ℕ) (h : n∈ns) : 0<n := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact List.length_pos_iff.mpr (hP x hx)
  have hSum : ns.sum=d := by simpa only [ns,List.length_flatten] using hd
  obtain ⟨b,hb⟩ := exists_cuts d hne hPos hSum
  exact ⟨b,hb ▸ project_recovers xs⟩

end P13.IntervalMerge
