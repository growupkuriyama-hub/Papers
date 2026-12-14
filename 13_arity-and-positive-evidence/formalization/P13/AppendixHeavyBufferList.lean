import P13.AppendixHeavyIntervals

/-! From c buffered reductions and a final long buffer, two of the c+1
prefix stages have equal cap. The nonempty disagreement interval alone
then shortens the original word without changing its full type. -/
namespace P13.AppendixHeavy

open P11.FixedTyping
variable {A S I H J : Type*} [Semigroup S] [Group H] [Fintype S] [DecidableEq S]
variable {K : MinimalIdeal S} (R : P13.AppendixRees.Coordinates K I H J)

structure Entry (A : Type*) where
  gap : List A
  old : List A
  short : List A

def middle (b : Bool) (x : Entry A) : List A := if b then x.short else x.old
def render (b : Bool) (xs : List (Entry A)) : List A :=
  (xs.map fun x => x.gap++middle b x).flatten

@[simp] theorem render_nil (b : Bool) : render b ([] : List (Entry A))=[] := rfl

@[simp] theorem render_cons (b : Bool) (x : Entry A) (xs : List (Entry A)) :
    render b (x::xs)=x.gap++middle b x++render b xs := rfl

@[simp] theorem render_append (b : Bool) (xs ys : List (Entry A)) :
    render b (xs++ys)=render b xs++render b ys := by
  simp only [render,List.map_append,List.flatten_append]

theorem render_shorter (xs : List (Entry A)) (hN : xs≠[])
    (hS : ∀ x∈xs,x.short.length < x.old.length) :
    (render true xs).length < (render false xs).length := by
  induction xs with
  | nil => exact (hN rfl).elim
  | cons x xs ih =>
    have hx := hS x List.mem_cons_self
    have hT : (render true xs).length ≤ (render false xs).length := by
      by_cases he : xs=[]
      · simp [he]
      · exact (ih he (fun y hy => hS y (List.mem_cons_of_mem _ hy))).le
    simp only [render_cons,List.length_append,middle,if_true,Bool.false_eq_true,if_false]
    omega

def prefixStage (xs : List (Entry A)) (tail : List A) (i : ℕ) : List A :=
  render true (xs.take i)++render false (xs.drop i)++tail

def onlyInterval (xs : List (Entry A)) (tail : List A) (i j : ℕ) : List A :=
  render false (xs.take i)++render true ((xs.drop i).take (j-i))++render false (xs.drop j)++tail

theorem prefix_decomp {xs : List (Entry A)} {i j : ℕ} (h : i ≤ j) :
    xs.take j=xs.take i++(xs.drop i).take (j-i) := by
  have hh := List.take_append_drop i xs
  nth_rw 1 [←hh]
  rw [List.take_append_eq_append_take]
  by_cases hx : i ≤ xs.length
  · simp only [List.length_take_of_le hx,List.take_take,Nat.min_eq_right h,
      List.drop_take_self,List.take_of_length_le ((List.length_take_le i xs).trans h)]
  · have hx' : xs.length ≤ i := by omega
    simp [List.take_of_length_le hx',List.take_of_length_le (hx'.trans h),List.drop_eq_nil_of_le hx']

theorem drop_decomp (xs : List (Entry A)) {i j : ℕ} (h : i ≤ j) :
    xs.drop i=(xs.drop i).take (j-i)++xs.drop j := by
  conv => lhs; rw [←List.take_append_drop (j-i) (xs.drop i)]
  rw [List.drop_drop,show i+(j-i)=j by omega]

theorem interval_improves {xs : List (Entry A)} {i j : ℕ} (h : i<j) (hj : j≤xs.length)
    (hS : ∀ x∈xs,x.short.length < x.old.length) (tail : List A) :
    (onlyInterval xs tail i j).length < (render false xs++tail).length := by
  have he : xs=xs.take i++(xs.drop i).take (j-i)++xs.drop j := by
    rw [List.append_assoc,←drop_decomp xs h.le,List.take_append_drop]
  have hN : (xs.drop i).take (j-i)≠[] := by
    intro hN
    have hL : ((xs.drop i).take (j-i)).length=j-i := by
      rw [List.length_take_of_le]
      rw [List.length_drop]
      omega
    rw [hN,List.length_nil] at hL
    omega
  have hh := render_shorter ((xs.drop i).take (j-i)) hN
    (fun b hb => hS b (List.mem_of_mem_drop (List.mem_of_mem_take hb)))
  have hO : render false xs =
      render false (xs.take i)++render false ((xs.drop i).take (j-i))++render false (xs.drop j) := by
    nth_rw 1 [he]
    simp only [render_append]
  simp only [onlyInterval,hO,List.length_append]
  omega

omit [DecidableEq S] in
include R in
theorem equal_caps_replace
    (s : PosWord A →ₙ* S) (i₀ : I) (j₀ : J) {e : S} (he : e*e=e)
    (hAll : ∀ e : S,e*e=e → e ∈ K.carrier)
    (xs : List (Entry A)) (tail : List A) {i j : ℕ}
    (hij : i<j) (hj : j≤xs.length)
    (hG : ∀ b∈xs,Fintype.card S≤b.gap.length) (hT : Fintype.card S≤tail.length)
    (hc : Corner.cap he (val s (prefixStage xs tail i))=Corner.cap he (val s (prefixStage xs tail j))) :
    val s (render false xs++tail)=val s (onlyInterval xs tail i j) := by
  let cut := (xs.drop i).take (j-i)
  have hL : cut.length = j-i := by
    rw [show cut=(xs.drop i).take (j-i) from rfl,List.length_take_of_le]
    rw [List.length_drop]
    omega
  cases heC : cut with
  | nil => rw [heC,List.length_nil] at hL; omega
  | cons b bs =>
    have hb : b∈xs := List.mem_of_mem_drop (List.mem_of_mem_take (by rw [←show cut=(xs.drop i).take (j-i) from rfl,heC]; exact List.mem_cons_self))
    have hD : Fintype.card S≤(render false (xs.drop j)++tail).length :=
      hT.trans (by simp [List.length_append])
    have hd := drop_decomp xs hij.le
    have hp := prefix_decomp (xs:=xs) hij.le
    have hO : render false xs =
        render false (xs.take i)++render false cut++render false (xs.drop j) := by
      rw [List.append_assoc,←render_append,←show (xs.drop i).take (j-i)=cut from rfl,
        ←hd,←render_append,List.take_append_drop]
    have heC' : (xs.drop i).take (j-i)=b::bs := heC
    have hBefore : prefixStage xs tail i =
       render true (xs.take i)++(b.gap++(b.old++render false bs)++(render false (xs.drop j)++tail)) := by
      unfold prefixStage
      rw [hd,render_append,heC',render_cons]
      simp only [middle,Bool.false_eq_true,if_false,List.append_assoc]
    have hAfter : prefixStage xs tail j =
       render true (xs.take i)++(b.gap++(b.short++render true bs)++(render false (xs.drop j)++tail)) := by
      unfold prefixStage
      rw [hp,render_append,heC',render_cons]
      simp only [middle,if_true,List.append_assoc]
    rw [hBefore,hAfter] at hc
    have hResult := replace_interval R s i₀ j₀ he hAll
      (render false (xs.take i)) (render true (xs.take i)) b.gap
      (b.old++render false bs) (b.short++render true bs) (render false (xs.drop j)++tail) (hG b hb) hD hc
    rw [hO,onlyInterval,heC,render_cons,heC',render_cons]
    simpa only [middle,if_true,Bool.false_eq_true,if_false,List.append_assoc] using hResult

include R in
theorem buffered_interval_exists
    (s : PosWord A →ₙ* S) (i₀ : I) (j₀ : J) {e : S} (he : e*e=e)
    (hAll : ∀ e : S,e*e=e → e ∈ K.carrier)
    (xs : List (Entry A)) (tail : List A) (hn : Fintype.card (Corner e) ≤ xs.length)
    (hG : ∀ b∈xs,Fintype.card S≤b.gap.length)
    (hS : ∀ b∈xs,b.short.length < b.old.length) (hT : Fintype.card S≤tail.length) :
    ∃ i j : ℕ,i<j ∧ j≤xs.length ∧
      (onlyInterval xs tail i j).length < (render false xs++tail).length ∧
      val s (render false xs++tail)=val s (onlyInterval xs tail i j) := by
  classical
  let f : Fin (xs.length+1) → Corner e := fun j => Corner.cap he (val s (prefixStage xs tail j.val))
  have hN : ¬ Function.Injective f := fun hh => by
    have h := Fintype.card_le_of_injective f hh
    rw [Fintype.card_fin] at h
    omega
  unfold Function.Injective at hN
  push_neg at hN
  obtain ⟨i,j,heq,hne⟩ := hN
  have aux {i j : Fin (xs.length+1)} (hh : i.val<j.val) (hC : f i=f j) :
      ∃ i j : ℕ,i<j ∧ j≤xs.length ∧
        (onlyInterval xs tail i j).length < (render false xs++tail).length ∧
        val s (render false xs++tail)=val s (onlyInterval xs tail i j) :=
    ⟨i.val,j.val,hh,Nat.le_of_lt_succ j.isLt,interval_improves hh (Nat.le_of_lt_succ j.isLt) hS tail,
      equal_caps_replace R s i₀ j₀ he hAll xs tail hh (Nat.le_of_lt_succ j.isLt) hG hT hC⟩
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact aux h heq
  · exact (hne (Fin.ext h)).elim
  · exact aux h heq.symm

end P13.AppendixHeavy
