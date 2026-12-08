import P10.ReesRectangle
import Mathlib.Data.List.NodupEquivFin

namespace P10

structure ReadProduct (H B G : Type) where
  letters : List (H × (B → G))
  last : G

namespace ReadProduct
variable {H B G K : Type} [Group G]

def value (w : ReadProduct H B G) (v : H → B) : G :=
  (w.letters.map (fun p => p.2 (v p.1))).prod * w.last

def scalar (x : G) : ReadProduct H B G := ⟨[],x⟩

def oneRead (i : H) (f : B → G) : ReadProduct H B G := ⟨[(i,f)],1⟩

def rename (f : H → K) (w : ReadProduct H B G) : ReadProduct K B G :=
  ⟨w.letters.map (fun p => (f p.1,p.2)),w.last⟩

def prepend (x : G) (w : ReadProduct H B G) : ReadProduct H B G :=
  match w.letters with
  | [] => ⟨[],x*w.last⟩
  | p :: rest => ⟨(p.1,fun b => x*p.2 b)::rest,w.last⟩

def append (w u : ReadProduct H B G) : ReadProduct H B G :=
  let t := prepend w.last u
  ⟨w.letters++t.letters,t.last⟩

def labels (w : ReadProduct H B G) : List H := w.letters.map Prod.fst

@[simp] theorem value_scalar (g : G) (v : H → B) :
    (scalar g : ReadProduct H B G).value v = g := by simp [scalar,value]

@[simp] theorem value_oneRead (i : H) (f : B → G) (v : H → B) :
    (oneRead i f).value v = f (v i) := by simp [oneRead,value]

@[simp] theorem value_prepend (x : G) (w : ReadProduct H B G) (v : H → B) :
    (prepend x w).value v = x*w.value v := by
  cases h : w.letters <;> simp [prepend,value,h,mul_assoc]

@[simp] theorem value_rename (f : H → K) (w : ReadProduct H B G) (v : K → B) :
    (rename f w).value v = w.value (fun i => v (f i)) := by
  simp [rename,value,List.map_map,Function.comp_def]

@[simp] theorem value_append (w u : ReadProduct H B G) (v : H → B) :
    (append w u).value v = w.value v*u.value v := by
  have h : (append w u).value v =
      (w.letters.map (fun p => p.2 (v p.1))).prod * (prepend w.last u).value v := by
    simp [append,value,mul_assoc]
  rw [h,value_prepend]
  simp [value,mul_assoc]

omit [Group G] in
@[simp] theorem labels_scalar (x : G) : (scalar x : ReadProduct H B G).labels = [] := rfl
@[simp] theorem labels_oneRead (i : H) (f : B → G) : (oneRead i f).labels = [i] := rfl
omit [Group G] in
@[simp] theorem labels_rename (f : H → K) (w : ReadProduct H B G) :
    (rename f w).labels = w.labels.map f := by simp [labels,rename,List.map_map,Function.comp_def]
@[simp] theorem labels_prepend (x : G) (w : ReadProduct H B G) :
    (prepend x w).labels = w.labels := by cases h : w.letters <;> simp [labels,prepend,h]
@[simp] theorem labels_append (w u : ReadProduct H B G) :
    (append w u).labels = w.labels ++ u.labels := by
  simp only [append,labels,List.map_append]
  change w.labels ++ (prepend w.last u).labels = _
  rw [labels_prepend]
  rfl

def dummy (xs : List H) : ReadProduct H B G :=
  ⟨xs.map (fun i => (i,fun _ => 1)),1⟩

@[simp] theorem labels_dummy (xs : List H) : (dummy xs : ReadProduct H B G).labels = xs := by
  simp [dummy,labels,List.map_map,Function.comp_def]

@[simp] theorem value_dummy (xs : List H) (v : H → B) :
    (dummy xs : ReadProduct H B G).value v = 1 := by
  induction xs <;> simp_all [dummy,value,List.map_map,Function.comp_def]

noncomputable def order [Fintype H] (w : ReadProduct H B G)
    (nd : w.labels.Nodup) (all : ∀ i, i ∈ w.labels) : H ≃ Fin (Fintype.card H) := by
  classical
  let E : Fin w.labels.length ≃ H := Equiv.ofBijective w.labels.get
    ⟨List.nodup_iff_injective_get.mp nd,fun x => List.mem_iff_get.mp (all x)⟩
  have h : w.labels.length = Fintype.card H := by
    simpa using Fintype.card_congr E
  exact E.symm.trans (finCongr h)

omit [Group G] in
theorem order_letter [Fintype H] (w : ReadProduct H B G)
    (nd : w.labels.Nodup) (all : ∀ i, i ∈ w.labels) (k : Fin w.letters.length) :
    ((w.order nd all) (w.letters.get k).1).val = k.val := by
  classical
  let j : Fin w.labels.length := ⟨k.val,by simp [labels,k.isLt]⟩
  have hj : w.labels.get j = (w.letters.get k).1 := by simp [labels,j,List.get_eq_getElem]
  rw [← hj]
  unfold order
  simp only [Equiv.trans_apply]
  have hh : (Equiv.ofBijective w.labels.get
     ⟨List.nodup_iff_injective_get.mp nd,fun x => List.mem_iff_get.mp (all x)⟩).symm
       (w.labels.get j) = j := Equiv.symm_apply_apply _ j
  rw [hh]
  rfl

theorem val_eq_on [Fintype H] (w : ReadProduct H B G)
    (nd : w.labels.Nodup) (all : ∀ i, i ∈ w.labels) (l u : Nat)
    (v v' : H → B)
    (same : ∀ i, l ≤ (w.order nd all i).val → (w.order nd all i).val < u → v i = v' i) :
    ((w.letters.drop l |>.take (u-l)).map (fun p => p.2 (v p.1))).prod =
      ((w.letters.drop l |>.take (u-l)).map (fun p => p.2 (v' p.1))).prod := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hp
  let i : Fin w.letters.length := ⟨l+j.val,by
    have h := j.isLt
    simp only [List.length_take,List.length_drop] at h
    omega⟩
  have hej : p = w.letters.get i := by
    rw [← hj]
    simp [i,List.get_eq_getElem]
  have hlt : i.val < u := by
    have h := j.isLt
    simp only [List.length_take,List.length_drop] at h
    dsimp [i]
    omega
  rw [hej]
  rw [same _ (by rw [order_letter]; exact Nat.le_add_right _ _)
    (by rw [order_letter]; exact hlt)]

theorem transfer [Fintype H] (w : ReadProduct H B G)
    (nd : w.labels.Nodup) (all : ∀ i, i ∈ w.labels) (l u : Nat) (hlu : l ≤ u)
    (v y z : H → B)
    (he : w.value (fun i => if (w.order nd all i).val < l then v i else z i) =
      w.value (fun i => if (w.order nd all i).val < l then v i else
        if (w.order nd all i).val < u then y i else z i)) :
    w.value z = w.value (fun i => if l ≤ (w.order nd all i).val ∧
      (w.order nd all i).val < u then y i else z i) := by
  let ord := w.order nd all
  let prod (xs : List (H × (B → G))) (x : H → B) := (xs.map (fun p => p.2 (x p.1))).prod
  let P := w.letters.take l
  let M := (w.letters.drop l).take (u-l)
  let T := w.letters.drop u
  have hs : P ++ M ++ T = w.letters := by
    have h := List.take_add (l := w.letters) (i := l) (j := u-l)
    rw [Nat.add_sub_of_le hlu] at h
    change (w.letters.take l ++ (w.letters.drop l).take (u-l)) ++ T = _
    rw [← h]
    exact List.take_append_drop u _
  have split (x : H → B) : w.value x = prod P x * prod M x * (prod T x * w.last) := by
    change prod w.letters x * w.last = _
    rw [← hs]
    simp [prod,List.prod_append,mul_assoc]
  have hp (x y : H → B) (h : ∀ i, (ord i).val < l → x i = y i) :
      prod P x = prod P y := by
    simpa [P,prod] using w.val_eq_on nd all 0 l x y (fun i _ hi => h i hi)
  have hm (x y : H → B) (h : ∀ i, l ≤ (ord i).val → (ord i).val < u → x i = y i) :
      prod M x = prod M y := w.val_eq_on nd all l u x y h
  have ht (x y : H → B) (h : ∀ i, u ≤ (ord i).val → x i = y i) :
      prod T x = prod T y := by
    have hs' : w.letters.length = Fintype.card H := by
      have h := Fintype.card_congr ord
      rw [Fintype.card_fin] at h
      let E := Equiv.ofBijective w.labels.get
        ⟨List.nodup_iff_injective_get.mp nd,fun x => List.mem_iff_get.mp (all x)⟩
      simpa [labels] using Fintype.card_congr E
    have hh := w.val_eq_on nd all u (Fintype.card H) x y (fun i hi _ => h i hi)
    rw [← hs'] at hh
    have htake : (w.letters.drop u).take (w.letters.length-u) = w.letters.drop u := by
      rw [← List.length_drop, List.take_length]
    rw [htake] at hh
    exact hh
  let x₁ (i : H) := if (ord i).val < l then v i else z i
  let x₂ (i : H) := if (ord i).val < l then v i else
    if (ord i).val < u then y i else z i
  let x₃ (i : H) := if l ≤ (ord i).val ∧ (ord i).val < u then y i else z i
  change w.value x₁ = w.value x₂ at he
  rw [split,split,
    hp x₁ v (fun i hi => if_pos hi),hp x₂ v (fun i hi => if_pos hi),
    hm x₁ z (fun i hi _ => if_neg (Nat.not_lt_of_ge hi)),
    hm x₂ y (fun i hi hj => by simp [x₂,Nat.not_lt_of_ge hi,hj]),
    ht x₁ z (fun i hi => if_neg (Nat.not_lt_of_ge (hlu.trans hi))),
    ht x₂ z (fun i hi => by simp [x₂,Nat.not_lt_of_ge (hlu.trans hi),Nat.not_lt_of_ge hi])] at he
  have hc : prod M z = prod M y := mul_left_cancel (mul_right_cancel he)
  change w.value z = w.value x₃
  rw [split,split,
    hp x₃ z (fun i hi => if_neg (fun h => (Nat.not_lt_of_ge h.1) hi)),
    hm x₃ y (fun _ hi hj => if_pos ⟨hi,hj⟩),
    ht x₃ z (fun i hi => if_neg (fun h => (Nat.not_lt_of_ge hi) h.2)),hc]

end ReadProduct
end P10
