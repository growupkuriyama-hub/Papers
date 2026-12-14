import P13.AppendixRadixGrammarTable

/-! Exact aligned weight layers. A top-weight letter is a singleton;
without one, lower weights divide the cut size and give a genuine
sequence of K child blocks. -/
namespace P13.AppendixRadix
open P13.WeightedAlignment

def Layer {D : ℕ} (K i : ℕ) (w : List (Letter D)) : Prop :=
  Aligned (weights K) 0 w ∧ total (weights K) w=K^i

def Chunks {D : ℕ} (K i b : ℕ) (w : List (Letter D)) : Prop :=
  ∃ blocks : List (List (Letter D)), blocks.flatten=w ∧ blocks.length=b ∧ ∀ t∈blocks,Layer K i t

theorem positive_radix (n : ℕ) : 1<radix n := by
  unfold radix
  exact one_lt_pow₀ (by decide : 1<2) (Nat.succ_ne_zero n)

theorem atom_layer {D K : ℕ} (a : Letter D) : Layer K a.val [a] :=
  ⟨⟨dvd_zero _,trivial⟩,by simp [total,weights]⟩

theorem layer_max {D K i : ℕ} (hK : 1<K) {w : List (Letter D)} (hw : Layer K i w)
    {a : Letter D} (ha : a∈w) : a.val ≤ i := by
  have hm : weights K a∈w.map (weights K) := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hh := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
  change K^a.val≤total (weights K) w at hh
  rw [hw.2] at hh
  by_contra! h
  exact (not_le_of_gt (Nat.pow_lt_pow_right hK h)) hh

theorem chunks_append {D K i b c : ℕ} {x y : List (Letter D)} (hx : Chunks K i b x)
    (hy : Chunks K i c y) : Chunks K i (b+c) (x++y) := by
  obtain ⟨ls,hL,hN,hQ⟩ := hx
  obtain ⟨rs,hR,hP,hS⟩ := hy
  exact ⟨ls++rs,by simp [hL,hR],by simp [hN,hP],
    fun w hw => (List.mem_append.mp hw).elim (hQ w) (hS w)⟩

theorem chunks_single {D K i : ℕ} {w : List (Letter D)} : Chunks K i 1 w ↔ Layer K i w := by
  constructor
  · rintro ⟨ls,hw,hN,hL⟩
    cases ls with
    | nil => contradiction
    | cons a rest =>
      have he : rest=[] := by simpa using hN
      subst rest
      have he : a = w := by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using hw
      exact he ▸ hL a List.mem_cons_self
  · intro h
    exact ⟨[w],by simp,rfl,fun x hx => (List.mem_singleton.mp hx).symm ▸ h⟩

theorem chunks_split {D K i b c : ℕ} {l : List (Letter D)} (h : Chunks K i (b+c) l) :
    ∃ u v,l=u++v ∧ Chunks K i b u ∧ Chunks K i c v := by
  obtain ⟨ls,rfl,hN,hL⟩ := h
  let pre := ls.take b
  let post := ls.drop b
  have he : pre++post=ls := List.take_append_drop ..
  refine ⟨pre.flatten,post.flatten,by rw [←List.flatten_append,he],⟨pre,rfl,?_,?_⟩,⟨post,rfl,?_,?_⟩⟩
  · simp [pre,hN,Nat.le_add_right]
  · exact fun x hx => hL x (List.mem_of_mem_take hx)
  · simp [post,hN]
  · exact fun x hx => hL x (List.mem_of_mem_drop hx)

theorem chunks_give_next {D K i : ℕ} (hK : 1<K) {w : List (Letter D)}
    (h : Chunks K i K w) : Layer K (i+1) w := by
  obtain ⟨ls,hW,hN,hL⟩ := h
  have hDiv (a : Letter D) (ha : a∈w) : weights K a∣K^i := by
    rw [←hW] at ha
    obtain ⟨part,hP,hA⟩ := List.mem_flatten.mp ha
    exact pow_dvd_pow K (layer_max hK (hL part hP) hA)
  have he := (fixed_blocks (weights K) (weights_positive (Nat.zero_lt_of_lt hK)) (K^i) hDiv K).mpr
    ⟨ls,hW,hN,hL⟩
  exact ⟨he.1,by rw [he.2,pow_succ]⟩

theorem next_gives_chunks {D K i : ℕ} (hK : 1<K) {w : List (Letter D)}
    (h : Layer K (i+1) w) : (∃ a : Letter D,a.val=i+1 ∧ w=[a]) ∨ Chunks K i K w := by
  by_cases high : ∃ a∈w,a.val=i+1
  · obtain ⟨a,ha,he⟩ := high
    obtain ⟨p,q,rfl⟩ := List.append_of_mem ha
    have hw := h.2
    rw [total_append] at hw
    change total (weights K) p+(K^a.val+total (weights K) q)=K^(i+1) at hw
    rw [he] at hw
    have empty_piece {x : List (Letter D)} (hx : total (weights K) x=0) : x=[] := by
      by_contra! hb
      have hp := positive_total (weights K) (weights_positive (Nat.zero_lt_of_lt hK)) hb
      omega
    rw [empty_piece (by omega : total (weights K) p=0),empty_piece (by omega : total (weights K) q=0)]
    exact .inl ⟨a,he,rfl⟩
  · have hD (a : Letter D) (ha : a∈w) : weights K a∣K^i := by
      have hA := layer_max hK h ha
      have hN : a.val≠i+1 := fun he => high ⟨a,ha,he⟩
      exact pow_dvd_pow K (by omega)
    have hW := h.2
    rw [pow_succ] at hW
    exact .inr ((fixed_blocks (weights K) (weights_positive (Nat.zero_lt_of_lt hK)) (K^i) hD K).mp
      ⟨h.1,hW⟩)

theorem base_layer {D K : ℕ} (hK : 1<K) {w : List (Letter D)} (h : Layer K 0 w) :
    w=[0] := by
  induction w with
  | nil => exact (Nat.zero_ne_one h.2).elim
  | cons a w ih =>
    have ha : a.val≤0 := layer_max hK h List.mem_cons_self
    have he : a=0 := Fin.ext (by simpa using ha)
    subst a
    have hLen := h.2
    change 1+total (weights K) w=1 at hLen
    have hnil : w=[] := by
      by_cases hN : w=[]
      · exact hN
      · have hp := positive_total (weights K) (weights_positive (Nat.zero_lt_of_lt hK)) hN
        omega
    rw [hnil]

end P13.AppendixRadix
