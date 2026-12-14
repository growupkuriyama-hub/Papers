import P13.DiagnosticSupport.WordWork
import P11.WordReconstructionTable
import Mathlib.Tactic.Linarith

/-! Meter the actual construction of factor occurrences. Duplicates
are retained in the reference list program, so no free deduplication
or hashing assumption enters its complexity calculation. -/
namespace P11.WordWork.Factors

variable {A : Type*}

def cuts : List A → Work (List (List A × List A))
  | [] => Work.ret [([],[])]
  | a::w =>
    let prev := cuts w
    let more := map (fun x => Work.ret (a::x.1,x.2)) prev.value
    ⟨([],a::w)::more.value,prev.steps+more.steps+1⟩

theorem cuts_mem (w l r : List A) : (l,r) ∈ (cuts w).value ↔ l++r=w := by
  induction w generalizing l r with
  | nil => simp [cuts,Work.ret,List.append_eq_nil_iff]
  | cons a w ih =>
    simp only [cuts,map_value,Work.ret,List.mem_cons,List.mem_map,Prod.exists,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨u,v,hm,rfl,rfl⟩)
      · rfl
      · exact congrArg (List.cons a) ((ih u v).mp hm)
    · intro h
      cases l with
      | nil => exact Or.inl ⟨rfl,h⟩
      | cons b l =>
        obtain ⟨rfl,hd⟩ := List.cons.inj h
        exact Or.inr ⟨l,r,(ih l r).mpr hd,rfl,rfl⟩

theorem cuts_length (w : List A) : (cuts w).value.length=w.length+1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [cuts,map_value,ih]

theorem cuts_steps (w : List A) : (cuts w).steps≤3*(w.length+1)^2 := by
  induction w with
  | nil => simp [cuts,Work.ret]
  | cons a w ih =>
    have hm := map_steps (fun x : List A × List A => Work.ret (a::x.1,x.2)) (cuts w).value 1
      (fun _ _ => Nat.le_refl 1)
    simp only [Work.ret,cuts_length] at hm
    simp only [cuts,Work.ret,List.length_cons]
    nlinarith only [ih,hm]

private def splitTail (p : List A × List A) : Work (List (List A × List A × List A)) :=
  (cuts p.2).thenDo (fun q => map (fun x => Work.ret (p.1,x.1,x.2)) q)

def slices (w : List A) : Work (List (List A × List A × List A)) :=
  (cuts w).thenDo (flatMap splitTail)

theorem slices_mem (w l x r : List A) : (l,x,r) ∈ (slices w).value ↔ l++x++r=w := by
  simp only [slices,Work.thenDo,flatMap_value,List.mem_flatMap,Prod.exists,splitTail,map_value,
    Work.ret,List.mem_map,Prod.mk.injEq,cuts_mem]
  constructor
  · rintro ⟨l',s,h,_,_,he,rfl,rfl,rfl⟩
    simpa only [List.append_assoc,he] using h
  · intro h
    exact ⟨l,x++r,by simpa only [List.append_assoc] using h,x,r,rfl,rfl,rfl,rfl⟩

/-- Both the nested cut enumeration and copying its left lists into
the output are counted. The two cut budgets use actual suffix sizes. -/
theorem slices_bounds (w : List A) (n : ℕ) (hn : w.length+1≤n) :
    (slices w).steps≤16*n^3 ∧ (slices w).value.length≤n^2 := by
  have hp : ∀ p ∈ (cuts w).value, (splitTail p).steps≤7*n^2 ∧ (splitTail p).value.length≤n := by
    rintro ⟨l,r⟩ h
    have hlen := congrArg List.length ((cuts_mem w l r).mp h)
    rw [List.length_append] at hlen
    have hr : r.length+1≤n := by omega
    have hc := (cuts_steps r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2))
    have hm := map_steps (fun x : List A × List A => Work.ret (l,x.1,x.2)) (cuts r).value 1
      (fun _ _ => Nat.le_refl 1)
    simp only [cuts_length] at hm
    have hmap : (map (fun x : List A × List A => Work.ret (l,x.1,x.2)) (cuts r).value).steps
        ≤ 1+n*2 := hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _)
    simp only [splitTail,Work.thenDo,map_value,List.length_map,cuts_length]
    refine ⟨?_,hr⟩
    have hn₀ : 1≤n := by omega
    have hn₂ : n≤n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn₀
    nlinarith only [hc,hmap,hn₀,hn₂,Nat.zero_le (n-1)]
  obtain ⟨ht,hl⟩ := flatMap_bounds splitTail (cuts w).value (7*n^2) n hp
  simp only [cuts_length] at ht hl
  -- A loose coefficient allows all loop bookkeeping, including a datum of length 0.
  have hc := (cuts_steps w).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
  have ht' := ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
  have hl' := hl.trans (Nat.mul_le_mul_right _ hn)
  have hn₀ : 1≤n := by omega
  have hq : n^2≤n^3 := Nat.pow_le_pow_right hn₀ (by decide)
  have hr : n≤n^3 := by simpa using Nat.pow_le_pow_right hn₀ (show 1≤3 by decide)
  -- A constant 16 covers n=1 as well as all larger n.
  simp only [slices,Work.thenDo]
  exact ⟨by nlinarith only [hc,ht',hn₀,hq,hr],by simpa [pow_two] using hl'⟩

def budget (ds : List (List A)) : ℕ := 1+(ds.map (fun w => w.length+1)).sum

def occurrences (ds : List (List A)) : Work (List (List A × List A × List A)) :=
  flatMap slices ds

theorem occurrences_mem (ds : List (List A)) (l x r : List A) :
    (l,x,r) ∈ (occurrences ds).value ↔ l++x++r ∈ ds := by
  simp only [occurrences,flatMap_value,List.mem_flatMap,slices_mem]
  exact ⟨fun ⟨w,h,e⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem datum_le_budget {ds : List (List A)} {w : List A} (h : w ∈ ds) :
    w.length+1≤budget ds := by
  have hm : w.length+1 ∈ ds.map (fun v => v.length+1) := List.mem_map_of_mem h
  exact (List.le_sum_of_mem hm).trans (Nat.le_add_left _ _)

theorem length_le_budget (ds : List (List A)) : ds.length≤budget ds := by
  induction ds with
  | nil => simp
  | cons w ds ih =>
    simp only [budget,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem occurrences_bounds (ds : List (List A)) :
    (occurrences ds).steps≤20*(budget ds)^4 ∧
      (occurrences ds).value.length≤(budget ds)^3 := by
  let n := budget ds
  obtain ⟨hc,hl⟩ := flatMap_bounds slices ds (16*n^3) (n^2) (fun w hw =>
    slices_bounds w n (datum_le_budget hw))
  have hn : ds.length≤n := length_le_budget ds
  have hcost := hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
  have hlen := hl.trans (Nat.mul_le_mul_right _ hn)
  have h₁ : 1≤n := by dsimp [n,budget]; omega
  have ha : n^3≤n^4 := Nat.pow_le_pow_right h₁ (by decide)
  have hb : n≤n^4 := by simpa using Nat.pow_le_pow_right h₁ (show 1≤4 by decide)
  have hd : 1≤n^4 := h₁.trans hb
  change (flatMap slices ds).steps≤20*n^4 ∧ (flatMap slices ds).value.length≤n^3
  exact ⟨by nlinarith only [hcost,hd,ha,hb],hlen.trans_eq (by ring)⟩

end P11.WordWork.Factors
