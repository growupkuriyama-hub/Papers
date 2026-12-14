import P13.MeteredDependentEnumeration

/-! Bounded token lists are enumerated from a supplied alphabet list,
not from a black-box finite set. Literal blocks can be treated as
token pointers here; their character expansion is charged later. -/
namespace P13.MeteredBoundedLists

open P11.WordWork

variable {T : Type*}

def lists (alphabet : List T) : ℕ→Work (List (List T))
  | 0 => ⟨[[]],1⟩
  | n+1 =>
    let rest := lists alphabet n
    let more := P11.WordWork.flatMap
      (fun a => P11.WordWork.map (fun row => Work.ret (a::row)) rest.value) alphabet
    ⟨[]::more.value,rest.steps+more.steps+1⟩

theorem lists_mem (alphabet : List T) (n : ℕ) (row : List T) :
    row∈(lists alphabet n).value ↔ row.length≤n ∧ ∀ a∈row,a∈alphabet := by
  induction n generalizing row with
  | zero =>
    cases row <;> simp [lists]
  | succ n ih =>
    cases row with
    | nil => simp [lists]
    | cons a row =>
      simp only [lists,List.mem_cons,reduceCtorEq,false_or,flatMap_value,List.mem_flatMap,
        map_value,List.mem_map,Work.ret,List.cons.injEq,List.length_cons,Nat.add_le_add_iff_right]
      constructor
      · rintro ⟨z,hz,r,hr,rfl,rfl⟩
        exact ⟨(ih _).mp hr |>.1,fun b hb => hb.elim
          (fun h => h.symm ▸ hz) (fun h => ((ih _).mp hr).2 b h)⟩
      · rintro ⟨h,hmem⟩
        exact ⟨a,hmem a (.inl rfl),row,
          (ih row).mpr ⟨h,fun b hb => hmem b (.inr hb)⟩,rfl,rfl⟩

def debit (b n : ℕ) := (n+1)*(2+5*(b+1)^(n+1))

theorem lists_bounds (alphabet : List T) (n b : ℕ) (ha : alphabet.length≤b) :
    (lists alphabet n).value.length≤(b+1)^n ∧ (lists alphabet n).steps≤debit b n := by
  induction n with
  | zero => simp [lists,debit]; omega
  | succ n ih =>
    let k := (b+1)^n
    let tail := lists alphabet n
    let F := fun a => P11.WordWork.map (fun row => Work.ret (a::row)) tail.value
    have hz : 1≤k := Nat.pow_pos (Nat.succ_pos _)
    have hF (a : T) : (F a).steps≤1+2*k ∧ (F a).value.length≤k := by
      refine ⟨?_,?_⟩
      · have h := map_steps (fun row => Work.ret (a::row)) tail.value 1 (fun _ _ => le_rfl)
        exact h.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ih.1) 1).trans_eq (by ring))
      · simpa [F,map_value] using ih.1
    obtain ⟨hs,hl⟩ := flatMap_bounds F alphabet (1+2*k) k (fun a _ => hF a)
    have haL := Nat.mul_le_mul_right k ha
    have haS := Nat.mul_le_mul_right (1+2*k+k+1) ha
    have hPow : (b+1)^(n+1)=b*k+k := by
      change (b+1)^(n+1)=b*(b+1)^n+(b+1)^n
      rw [pow_succ]
      ring
    constructor
    · change (P11.WordWork.flatMap F alphabet).value.length+1≤_
      rw [hPow]
      omega
    · change tail.steps+(P11.WordWork.flatMap F alphabet).steps+1≤_
      have ht : tail.steps≤(n+1)*(2+5*(b+1)^(n+2)) := ih.2.trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 5
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))) 2))
      have hMb : b≤b*k := by simpa using Nat.mul_le_mul_left b hz
      have hPowLE : (b+1)^(n+1)≤(b+1)^(n+2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
      have hn : 2+b*(1+2*k+k+1)≤2+5*(b+1)^(n+1) := by
        rw [hPow]
        have hExpand : b*(1+2*k+k+1)=2*b+3*(b*k) := by ring
        omega
      have hSimple : 2+b*(1+2*k+k+1)≤2+5*(b+1)^(n+2) :=
        hn.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hPowLE) 2)
      change _≤(n+1+1)*(2+5*(b+1)^(n+2))
      rw [Nat.add_mul,Nat.one_mul]
      rw [Nat.add_assoc]
      apply Nat.add_le_add ht
      have hmore := Nat.add_le_add_right (hs.trans (Nat.add_le_add_left haS 1)) 1
      omega


end P13.MeteredBoundedLists
