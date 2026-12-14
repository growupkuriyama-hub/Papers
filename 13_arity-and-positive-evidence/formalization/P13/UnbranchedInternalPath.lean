import P13.DiagnosticImagePaths
import P13.CollectBoundedLanguage

/-! A path inside one unbranched SCC consists of a bounded entry,
a power of a short return, and a bounded partial turn. -/
namespace P13.Diagnostics
open P11.FixedTyping P11.FixedTyping.LabelledGraph

variable {A V : Type*} (step : V→A→V)

def Returnable (p : V) (w : List A) : Prop := Reach step (read step p w) p

def NoBranchAround (p : V) : Prop :=
  ∀ q, Reach step p q → Reach step q p → ¬ InternalBranch step q

theorem noBranch_rotate (p q : V) (h : NoBranchAround step p)
    (hP : Reach step p q) (hQ : Reach step q p) : NoBranchAround step q :=
  fun r hR hBack => h r (hP.trans hR) (hBack.trans hQ)

theorem returnable_tail {p : V} {a : A} {w : List A}
    (h : Returnable step p (a::w)) : Returnable step (step p a) w :=
  h.trans ⟨[a],rfl⟩

theorem returnable_prefix {p : V} {u v : List A}
    (h : Returnable step p (u++v)) : Returnable step p u :=
  (show Reach step (read step p u) (read step p (u++v)) from ⟨v,(read_append step p u v).symm⟩).trans h

theorem returnable_suffix {p : V} {u v : List A}
    (h : Returnable step p (u++v)) : Returnable step (read step p u) v := by
  unfold Returnable at *
  rw [←read_append]
  exact h.trans ⟨u,rfl⟩

theorem unbranched_equal_length {p : V} (h : NoBranchAround step p)
    {u v : List A} (hu : Returnable step p u) (hv : Returnable step p v)
    (hlen : u.length=v.length) : u=v := by
  classical
  induction u generalizing v p with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hA : Reach step (step p a) p := (show Reach step (step p a) (read step p (a::u)) from ⟨u,rfl⟩).trans hu
      have hB : Reach step (step p b) p := (show Reach step (step p b) (read step p (b::v)) from ⟨v,rfl⟩).trans hv
      have he : a=b := by
        by_contra hNE
        exact h p ⟨[],rfl⟩ ⟨[],rfl⟩ ⟨a,b,hNE,hA,hB⟩
      subst b
      exact congrArg (a::·) (ih (noBranch_rotate step p (step p a) h ⟨[a],rfl⟩ hA)
        (returnable_tail step hu) (returnable_tail step hv) (Nat.succ.inj hlen))

theorem read_turns {p : V} {loop : List A} (h : read step p loop=p) (k : ℕ) :
    read step p ((FreeMonoid.ofList loop)^k).toList=p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,FreeMonoid.toList_mul,FreeMonoid.toList_ofList,read_append,ih,h]

private theorem repeat_prefix {V : Type*} [Fintype V] (f : ℕ→V) :
    ∃ i j : ℕ, i<j ∧ j≤Fintype.card V ∧ f i=f j := by
  classical
  let g : Fin (Fintype.card V+1)→V := fun i => f i.val
  by_cases h : Function.Injective g
  · have hh := Fintype.card_le_of_injective g h
    rw [Fintype.card_fin] at hh
    omega
  · simp only [Function.Injective,not_forall] at h
    obtain ⟨i,j,he,hn⟩ := h
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact ⟨i.val,j.val,lt,by have := j.isLt; omega,he⟩
    · exact (hn (Fin.ext eq)).elim
    · exact ⟨j.val,i.val,gt,by have := i.isLt; omega,he.symm⟩

private theorem pow_len_local (w : Word A) (n : ℕ) : (w^n).length=n*w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,FreeMonoid.length_mul,ih,Nat.succ_mul]

theorem within_scc_bounded {p : V} [Fintype V] (h : NoBranchAround step p)
    {w : List A} (hw : Returnable step p w) :
    BoundedShape (Fintype.card V) 3 (FreeMonoid.ofList w) := by
  classical
  let k := Fintype.card V
  by_cases short : w.length≤k
  · refine ⟨[(FreeMonoid.ofList w,1)],by simp,?_,by simp [Scan.product]⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact short
  · obtain ⟨i,j,hij,hj,hEq⟩ := repeat_prefix (fun q : ℕ => read step p (w.take q))
    let a := w.take i
    let rem := w.drop i
    let spin := rem.take (j-i)
    let q := read step p a
    have hjW : j≤w.length := by change j≤k at hj; omega
    have hiW : i≤w.length := (Nat.le_of_lt hij).trans hjW
    have hTake : w.take j=a++spin := by
      rw [←List.take_add]
      congr 1
      omega
    have hSpin : read step q spin=q := by
      rw [hTake,read_append] at hEq
      exact hEq.symm
    have hSplit : a++rem=w := List.take_append_drop ..
    have hP : Reach step p q := ⟨a,rfl⟩
    have hQ : Reach step q p := returnable_prefix step (hSplit.symm ▸ hw)
    have hRem : Returnable step q rem := returnable_suffix step (hSplit.symm ▸ hw)
    have hsL : spin.length=j-i := by
      rw [List.length_take,List.length_drop,min_eq_left]
      omega
    have hPos : 0<spin.length := by omega
    let r := rem.length%spin.length
    let d := rem.length/spin.length
    let tail := spin.take r
    let turns := (FreeMonoid.ofList spin)^d
    let v := turns.toList++tail
    have hTail : Returnable step q tail :=
      returnable_prefix step ((List.take_append_drop r spin).symm ▸ (⟨[],hSpin⟩ : Returnable step q spin))
    have hV : Returnable step q v := by
      unfold Returnable v
      rw [read_append,read_turns step hSpin]
      exact hTail
    have hVLen : v.length=rem.length := by
      have hr : r<spin.length := Nat.mod_lt _ hPos
      have hSum := Nat.mod_add_div rem.length spin.length
      change (turns.toList++tail).length=_
      rw [List.length_append]
      have ht : tail.length=r := by rw [List.length_take,min_eq_left (Nat.le_of_lt hr)]
      rw [ht]
      change turns.length+r=_
      rw [pow_len_local]
      change d*spin.length+r=_
      dsimp only [r,d]
      calc
        _ = rem.length%spin.length+spin.length*(rem.length/spin.length) := by ac_rfl
        _ = _ := hSum
    have he := unbranched_equal_length step (noBranch_rotate step p q h hP hQ) hRem hV hVLen.symm
    refine ⟨[(FreeMonoid.ofList a,1),(FreeMonoid.ofList spin,d),(FreeMonoid.ofList tail,1)],by simp,?_,?_⟩
    · intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl
      · change a.length≤_
        rw [List.length_take,min_eq_left hiW]
        exact (Nat.le_of_lt hij).trans hj
      · exact hsL.trans_le ((Nat.sub_le ..).trans hj)
      · change tail.length≤_
        exact (List.length_take_le _ _).trans (le_of_lt ((Nat.mod_lt _ hPos).trans_le
          (hsL.trans_le ((Nat.sub_le ..).trans hj))))
    · change FreeMonoid.ofList a^1*(turns*(FreeMonoid.ofList tail^1*1))=_
      rw [pow_one,pow_one,mul_one,←FreeMonoid.ofList_toList turns,←FreeMonoid.ofList_append,
        ←FreeMonoid.ofList_append]
      change FreeMonoid.ofList (a++v)=FreeMonoid.ofList w
      rw [←he,hSplit]

end P13.Diagnostics
