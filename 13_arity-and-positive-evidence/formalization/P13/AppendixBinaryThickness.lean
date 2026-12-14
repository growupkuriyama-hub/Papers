import P13.AppendixBinaryGrammarComplete

/-! Exact marked thickness for the binary semilattice example.
One marked pure block can be surrounded by cheap one-letter
blocks. A separate rule potential proves that nothing shorter
can use the long alternative. -/
namespace P13.AppendixBinary
open P11.FixedTyping P13.OriginalThickness

def bound (m n : ℕ) : ℕ := 2^m+2^n-1

theorem a_mark_extend {m n : ℕ} (r : (grammar m n).RuleName) {j i : ℕ}
    (hji : j ≤ i) (hi : i ≤ n) {u : List Bool}
    (hU : Uses (grammar m n) r [.inr (.inl ⟨j,Nat.lt_succ_of_le (hji.trans hi)⟩)] u) :
    ∃ w,Uses (grammar m n) r [.inr (.inl ⟨i,Nat.lt_succ_of_le hi⟩)] w ∧
      w.length+2^j=u.length+2^i := by
  induction i,hji using Nat.le_induction with
  | base => exact ⟨u,hU,rfl⟩
  | succ i hij ih =>
    have h' := Nat.le_of_succ_le hi
    obtain ⟨w,hW,hL⟩ := ih h' hU
    let t : Fin n := ⟨i,hi⟩
    refine ⟨w++List.replicate (2^i) true,
      Uses.singleton_body (legal (.inl t)) (hW.append_parse (parse_short m n i h')),?_⟩
    rw [List.length_append,List.length_replicate,pow_succ,Nat.mul_two]
    omega

theorem c_access {m n : ℕ} (a b : ℕ) (ha : a≤b) (hb : b≤m) :
    Access (grammar m n) (.inr ⟨b,Nat.lt_succ_of_le hb⟩)
      (.inr ⟨a,Nat.lt_succ_of_le (ha.trans hb)⟩) := by
  induction b,ha using Nat.le_induction with
  | base => exact .refl _
  | succ b h ih =>
    let j : Fin m := ⟨b,hb⟩
    have e : Edge (grammar m n) (.inr j.succ) (.inr j.castSucc) :=
      ⟨_,legal (.inr (.inr (.inr (.inl j)))),by simp⟩
    exact .step e (ih (Nat.le_of_succ_le hb))

theorem c_mark_to_a0 {m n : ℕ} (r : (grammar m n).RuleName) (j : Fin (m+1))
    {u : List Bool} (h : Uses (grammar m n) r [.inr (.inr j)] u) :
    ∃ w,Uses (grammar m n) r [.inr (.inl 0)] w ∧ w.length=2^m := by
  obtain ⟨w,hW⟩ := (c_access (m:=m) (n:=n) j.val m (Nat.le_of_lt_succ j.isLt) le_rfl).lift_used
    (all_productive m n) r ⟨u,h⟩
  have hL := singleton_meaning hW.to_parse
  change w=List.replicate (2^m) false at hL
  exact ⟨w,Uses.singleton_body (legal (.inr (.inr (.inl ())))) hW,by simp [hL]⟩

def startWord (m n : ℕ) (r : (grammar m n).RuleName) (w : List Bool) : Prop :=
  Uses (grammar m n) r [.inr (.inl (last n))] w

theorem every_rule_short (m n : ℕ) (r : (grammar m n).RuleName) :
    ∃ w,startWord m n r w ∧ w.length≤bound m n := by
  obtain ⟨t,he⟩ := rule_cases r.property
  have hr : (⟨rule t,legal t⟩ : (grammar m n).RuleName)=r := Subtype.ext he
  rw [←hr]
  let R : (grammar m n).RuleName := ⟨rule t,legal t⟩
  change ∃ w,startWord m n R w ∧ w.length≤bound m n
  have hk : 0<2^m := Nat.pow_pos (by decide)
  have small {j : ℕ} (hj : j≤n) {u : List Bool}
      (hU : Uses (grammar m n) R [.inr (.inl ⟨j,Nat.lt_succ_of_le hj⟩)] u)
      (hL : u.length≤2^j) :
      ∃ w,startWord m n R w ∧ w.length≤bound m n := by
    obtain ⟨w,hW,he⟩ := a_mark_extend R hj le_rfl hU
    exact ⟨w,hW,by unfold bound; omega⟩
  have long {u : List Bool} (hU : Uses (grammar m n) R [.inr (.inl 0)] u) (hL : u.length=2^m) :
      ∃ w,startWord m n R w ∧ w.length≤bound m n := by
    obtain ⟨w,hW,he⟩ := a_mark_extend R (Nat.zero_le n) le_rfl hU
    exact ⟨w,hW,by unfold bound; simp at he; omega⟩
  rcases t with (i|(_|(_|(j|_))))
  · have hi : i.val≤n := Nat.le_of_lt i.isLt
    have p := parse_short m n i.val hi
    have hm := uses_at_root R (p.append p)
    apply small i.isLt hm
    simp [List.length_replicate,pow_succ,Nat.mul_two]
  · exact small (Nat.zero_le n) (uses_at_root R (.letter .nil)) (Nat.le_refl _)
  · exact long (uses_at_root R (parseC m n m le_rfl)) List.length_replicate
  · have hj : j.val+1≤m := j.isLt
    have p := parseC m n j.val (Nat.le_of_lt j.isLt)
    have hU := uses_at_root R (p.append p)
    obtain ⟨w,hW,hL⟩ := c_mark_to_a0 R ⟨j.val+1,Nat.lt_succ_of_le hj⟩ hU
    exact long hW hL
  · obtain ⟨w,hW,hL⟩ := c_mark_to_a0 R 0 (uses_at_root R (.letter .nil))
    exact long hW hL

def minCost {m n : ℕ} : NT m n→ℕ
  | .inl i => 2^i.val
  | .inr j => 2^j.val

theorem viable_cost (m n : ℕ) : viable (grammar m n) minCost := by
  intro X ss hr
  obtain ⟨t,he⟩ := rule_cases hr
  have hX : (rule t).1=X := congrArg Prod.fst he
  have hR : (rule t).2=ss := congrArg Prod.snd he
  rw [←hX,←hR]
  rcases t with (i|(_|(_|(j|_)))) <;>
    simp [minCost,costPotential,rule,pow_succ,Nat.mul_two,last,Nat.one_le_pow]

theorem least_marked_thickness (m n T : ℕ) :
    RuleThickness (grammar m n) T ↔ bound m n≤T := by
  constructor
  · intro h
    let t : Tag m n := .inr (.inr (.inl ()))
    let r : (grammar m n).RuleName := ⟨rule t,legal t⟩
    obtain ⟨X,hX,w,hU,hL⟩ := h.2 r
    have hStart : X=.inl (last n) := Finset.mem_singleton.mp hX
    subst X
    have hK : 0<2^m := Nat.pow_pos (by decide)
    have hc : minCost r.val.1+(2^m-1)≤costPotential minCost r.val.2 := by
      change 1+(2^m-1)≤2^m+0
      omega
    have hp := mark_weight_lower (viable_cost m n) r hc hU
    change 2^n+0+(2^m-1)≤w.length at hp
    unfold bound
    omega
  · intro h
    refine ⟨(show 0<bound m n by
      have hm : 0<2^m := Nat.pow_pos (by decide)
      have hn : 0<2^n := Nat.pow_pos (by decide)
      unfold bound
      omega).trans_le h,fun r => ?_⟩
    obtain ⟨w,hW,hl⟩ := every_rule_short m n r
    exact ⟨_,Finset.mem_singleton_self _,w,hW,hl.trans h⟩

end P13.AppendixBinary
