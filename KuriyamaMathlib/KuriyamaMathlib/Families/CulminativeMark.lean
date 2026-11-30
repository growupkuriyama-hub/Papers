import KuriyamaMathlib.Families.BracketedEnumeration

/-! Paper 09 prop:culminative: first, the exact one-mark language
and its minimum word length. Grammar presentation and arbitrary
frame/exemplar lower bounds are subsequent obligations. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def Tree.markCount : {n : Nat} → Tree n → Nat
  | _, .leaf => 0
  | _, .unary t => t.markCount+1
  | _, .binary l r => l.markCount+r.markCount

def oneMarkLanguage (n : Nat) : Set (Word Letter) :=
  {w | ∃ t : Tree n, t.serialize=w ∧ t.markCount=1}

theorem Tree.markCount_serialize {n : Nat} (t : Tree n) :
    t.serialize.count unaryOpen=t.markCount := by
  induction t with
  | leaf => rfl
  | unary t ih => simp [Tree.serialize,Tree.markCount,List.count_append,ih,Nat.add_comm]
  | binary l r ihl ihr =>
    simp [Tree.serialize,Tree.markCount,List.count_append,ihl,ihr]

theorem oneMarkLanguage_iff (n : Nat) (w : Word Letter) :
    w∈oneMarkLanguage n ↔ w∈fullLanguage n ∧ w.count unaryOpen=1 := by
  constructor
  · rintro ⟨t,rfl,h⟩
    exact ⟨⟨t,rfl⟩,t.markCount_serialize.trans h⟩
  · rintro ⟨⟨t,rfl⟩,h⟩
    exact ⟨t,rfl,t.markCount_serialize.symm.trans h⟩

theorem Tree.zero_mark_serialize {n : Nat} (t : Tree n)
    (h : t.markCount=0) : t.serialize=cleanWord n := by
  induction t with
  | leaf => rfl
  | unary t ih => simp [Tree.markCount] at h
  | @binary n l r ihl ihr =>
    change l.markCount+r.markCount=0 at h
    rw [Tree.serialize,cleanWord_succ,ihl (by omega),ihr (by omega)]

theorem Tree.one_mark_length_twice {n : Nat} (t : Tree n)
    (h : t.markCount=1) : 3*2^n ≤ 2*t.serialize.length := by
  induction t with
  | leaf => simp [Tree.markCount] at h
  | @unary n t ih =>
    change t.markCount+1=1 at h
    rw [Tree.serialize,t.zero_mark_serialize (by omega)]
    simp only [List.length_append,List.length_singleton,cleanWord_length,pow_succ]
    have hp : 1≤2^n := Nat.one_le_pow _ _ (by decide)
    omega
  | @binary n l r ihl ihr =>
    change l.markCount+r.markCount=1 at h
    simp only [Tree.serialize,List.length_append,List.length_singleton,pow_succ]
    by_cases hl : l.markCount=1
    · have hmin := ihl hl
      rw [r.zero_mark_serialize (by omega),cleanWord_length]
      have hp : 1≤2^n := Nat.one_le_pow _ _ (by decide)
      omega
    · have hmin := ihr (by omega)
      rw [l.zero_mark_serialize (by omega),cleanWord_length]
      have hp : 1≤2^n := Nat.one_le_pow _ _ (by decide)
      omega

theorem oneMarkLanguage_length_lower (n : Nat) (w : Word Letter)
    (hw : w∈oneMarkLanguage (n+1)) : 3*2^n≤w.length := by
  obtain ⟨t,rfl,ht⟩ := hw
  have h := t.one_mark_length_twice ht
  rw [pow_succ] at h
  omega

theorem cleanTree_markCount (n : Nat) : (cleanTree n).markCount=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cleanTree,Tree.markCount,ih]

theorem oneMarkLanguage_minimum (n : Nat) :
    ∃ w∈oneMarkLanguage (n+1), w.length=3*2^n := by
  refine ⟨(Tree.unary (cleanTree n)).serialize,
    ⟨Tree.unary (cleanTree n),rfl,by simp [Tree.markCount,cleanTree_markCount]⟩,?_⟩
  change ([unaryOpen]++cleanWord n++[unaryClose]).length=3*2^n
  simp only [List.length_append,List.length_singleton,cleanWord_length]
  have hp : 1≤2^n := Nat.one_le_pow _ _ (by decide)
  omega

end KuriyamaMathlib.BracketedDoubling
