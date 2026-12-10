import KuriyamaMathlib.Families.MarkObservation

/-! Paper 09 H_n. A label (j,false) denotes (E_j,1), while (j,true)
denotes (E_{j+1},zeta). There are exactly 2n labels, without unused
(E_0,zeta) or (E_n,1). -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

abbrev MarkNT (n : Nat) := Fin n × Bool

def markLevel {n : Nat} (A : MarkNT n) : Nat :=
  A.1.val + (if A.2 then 1 else 0)

theorem markNT_card (n : Nat) : Fintype.card (MarkNT n) = 2 * n := by
  simp [MarkNT, Nat.mul_comm]

theorem markLevel_le {n : Nat} (A : MarkNT n) : markLevel A ≤ n := by
  have ha := A.1.isLt
  unfold markLevel
  cases A.2 <;> simp <;> omega

theorem markLevel_unmarked_lt {n : Nat} (A : MarkNT n) (h : A.2 = false) :
    markLevel A < n := by
  simpa [markLevel, h] using A.1.isLt

theorem markLevel_marked_pos {n : Nat} (A : MarkNT n) (h : A.2 = true) :
    0 < markLevel A := by simp [markLevel, h]

theorem exists_markNT (n i : Nat) (b : Bool)
    (hi : i < n) (hb : b = true → 0 < i) :
    ∃ A : MarkNT n, markLevel A = i ∧ A.2 = b := by
  cases b with
  | false => exact ⟨(⟨i,hi⟩,false), by simp [markLevel], rfl⟩
  | true =>
    have hp := hb rfl
    refine ⟨(⟨i-1,by omega⟩,true), ?_,rfl⟩
    simp [markLevel] <;> omega

theorem Tree.marked_pos {i : Nat} (t : Tree i) (h : t.marked = true) :
    0 < i := by
  cases t with
  | leaf => simp [Tree.marked] at h
  | unary t => omega
  | binary l r => omega

def markRules (n : Nat) : MixedRules (MarkNT n) Letter :=
  fun A rhs =>
    (markLevel A = 0 ∧ A.2 = false ∧ rhs = [Sum.inr Letter.leaf]) ∨
    (∃ B : MarkNT n, markLevel A = markLevel B + 1 ∧ A.2 = true ∧
      rhs = [Sum.inr unaryOpen, Sum.inl B, Sum.inr unaryClose]) ∨
    (∃ B C : MarkNT n, markLevel A = markLevel B + 1 ∧
      markLevel A = markLevel C + 1 ∧ A.2 = (B.2 || C.2) ∧
      rhs = [Sum.inr binaryOpen, Sum.inl B, Sum.inl C, Sum.inr binaryClose])

def markFamily {n : Nat} (A : MarkNT n) : Set (Word Letter) :=
  {w | ∃ t : Tree (markLevel A), t.serialize = w ∧ t.marked = A.2}

theorem markFamily_eq_fiber {n : Nat} (A : MarkNT n) :
    markFamily A = fullLanguage (markLevel A) ∩ fiber markObs (some A.2) :=
  (fullLanguage_mark_fiber (markLevel A) A.2).symm

theorem markRules_rhs_bound (n : Nat) (A : MarkNT n)
    (rhs : List (MixedSymbol (MarkNT n) Letter)) (h : markRules n A rhs) :
    rhs.length ≤ 4 := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> simp

theorem markRules_closed (n : Nat) : GrammarClosed (markRules n) markFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  rcases hr with ⟨hA,hb,rfl⟩ | ⟨B,hAB,hb,rfl⟩ | ⟨B,C,hAB,hAC,hb,rfl⟩
  · rcases hw with ⟨tail,rfl,ht⟩
    have he : tail = [] := ht
    subst tail
    change ∃ t : Tree (markLevel A), t.serialize = [Letter.leaf] ∧ t.marked = A.2
    rw [hA,hb]
    exact ⟨Tree.leaf,rfl,rfl⟩
  · rcases hw with ⟨tail,rfl,ht⟩
    rcases ht with ⟨x,r,rfl,hx,hr⟩
    rcases hr with ⟨e,rfl,he⟩
    have he' : e = [] := he
    subst e
    obtain ⟨t,rfl,hm⟩ := hx
    change ∃ t' : Tree (markLevel A),
      t'.serialize = unaryOpen :: (t.serialize ++ [unaryClose]) ∧ t'.marked = A.2
    rw [hAB,hb]
    exact ⟨Tree.unary t,rfl,rfl⟩
  · rcases hw with ⟨tail,rfl,ht⟩
    rcases ht with ⟨x,t,rfl,hx,ht⟩
    rcases ht with ⟨y,r,rfl,hy,hr⟩
    rcases hr with ⟨e,rfl,he⟩
    have he' : e = [] := he
    subst e
    obtain ⟨l,rfl,hl⟩ := hx
    obtain ⟨r,rfl,hr⟩ := hy
    have hBC : markLevel B = markLevel C := by omega
    -- Transport only the right child's height, preserving its yield and mark.
    have htransport : ∀ {i j : Nat} (he : i = j) (t : Tree j),
        ∃ t' : Tree i, t'.serialize = t.serialize ∧ t'.marked = t.marked := by
      intro i j he t
      subst j
      exact ⟨t,rfl,rfl⟩
    obtain ⟨r',hser,hmark⟩ := htransport hBC r
    change ∃ t' : Tree (markLevel A),
      t'.serialize = binaryOpen :: (l.serialize ++ (r.serialize ++ [binaryClose])) ∧
        t'.marked = A.2
    rw [hAB]
    refine ⟨Tree.binary l r', ?_, ?_⟩
    · simp [Tree.serialize, hser, List.append_assoc]
    · rw [Tree.marked, hl, hmark, hr, hb]

theorem tree_mem_markRules (n : Nat) {i : Nat} (t : Tree i) :
    ∀ A : MarkNT n, markLevel A = i → t.marked = A.2 →
      t.serialize ∈ LeastClosedLanguage (markRules n) A := by
  induction t with
  | leaf =>
    intro A hA hb
    apply leastClosed_closed (markRules n) A
    exact ⟨[Sum.inr Letter.leaf], Or.inl ⟨hA,hb.symm,rfl⟩, ⟨[],rfl,rfl⟩⟩
  | @unary i t ih =>
    intro A hA hb
    have hi : i < n := by have h := markLevel_le A; omega
    obtain ⟨B,hB,hbB⟩ := exists_markNT n i t.marked hi t.marked_pos
    have ht := ih B hB hbB.symm
    have hAB : markLevel A = markLevel B + 1 := by omega
    apply leastClosed_closed (markRules n) A
    refine ⟨[Sum.inr unaryOpen, Sum.inl B, Sum.inr unaryClose],
      Or.inr (Or.inl ⟨B,hAB,hb.symm,rfl⟩), ?_⟩
    exact ⟨t.serialize ++ [unaryClose],rfl,t.serialize,[unaryClose],
      rfl,ht,[],rfl,rfl⟩
  | @binary i l r ihl ihr =>
    intro A hA hb
    have hi : i < n := by have h := markLevel_le A; omega
    obtain ⟨B,hB,hbB⟩ := exists_markNT n i l.marked hi l.marked_pos
    obtain ⟨C,hC,hbC⟩ := exists_markNT n i r.marked hi r.marked_pos
    have hl := ihl B hB hbB.symm
    have hr := ihr C hC hbC.symm
    have hAB : markLevel A = markLevel B + 1 := by omega
    have hAC : markLevel A = markLevel C + 1 := by omega
    have hmark : A.2 = (B.2 || C.2) := by
      rw [hbB,hbC]
      exact hb.symm
    apply leastClosed_closed (markRules n) A
    refine ⟨[Sum.inr binaryOpen, Sum.inl B, Sum.inl C, Sum.inr binaryClose],
      Or.inr (Or.inr ⟨B,C,hAB,hAC,hmark,rfl⟩), ?_⟩
    refine ⟨l.serialize ++ r.serialize ++ [binaryClose],rfl,
      l.serialize,r.serialize ++ [binaryClose],?_,hl,
      r.serialize,[binaryClose],rfl,hr,[],rfl,rfl⟩
    exact List.append_assoc _ _ _

theorem markRules_yield (n : Nat) (A : MarkNT n) :
    LeastClosedLanguage (markRules n) A = markFamily A := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (markRules_closed n) A
  · rintro w ⟨t,rfl,ht⟩
    exact tree_mem_markRules n t A rfl ht

def markedStart (k : Nat) : MarkNT (k + 1) := (Fin.last k,true)

theorem markedStart_level (k : Nat) : markLevel (markedStart k) = k + 1 := rfl

theorem markRules_initial_language (k : Nat) :
    grammarLanguage (markRules (k+1)) {markedStart k} = deletedLanguage (k+1) := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    have he : A = markedStart k := hA
    subst A
    rw [markRules_yield, markFamily_eq_fiber, markedStart_level] at hw
    change w ∈ fullLanguage (k+1) ∩ fiber markObs (some true) at hw
    rw [marked_fiber] at hw
    exact hw
  · intro hw
    refine ⟨markedStart k, by simp, ?_⟩
    rw [markRules_yield,markFamily_eq_fiber,markedStart_level]
    change w ∈ fullLanguage (k+1) ∩ fiber markObs (some true)
    rw [marked_fiber]
    exact hw

end KuriyamaMathlib.BracketedDoubling
