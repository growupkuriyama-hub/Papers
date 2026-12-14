import KuriyamaMathlib.Families.CulminativeMark
import KuriyamaMathlib.Families.MarkedRuleCount

/-! Exactly one mark: reuse the label set of H_n, but forbid unary
marked children and binary pairs of two marked children. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

def markNumber (b : Bool) : Nat := if b then 1 else 0

def oneMarkRules (n : Nat) : MixedRules (MarkNT n) Letter :=
  fun A rhs =>
    (markLevel A=0 ∧ A.2=false ∧ rhs=[Sum.inr Letter.leaf]) ∨
    (∃ B : MarkNT n, markLevel A=markLevel B+1 ∧ A.2=true ∧ B.2=false ∧
      rhs=[Sum.inr unaryOpen,Sum.inl B,Sum.inr unaryClose]) ∨
    (∃ B C : MarkNT n, markLevel A=markLevel B+1 ∧ markLevel A=markLevel C+1 ∧
      markNumber A.2=markNumber B.2+markNumber C.2 ∧
      rhs=[Sum.inr binaryOpen,Sum.inl B,Sum.inl C,Sum.inr binaryClose])

def oneMarkFamily {n : Nat} (A : MarkNT n) : Set (Word Letter) :=
  {w | ∃ t : Tree (markLevel A), t.serialize=w ∧ t.markCount=markNumber A.2}

theorem oneMarkRules_rhs_bound (n : Nat) (A : MarkNT n)
    (rhs : List (MixedSymbol (MarkNT n) Letter)) (h : oneMarkRules n A rhs) :
    rhs.length≤4 := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> simp

theorem oneMarkRules_closed (n : Nat) : GrammarClosed (oneMarkRules n) oneMarkFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  rcases hr with ⟨hA,hb,rfl⟩ | ⟨B,hAB,hb,hbB,rfl⟩ | ⟨B,C,hAB,hAC,hb,rfl⟩
  · rcases hw with ⟨tail,rfl,ht⟩
    have he : tail=[] := ht
    subst tail
    change ∃ t : Tree (markLevel A), t.serialize=[Letter.leaf] ∧ t.markCount=markNumber A.2
    rw [hA,hb]
    exact ⟨Tree.leaf,rfl,rfl⟩
  · rcases hw with ⟨tail,rfl,ht⟩
    rcases ht with ⟨x,r,rfl,hx,hr⟩
    rcases hr with ⟨e,rfl,he⟩
    have he' : e=[] := he
    subst e
    obtain ⟨t,rfl,hm⟩ := hx
    change ∃ t' : Tree (markLevel A),
      t'.serialize=unaryOpen::(t.serialize++[unaryClose]) ∧ t'.markCount=markNumber A.2
    rw [hAB,hb]
    exact ⟨Tree.unary t,rfl,by simp [Tree.markCount,hm,hbB,markNumber]⟩
  · rcases hw with ⟨tail,rfl,ht⟩
    rcases ht with ⟨x,t,rfl,hx,ht⟩
    rcases ht with ⟨y,r,rfl,hy,hr⟩
    rcases hr with ⟨e,rfl,he⟩
    have he' : e=[] := he
    subst e
    obtain ⟨l,rfl,hl⟩ := hx
    obtain ⟨r,rfl,hr⟩ := hy
    have hBC : markLevel B=markLevel C := by omega
    have htransport : ∀ {i j : Nat} (he : i=j) (t : Tree j),
        ∃ t' : Tree i, t'.serialize=t.serialize ∧ t'.markCount=t.markCount := by
      intro i j he t
      subst j
      exact ⟨t,rfl,rfl⟩
    obtain ⟨r',hser,hmark⟩ := htransport hBC r
    change ∃ t' : Tree (markLevel A),
      t'.serialize=binaryOpen::(l.serialize++(r.serialize++[binaryClose])) ∧
      t'.markCount=markNumber A.2
    rw [hAB]
    exact ⟨Tree.binary l r',by simp [Tree.serialize,hser,List.append_assoc],
      by rw [Tree.markCount,hl,hmark,hr,← hb]⟩

theorem markNumber_le (b : Bool) : markNumber b≤1 := by cases b <;> decide

theorem Tree.count_label {i : Nat} (t : Tree i) (h : t.markCount≤1) :
    ∃ b : Bool, t.markCount=markNumber b ∧ (b = true → 0 < i) := by
  by_cases hz : t.markCount=0
  · exact ⟨false,hz,by simp⟩
  · have hone : t.markCount = 1 := by omega
    refine ⟨true,hone,?_⟩
    intro _
    cases t with
    | leaf => exact False.elim (hz rfl)
    | unary t => omega
    | binary l r => omega

theorem tree_mem_oneMarkRules (n : Nat) {i : Nat} (t : Tree i) :
    ∀ A : MarkNT n, markLevel A=i → t.markCount=markNumber A.2 →
      t.serialize∈LeastClosedLanguage (oneMarkRules n) A := by
  induction t with
  | leaf =>
    intro A hA hb
    have hfalse : A.2=false := by
      cases he : A.2 <;> simp [Tree.markCount,markNumber,he] at hb ⊢
    apply leastClosed_closed (oneMarkRules n) A
    exact ⟨[Sum.inr Letter.leaf],Or.inl ⟨hA,hfalse,rfl⟩,⟨[],rfl,rfl⟩⟩
  | @unary i t ih =>
    intro A hA hb
    have hi : i<n := by have h := markLevel_le A; omega
    have hle := markNumber_le A.2
    change t.markCount+1=markNumber A.2 at hb
    have htrue : A.2=true := by cases he : A.2 <;> simp [markNumber,he] at hb ⊢
    have hz : t.markCount=0 := by omega
    obtain ⟨B,hB,hbB⟩ := exists_markNT n i false hi (by simp)
    have ht := ih B hB (by simpa [markNumber,hbB] using hz)
    apply leastClosed_closed (oneMarkRules n) A
    refine ⟨[Sum.inr unaryOpen,Sum.inl B,Sum.inr unaryClose],
      Or.inr (Or.inl ⟨B,by omega,htrue,hbB,rfl⟩),?_⟩
    exact ⟨t.serialize++[unaryClose],rfl,t.serialize,[unaryClose],
      rfl,ht,[],rfl,rfl⟩
  | @binary i l r ihl ihr =>
    intro A hA hb
    have hi : i<n := by have h := markLevel_le A; omega
    have hle := markNumber_le A.2
    change l.markCount+r.markCount=markNumber A.2 at hb
    obtain ⟨b,hb',hposb⟩ := l.count_label (by omega)
    obtain ⟨c,hc',hposc⟩ := r.count_label (by omega)
    obtain ⟨B,hB,hbB⟩ := exists_markNT n i b hi hposb
    obtain ⟨C,hC,hbC⟩ := exists_markNT n i c hi hposc
    have hl := ihl B hB (by rw [hbB]; exact hb')
    have hr := ihr C hC (by rw [hbC]; exact hc')
    have hm : markNumber A.2=markNumber B.2+markNumber C.2 := by
      rw [hbB,hbC,← hb',← hc',hb]
    apply leastClosed_closed (oneMarkRules n) A
    refine ⟨[Sum.inr binaryOpen,Sum.inl B,Sum.inl C,Sum.inr binaryClose],
      Or.inr (Or.inr ⟨B,C,by omega,by omega,hm,rfl⟩),?_⟩
    refine ⟨l.serialize++r.serialize++[binaryClose],rfl,l.serialize,
      r.serialize++[binaryClose],?_,hl,r.serialize,[binaryClose],rfl,hr,[],rfl,rfl⟩
    exact List.append_assoc _ _ _

theorem oneMarkRules_yield (n : Nat) (A : MarkNT n) :
    LeastClosedLanguage (oneMarkRules n) A=oneMarkFamily A := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (oneMarkRules_closed n) A
  · rintro w ⟨t,rfl,ht⟩
    exact tree_mem_oneMarkRules n t A rfl ht

theorem oneMarkRules_initial_language (k : Nat) :
    grammarLanguage (oneMarkRules (k+1)) {markedStart k}=oneMarkLanguage (k+1) := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    have he : A=markedStart k := hA
    subst A
    rw [oneMarkRules_yield] at hw
    exact hw
  · intro hw
    refine ⟨markedStart k,by simp,?_⟩
    rw [oneMarkRules_yield]
    exact hw

theorem oneMarkRules_clean_yield {n : Nat} (A : MarkNT n) (h : A.2=false) :
    LeastClosedLanguage (oneMarkRules n) A={cleanWord (markLevel A)} := by
  rw [oneMarkRules_yield]
  ext w
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact t.zero_mark_serialize (by simpa [h,markNumber] using ht)
  · intro hw
    have he : w=cleanWord (markLevel A) := hw
    subst w
    exact ⟨cleanTree _,rfl,by simp [cleanTree_markCount,h,markNumber]⟩

theorem oneMarkRules_marked_yield {n : Nat} (A : MarkNT n) (h : A.2=true) :
    LeastClosedLanguage (oneMarkRules n) A=oneMarkLanguage (markLevel A) := by
  rw [oneMarkRules_yield]
  simp [oneMarkFamily,oneMarkLanguage,markNumber,h]

end KuriyamaMathlib.BracketedDoubling
