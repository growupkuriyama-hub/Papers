import P13.MeteredTaggedEquality
import P13.MeteredPaidLabelQuery
import P13.NativeGrammarCharge
import P13.NativeLearnerCoverage

/-! Wire the explicit production roster to the metered parser. In
particular, the parser is not given a separately computed catalogue:
the actual output list is bundled into the grammar with a no-duplicate
certificate. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork P13.Lower
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.Candidates.Metered
open P13.MCFG.QueryChart
variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance compileQueryWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

variable (bs K : List (Word A)) (s : PosWord A→ₙ* S) (red : Word A→Work (Word A))
variable (hf : 0<f) (rows : RowProgram A f) (R : ℕ)

def compiledRoster : Work (List (TaggedRule bs.toFinset f)) :=
  (compiledRaw bs s red K hf rows R).thenDo (P13.MeteredDedup.dedup (compareTagged bs.toFinset))

theorem compiledRoster_nodup : (compiledRoster bs K s red hf rows R).value.Nodup :=
  P13.MeteredDedup.nodup _ (compareTagged_exact bs.toFinset) _

theorem compiledRoster_exact (M : RowSource A f)
    (hM : ∀ r src dst (p : Operation A r src dst),p∈(rows r src dst).value ↔ p.val.body∈M r src dst)
    (q : TaggedRule bs.toFinset f) :
    q∈(compiledRoster bs K s red hf rows R).value ↔
      q∈compiledTable bs.toFinset s (fun w => (red w).value) K.toFinset hf M R := by
  rw [compiledRoster,Work.thenDo,P13.MeteredDedup.mem_same _ (compareTagged_exact bs.toFinset)]
  exact compiledRaw_exact bs s red K hf rows M hM R q

def bundleTable (B : Finset (Word A)) (tb : Finset (TaggedRule B f)) :
    CountedMCFG A (Label B f) :=
  { grammar := {
      fan := fan B
      fan_pos := fan_pos B
      rules := fun X => {r | (⟨X,r⟩ : TaggedRule B f)∈tb} }
    start := start B
    rootFan := rfl
    ruleTable := tb
    exactRules _ := Iff.rfl }

def bundle (B : Finset (Word A)) (rs : List (TaggedRule B f)) (hn : rs.Nodup) :
    CountedMCFG A (Label B f) :=
  bundleTable B ⟨(rs : Multiset _),Multiset.coe_nodup.mpr hn⟩

theorem bundle_eq (B : Finset (Word A)) (data : Finset (Word A)) (c : Word A→Word A)
    (M : RowSource A f) (rs : List (TaggedRule B f)) (hn : rs.Nodup)
    (h : ∀ q,q∈rs ↔ q∈compiledTable B s c data hf M R) :
    bundle B rs hn=compiled B s c data hf M R := by
  have hTable : (⟨(rs : Multiset _),Multiset.coe_nodup.mpr hn⟩ : Finset (TaggedRule B f))=compiledTable B s c data hf M R :=
    Finset.ext (fun q => h q)
  exact congrArg (bundleTable B) hTable

def labelCap (f B : ℕ) := 1+f*(B+1)^f

def compileQuery (w : Word A) : Work Bool :=
  let rs := compiledRoster bs K s red hf rows R
  let G := bundle bs.toFinset rs.value (compiledRoster_nodup bs K s red hf rows R)
  letI := labelDecidableEq (f:=f) bs.toFinset
  letI := labelFintype (f:=f) bs.toFinset
  let e := any (fun v => wordCmp v 1) K
  let q := paidQuery G w (compareLabel bs.toFinset) rs.value f (labelCap f bs.length) e.value
  ⟨q.value,rs.steps+e.steps+q.steps+bs.length+2⟩

theorem compileQuery_correct (M : RowSource A f)
    (hM : ∀ r src dst (p : Operation A r src dst),p∈(rows r src dst).value ↔ p.val.body∈M r src dst)
    (w : Word A) :
    (compileQuery bs K s red hf rows R w).value=true ↔
      w∈(compiled bs.toFinset s (fun w => (red w).value) K.toFinset hf M R).lang ∨ (w=1 ∧ 1∈K) := by
  let rs := (compiledRoster bs K s red hf rows R).value
  let hn := compiledRoster_nodup bs K s red hf rows R
  let G := bundle bs.toFinset rs hn
  letI := labelDecidableEq (f:=f) bs.toFinset
  letI := labelFintype (f:=f) bs.toFinset
  have hlabel : Fintype.card (Label bs.toFinset f)≤labelCap f bs.length :=
    (label_count bs.toFinset).trans (Nat.add_le_add_left (Nat.mul_le_mul_left f
      (Nat.pow_le_pow_left (Nat.add_le_add_right (List.toFinset_card_le bs) 1) _)) 1)
  let e := any (fun v => wordCmp v 1) K
  have he : e.value=true ↔ (1 : Word A)∈K := by
    simp only [e,any_spec,wordCmp_exact]
    exact ⟨fun ⟨v,hv,he⟩ => he ▸ hv,fun h => ⟨1,h,rfl⟩⟩
  have h := paidQuery_correct G w (compareLabel bs.toFinset) (compareLabel_exact bs.toFinset)
    rs (fun r => Iff.rfl) f (labelCap f bs.length) (fan_le bs.toFinset hf) hlabel e.value
  have hG : G=compiled bs.toFinset s (fun w => (red w).value) K.toFinset hf M R :=
    bundle_eq s hf R bs.toFinset K.toFinset (fun w => (red w).value) M rs hn
      (compiledRoster_exact bs K s red hf rows R M hM)
  change (paidQuery G w (compareLabel bs.toFinset) rs f (labelCap f bs.length) e.value).value=true ↔ _
  rw [h,hG,he]

def ruleBound (f R D : ℕ) := 3+R+D+f*R

theorem compiledWordBound (M : RowSource A f) (w : TaggedRule bs.toFinset f)
    (h : w∈compiledTable bs.toFinset s (fun a => (red a).value) K.toFinset hf M R)
    (keep : ∀ w,(red w).value.length=w.length) :
    symbolCount bs.toFinset w ≤ ruleBound f R (mass K) := by
  have hOld := compiled_rule_cost bs.toFinset s (fun a => (red a).value) K.toFinset hf M R h keep
  have hMax : maximumLength K.toFinset≤mass K := by
    rw [maximumLength]
    exact Finset.sup_le (fun w hw => member_length_le_mass (List.mem_toFinset.mp hw))
  have hL := P13.IntervalMerge.variable_letter_count (List.ofFn w.2.template.body).flatten
  change _≤3+R+maximumLength K.toFinset+f*R at hOld
  unfold P13.MCFG.FanOne.ruleCost at hOld
  unfold ruleBound symbolCount
  omega

def packedBudget (f R B D L N U V : ℕ) :=
  compiledRawBudget R U V B D N+
    P13.MeteredDedup.debit ((R+1)*V+D+B) (taggedBudget f L (max 1 R) (ruleBound f R D))+1

theorem compiledRoster_steps (M : RowSource A f)
    (hM : ∀ r src dst (p : Operation A r src dst),p∈(rows r src dst).value ↔ p.val.body∈M r src dst)
    (keep : ∀ w,(red w).value.length=w.length) (B L N U V : ℕ)
    (hR : ∀ r≤R,(fromRank s red bs K rows r).steps≤U ∧
      (fromRank s red bs K rows r).value.length≤V)
    (hB : bs.length≤B) (hL : ∀ w∈bs,w.length≤L)
    (hN : ∀ w,w.length≤L → (red w).steps≤N) :
    (compiledRoster bs K s red hf rows R).steps≤packedBudget f R B (mass K) L N U V := by
  let xs := (compiledRaw bs s red K hf rows R).value
  let D := mass K
  let T := max 1 R
  let W := ruleBound f R D
  let C := taggedBudget f L T W
  obtain ⟨hs,hl⟩ := compiledRaw_bounds bs s red K hf rows R U V B L N hR hB hL hN
  have hMem (x : TaggedRule bs.toFinset f) (hx : x∈xs) : x.2.rank≤T ∧ symbolCount bs.toFinset x≤W := by
    have h := (compiledRaw_exact bs s red K hf rows M hM R x).mp hx
    exact ⟨syntax_rank bs.toFinset s (fun w => (red w).value) K.toFinset hf M R x.1 x.2 h,
      compiledWordBound bs K s red hf R M x h keep⟩
  have hEq (x : TaggedRule bs.toFinset f) (hx : x∈xs) (y : TaggedRule bs.toFinset f) (hy : y∈xs) :
      (compareTagged bs.toFinset x y).steps≤C :=
    compareTagged_steps bs.toFinset x y hf L T W (fun _ h => hL _ (List.mem_toFinset.mp h))
      (hMem x hx).1 (hMem y hy).1 (hMem x hx).2 (hMem y hy).2
  have hD := P13.MeteredDedup.work_le (compareTagged bs.toFinset) (compareTagged_exact bs.toFinset) xs C hEq
  have hK : P13.MeteredDedup.debit xs.length C≤P13.MeteredDedup.debit ((R+1)*V+D+B) C := by
    unfold P13.MeteredDedup.debit
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)) 1
  exact Nat.add_le_add_right (Nat.add_le_add hs (hD.trans hK)) 1

private theorem materializeBudget_g_mono {g g' n f R k : ℕ} (hg : g≤g') :
    paidMaterializeBudget g n f R k≤paidMaterializeBudget g' n f R k := by
  unfold paidMaterializeBudget buildRuleBudget testCost cacheBudget P13.MeteredDedup.debit
  gcongr

private theorem runBudget_g_mono {g g' n f R k ell : ℕ} (hg : g≤g') :
    paidRunBudget g n f R k ell≤paidRunBudget g' n f R k ell := by
  unfold paidRunBudget
  gcongr

def compilerSize (f R B D V : ℕ) :=
  labelCap f B+((R+1)*V+D+B)*ruleBound f R D

theorem compileQuery_steps (M : RowSource A f)
    (hM : ∀ r src dst (p : Operation A r src dst),p∈(rows r src dst).value ↔ p.val.body∈M r src dst)
    (keep : ∀ w,(red w).value.length=w.length) (B L N U V : ℕ)
    (hR : ∀ r≤R,(fromRank s red bs K rows r).steps≤U ∧
      (fromRank s red bs K rows r).value.length≤V)
    (hB : bs.length≤B) (hL : ∀ w∈bs,w.length≤L)
    (hN : ∀ w,w.length≤L → (red w).steps≤N) (w : Word A) :
    let D := mass K
    let g := compilerSize f R B D V
    let k := labelBudget f L
    let qR := max 1 R
    let ell := labelCap f bs.length
    (compileQuery bs K s red hf rows R w).steps≤packedBudget f R B D L N U V+
      (1+D*2)+(paidMaterializeBudget g w.length f qR k+
      (paidRunBudget g w.length f qR k ell+setupBudget ell w.length f)+1)+B+2 := by
  let ro := compiledRoster bs K s red hf rows R
  let rs := ro.value
  let hn := compiledRoster_nodup bs K s red hf rows R
  let G := bundle bs.toFinset rs hn
  letI := labelDecidableEq (f:=f) bs.toFinset
  letI := labelFintype (f:=f) bs.toFinset
  let D := mass K
  let g := compilerSize f R B D V
  let k := labelBudget f L
  let ell := labelCap f bs.length
  let qR := max 1 R
  let e := any (fun v => wordCmp v 1) K
  have hlabel : Fintype.card (Label bs.toFinset f)≤ell :=
    (label_count bs.toFinset).trans (Nat.add_le_add_left (Nat.mul_le_mul_left f
      (Nat.pow_le_pow_left (Nat.add_le_add_right (List.toFinset_card_le bs) 1) _)) 1)
  have hG : G=compiled bs.toFinset s (fun w => (red w).value) K.toFinset hf M R :=
    bundle_eq s hf R bs.toFinset K.toFinset (fun w => (red w).value) M rs hn
      (compiledRoster_exact bs K s red hf rows R M hM)
  have hRR : G.RuleRankLE qR := by
    rw [hG]
    exact syntax_rank bs.toFinset s (fun w => (red w).value) K.toFinset hf M R
  have hQ := paidQuery_steps G w (compareLabel bs.toFinset) (compareLabel_exact bs.toFinset)
    rs hn (fun r => Iff.rfl) f qR k ell (fan_le bs.toFinset hf) hRR hlabel
    (fun a b => compareLabel_steps bs.toFinset a b hf L (fun c h => hL c (List.mem_toFinset.mp h))) e.value
  have hSymbols : (compiledTable bs.toFinset s (fun w => (red w).value) K.toFinset hf M R).card≤(R+1)*V+D+B := by
    let raw := (compiledRaw bs s red K hf rows R).value
    have h := (compiledRaw_bounds bs s red K hf rows R U V B L N hR hB hL hN).2
    have ht : raw.toFinset=compiledTable bs.toFinset s (fun w => (red w).value) K.toFinset hf M R := by
      ext x
      rw [List.mem_toFinset]
      exact compiledRaw_exact bs s red K hf rows M hM R x
    rw [←ht]
    exact (List.toFinset_card_le raw).trans h
  have hMax : maximumLength K.toFinset≤D := by
    rw [maximumLength]
    exact Finset.sup_le (fun w hw => member_length_le_mass (List.mem_toFinset.mp hw))
  have hSz : G.g≤g := by
    rw [hG]
    apply (compiled_size bs.toFinset s (fun w => (red w).value) K.toFinset hf M R keep _ hSymbols).trans
    change _≤compilerSize f R B D V
    unfold compilerSize labelCap ruleBound
    have hb : bs.toFinset.card≤B := (List.toFinset_card_le bs).trans hB
    apply Nat.add_le_add
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) _)) _
    · exact Nat.mul_le_mul_left _ (by omega)
  have hMono := Nat.add_le_add_right (Nat.add_le_add
    (materializeBudget_g_mono (n:=w.length) (f:=f) (R:=qR) (k:=k) hSz)
    (Nat.add_le_add_right (runBudget_g_mono (n:=w.length) (f:=f) (R:=qR) (k:=k) (ell:=ell) hSz) (setupBudget ell w.length f))) 1
  have hE : e.steps≤1+D*2 := by
    have h := any_steps (fun v => wordCmp v (1 : Word A)) K 1 (fun v _ => by
      change (eqWord v.toList []).steps≤1
      cases v.toList <;> exact Nat.le_refl 1)
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mass_length K)) 1)
  have hP := compiledRoster_steps bs K s red hf rows R M hM keep B L N U V hR hB hL hN
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hP hE) (hQ.trans hMono)) hB) 2

end P13.MCFG.TupleLearning.NativeLearner.Metered
