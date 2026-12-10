import KuriyamaMathlib.Paper09.LnRefinements
import KuriyamaMathlib.Paper09.GeneralGap
import KuriyamaMathlib.Families.TreeMirror

/-! Manuscript rem:ideal-examples, the two instances of Prop ideal on G_n
(`levelRules h`, initial level `h`, which is S₀ removed and E_n initial).

(1) s_U with I = {ζ}: the contexts `unaryFrame (h-i)` (i < h) contain a mark,
so Prop ideal gives the s_U-typed strong 1-FCP presentation of M_n with those
contexts (Prop deletion-upper(b) up to useless nonterminals).

(2) t(w) = min(#◁(w), 2) with saturating addition and I = {2}: with the
contexts `unaryFrame (h-i)` (i ≤ h-2), `(⟦, u_{h-1}⟧)` (i = h-1) and `(ε,ε)`
(i = h), which give the strong 1-FCP of G_n for h ≥ 3, the words with at least
two marks receive a t-typed strong 1-FCP presentation with contexts of length
at most 2h+1. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

theorem levelRules_last_absent (h : Nat) (A : Fin (h+1))
    (rhs : List (MixedSymbol (Fin (h+1)) Letter)) (hr : levelRules h A rhs) :
    ∀ B ∈ ({Fin.last h} : Set (Fin (h+1))), Sum.inl B ∉ rhs := by
  intro B hB
  have hB' : B = Fin.last h := hB
  subst hB'
  rcases hr with ⟨_,rfl⟩ | ⟨C,hAC,rfl | rfl⟩
  · simp
  all_goals
    have hC : C ≠ Fin.last h := by
      intro he
      have := A.isLt
      have hv : C.val = h := by rw [he, Fin.val_last]
      omega
    simp [hC, Ne.symm hC]

/-! ### (1) s_U and I = {ζ} -/

def markWordObs : WordObservation Letter (Option Bool) where
  eval := markObs
  identity := none
  mul := markMul
  eval_nil := markObs_nil
  eval_append := markObs_append
  onto := by
    intro m
    rcases m with _ | ⟨_ | _⟩
    · exact ⟨[],markObs_nil⟩
    · exact ⟨[Letter.leaf],by decide⟩
    · exact ⟨[unaryOpen],by decide⟩

theorem markMul_true_mid (a c : Option Bool) : markMul (markMul a (some true)) c = some true := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases c with _ | ⟨_ | _⟩ <;> rfl

theorem markMul_true_left (b c : Option Bool) : markMul (markMul (some true) b) c = some true := by
  rcases b with _ | ⟨_ | _⟩ <;> rcases c with _ | ⟨_ | _⟩ <;> rfl

theorem markWordObs_ideal : TwoSidedIdeal markWordObs ({some true} : Set (Option Bool)) := by
  intro a b c hb
  have hb' : b = some true := hb
  subst hb'
  simp only [Set.mem_singleton_iff]
  exact markMul_true_mid a c

theorem markObs_open (x : Word Letter) : markObs (unaryOpen :: x) = some true := by
  simp [markObs, hasMark, markLetter]

theorem unaryFrame_succ_fst (k : Nat) :
    (unaryFrame (k+1)).1 = unaryOpen :: (unaryFrame k).1 := rfl

theorem markFrame_forces (h : Nat) (A : Fin (h+1))
    (hA : A ∉ ({Fin.last h} : Set (Fin (h+1)))) (c : Context Letter)
    (hc : c ∈ ({unaryFrame (h - A.val)} : Set (Context Letter))) :
    ForcesIdeal markWordObs ({some true} : Set (Option Bool)) c := by
  have hc' : c = unaryFrame (h - A.val) := hc
  subst hc'
  have hlt : A.val < h := by
    have h1 := A.isLt
    have h2 : A ≠ Fin.last h := hA
    have h3 : A.val ≠ h := fun he => h2 (Fin.ext (by simpa using he))
    omega
  obtain ⟨k,hk⟩ : ∃ k, h - A.val = k+1 := ⟨h - A.val - 1,by omega⟩
  intro b
  simp only [Set.mem_singleton_iff]
  rw [hk]
  change markMul (markMul (markObs (unaryFrame (k+1)).1) b) (markObs (unaryFrame (k+1)).2) =
    some true
  rw [unaryFrame_succ_fst, markObs_open]
  exact markMul_true_left _ _

theorem level_exact_frames (h : Nat) (A : Fin (h+1)) :
    LeastClosedLanguage (levelRules h) A =
      exemplars (grammarLanguage (levelRules h) {Fin.last h}) {unaryFrame (h - A.val)} := by
  rw [levelRules_language, levelRules_initial_language,
    level_frame h A.val (by have := A.isLt; omega)]

def markIdealRules (h : Nat) :=
  idealRules (levelRules h) {Fin.last h} markWordObs {some true}

def markIdealInitial (h : Nat) :=
  idealInitial (N := Fin (h+1)) {Fin.last h} ({some true} : Set (Option Bool))

theorem markIdeal_language (h : Nat) :
    grammarLanguage (markIdealRules h) (markIdealInitial h) = deletedLanguage h := by
  unfold markIdealRules markIdealInitial
  rw [ideal_language (levelRules h) {Fin.last h} markWordObs {some true}
    (levelRules_last_absent h), levelRules_initial_language, ← marked_fiber]
  ext w
  simp [idealLanguage, fiber, markWordObs]

/-- rem:ideal-examples, first instance. -/
theorem markIdeal_strong (h : Nat)
    (A : IdealNT ({Fin.last h} : Set (Fin (h+1))) ({some true} : Set (Option Bool))) :
    LeastClosedLanguage (markIdealRules h) A =
      exemplars (grammarLanguage (markIdealRules h) (markIdealInitial h))
        {unaryFrame (h - A.val.1.val)} ∩ fiber markObs A.val.2 :=
  ideal_frame_strong (levelRules h) {Fin.last h} markWordObs {some true}
    (fun B => {unaryFrame (h - B.val)}) (levelRules_last_absent h) markWordObs_ideal
    (markFrame_forces h) (level_exact_frames h) A

/-! ### (2) t(w) = min(#◁(w), 2) and I = {2} -/

def tEval (w : Word Letter) : Fin 3 := ⟨min (w.count unaryOpen) 2,by omega⟩

def tMul (a b : Fin 3) : Fin 3 := ⟨min (a.val + b.val) 2,by omega⟩

def tObs : WordObservation Letter (Fin 3) where
  eval := tEval
  identity := 0
  mul := tMul
  eval_nil := by decide
  eval_append := by
    intro x y
    apply Fin.ext
    show min ((x++y).count unaryOpen) 2 =
      min (min (x.count unaryOpen) 2 + min (y.count unaryOpen) 2) 2
    rw [List.count_append]
    omega
  onto := by
    intro m
    fin_cases m
    · exact ⟨[],by decide⟩
    · exact ⟨[unaryOpen],by decide⟩
    · exact ⟨[unaryOpen,unaryOpen],by decide⟩

theorem tMul_val (a b : Fin 3) : (tMul a b).val = min (a.val + b.val) 2 := rfl

theorem fin3_two : (2 : Fin 3).val = 2 := rfl

theorem tMul_two_right (a b : Fin 3) : tMul (tMul a b) 2 = 2 := by
  apply Fin.ext
  rw [tMul_val, tMul_val, fin3_two]
  omega

theorem tMul_two_left (b c : Fin 3) : tMul (tMul 2 b) c = 2 := by
  apply Fin.ext
  rw [tMul_val, tMul_val, fin3_two]
  omega

theorem tObs_ideal : TwoSidedIdeal tObs ({2} : Set (Fin 3)) := by
  intro a b c hb
  have hb' : b = 2 := hb
  subst hb'
  simp only [Set.mem_singleton_iff]
  change tMul (tMul a 2) c = 2
  apply Fin.ext
  rw [tMul_val, tMul_val, fin3_two]
  omega

theorem tEval_two_prefix (x : Word Letter) : tEval (unaryOpen :: unaryOpen :: x) = 2 := by
  have h := tObs.eval_append [unaryOpen,unaryOpen] x
  change tEval ([unaryOpen,unaryOpen] ++ x) = tMul (tEval [unaryOpen,unaryOpen]) (tEval x) at h
  have h2 : tEval [unaryOpen,unaryOpen] = 2 := by decide
  change tEval ([unaryOpen,unaryOpen] ++ x) = 2
  rw [h,h2]
  apply Fin.ext
  rw [tMul_val, fin3_two]
  omega

/-- The contexts of the second instance. -/
def tCtx (h : Nat) (A : Fin (h+1)) : Context Letter :=
  if A.val + 2 ≤ h then unaryFrame (h - A.val)
  else if A.val + 1 = h then ([binaryOpen], unaryWord (h-1) ++ [binaryClose])
  else ([],[])

theorem binary_frame (j : Nat) :
    exemplars (fullLanguage (j+1)) {([binaryOpen], unaryWord j ++ [binaryClose])} =
      fullLanguage j := by
  ext w
  constructor
  · intro hw
    obtain ⟨t,ht⟩ := hw _ (Set.mem_singleton _)
    cases t with
    | unary s => simp [Tree.serialize] at ht
    | binary l r =>
      have ht2 : (l.serialize ++ r.serialize) ++ [binaryClose] =
          (w ++ (unaryTree j).serialize) ++ [binaryClose] := by
        simpa [Tree.serialize, unaryWord, List.append_assoc] using ht
      have ht' := List.append_cancel_right ht2
      obtain ⟨_,_,hl⟩ := r.suffix_rigid (unaryTree j) l.serialize w ht'
      exact ⟨l,hl⟩
  · rintro ⟨t,rfl⟩ c hc
    have hc' : c = ([binaryOpen], unaryWord j ++ [binaryClose]) := hc
    subst hc'
    exact ⟨Tree.binary t (unaryTree j),by simp [Tree.serialize, unaryWord]⟩

theorem t_exact_frames (h : Nat) (A : Fin (h+1)) :
    LeastClosedLanguage (levelRules h) A =
      exemplars (grammarLanguage (levelRules h) {Fin.last h}) {tCtx h A} := by
  rw [levelRules_language, levelRules_initial_language]
  have hA := A.isLt
  unfold tCtx
  split_ifs with h1 h2
  · rw [level_frame h A.val (by omega)]
  · obtain ⟨j,hj⟩ : ∃ j, h = j+1 := ⟨h-1,by omega⟩
    subst hj
    have hAj : A.val = j := by omega
    rw [hAj, show j + 1 - 1 = j by omega, binary_frame]
  · have hAh : A.val = h := by omega
    have := level_frame h h le_rfl
    rw [Nat.sub_self] at this
    rw [hAh]
    exact this.symm

theorem t_forces (h : Nat) (h3 : 3 ≤ h) (A : Fin (h+1))
    (hA : A ∉ ({Fin.last h} : Set (Fin (h+1)))) (c : Context Letter)
    (hc : c ∈ ({tCtx h A} : Set (Context Letter))) :
    ForcesIdeal tObs ({2} : Set (Fin 3)) c := by
  have hc' : c = tCtx h A := hc
  subst hc'
  have hlt : A.val < h := by
    have h1 := A.isLt
    have h2 : A ≠ Fin.last h := hA
    have h3 : A.val ≠ h := fun he => h2 (Fin.ext (by simpa using he))
    omega
  intro b
  simp only [Set.mem_singleton_iff]
  unfold tCtx
  split_ifs with h1 h2
  · obtain ⟨k,hk⟩ : ∃ k, h - A.val = k+1+1 := ⟨h - A.val - 2,by omega⟩
    rw [hk]
    change tMul (tMul (tEval (unaryFrame (k+1+1)).1) b) (tEval (unaryFrame (k+1+1)).2) = 2
    rw [unaryFrame_succ_fst, unaryFrame_succ_fst, tEval_two_prefix]
    exact tMul_two_left _ _
  · obtain ⟨j,hj⟩ : ∃ j, h - 1 = j+1+1 := ⟨h - 3,by omega⟩
    rw [hj]
    change tMul (tMul (tEval [binaryOpen]) b) (tEval (unaryWord (j+1+1) ++ [binaryClose])) = 2
    have hw : unaryWord (j+1+1) ++ [binaryClose] =
        unaryOpen :: unaryOpen :: (unaryWord j ++ [unaryClose] ++ [unaryClose] ++ [binaryClose]) := by
      simp [unaryWord_succ]
    rw [hw, tEval_two_prefix]
    exact tMul_two_right _ _
  · exfalso
    omega

theorem tCtx_length (h : Nat) (A : Fin (h+1)) :
    (tCtx h A).1.length + (tCtx h A).2.length ≤ 2*h+1 := by
  have hA := A.isLt
  unfold tCtx
  split_ifs with h1 h2
  · rw [unaryFrame_length]
    omega
  · simp only [List.length_singleton, List.length_append, unaryWord_length]
    omega
  · simp

def tIdealRules (h : Nat) :=
  idealRules (levelRules h) {Fin.last h} tObs {2}

def tIdealInitial (h : Nat) :=
  idealInitial (N := Fin (h+1)) {Fin.last h} ({2} : Set (Fin 3))

theorem tIdeal_language (h : Nat) :
    grammarLanguage (tIdealRules h) (tIdealInitial h) =
      idealLanguage tObs {2} (fullLanguage h) := by
  unfold tIdealRules tIdealInitial
  rw [ideal_language (levelRules h) {Fin.last h} tObs {2} (levelRules_last_absent h),
    levelRules_initial_language]

/-- rem:ideal-examples, second instance (h ≥ 3). -/
theorem tIdeal_strong (h : Nat) (h3 : 3 ≤ h)
    (A : IdealNT ({Fin.last h} : Set (Fin (h+1))) ({2} : Set (Fin 3))) :
    LeastClosedLanguage (tIdealRules h) A =
      exemplars (grammarLanguage (tIdealRules h) (tIdealInitial h))
        {tCtx h A.val.1} ∩ fiber tEval A.val.2 :=
  ideal_frame_strong (levelRules h) {Fin.last h} tObs {2}
    (fun B => {tCtx h B}) (levelRules_last_absent h) tObs_ideal
    (t_forces h h3) (t_exact_frames h) A

end KuriyamaMathlib.BracketedDoubling
