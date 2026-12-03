import KuriyamaMathlib.Families.WeakFCPWitness
import KuriyamaMathlib.CFG.AbsorbingRestriction

/-! Transfer the old-language finite-frame obstruction to the
new-letter indicator. The language-specific KY2017 Lemma 13
hypotheses are explicit, not axioms. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem V_no_dollar {w : Word Letter} (hw : w∈V) : dollar∉w := by
  intro h
  rcases hw dollar h with h | h | h <;> cases h

theorem L1at_no_dollar {w : Word Letter} (hw : w∈L1at) : dollar∉w := by
  obtain ⟨v,hv,rfl⟩ := hw
  have h := V_no_dollar hv
  have he : dollar ∉ (eraseHash v).reverse := by
    intro hm
    exact h (List.mem_filter.mp (List.mem_reverse.mp hm)).1
  simp [List.mem_append,h,he]

theorem dollar_context_plain (K : Set (Word Letter))
    (hK : ∃ w∈K, dollar∈w) (c : Context Letter) (hc : c∈frames Lplus K) :
    Plain c.1 ∧ Plain c.2 := by
  obtain ⟨w,hw,hd⟩ := hK
  have hm : dollar∈c.1++w++c.2 := by simp [List.mem_append,hd]
  have hh := hc w hw
  rcases hh with hh | hh
  · have hp := Lprime_plain hh
    exact ⟨fun h => hp (by simp [List.mem_append,h]),
      fun h => hp (by simp [List.mem_append,h])⟩
  · exact False.elim (L1at_no_dollar hh hm)

theorem old_context_plain (K : Set (Word Letter))
    (hne : K.Nonempty) (c : Context Letter) (hc : c∈frames Lprime K) :
    Plain c.1 ∧ Plain c.2 := by
  obtain ⟨w,hw⟩ := hne
  have hp := Lprime_plain (hc w hw)
  exact ⟨fun h => hp (by simp [List.mem_append,h]),
    fun h => hp (by simp [List.mem_append,h])⟩

theorem dollar_closure_agreement (K : Set (Word Letter))
    (hK : ∀ w∈K, Plain w) (hd : ∃ w∈K, dollar∈w) :
    frames Lprime K=frames Lplus K ∧
      ∀ w, Plain w → (w∈closure Lprime K ↔ w∈closure Lplus K) := by
  apply closure_extension_agreement Lprime Lplus K Plain
    (fun c => Plain c.1 ∧ Plain c.2) hK
  · intro w hw
    exact (Lplus_plain_iff w hw).symm
  · intro c hc w hw
    exact (plain_append _ _).mpr ⟨(plain_append _ _).mpr ⟨hc.1,hw⟩,hc.2⟩
  · intro c hc
    obtain ⟨w,hw,_⟩ := hd
    exact old_context_plain K ⟨w,hw⟩ c hc
  · exact dollar_context_plain K hd

def indicator (w : Word Letter) : Option Bool :=
  if w=[] then none else some (w.any (· == atSign))

def indicatorMul : Option Bool → Option Bool → Option Bool
  | none, x => x
  | some x, none => some x
  | some x, some y => some (x || y)

theorem indicator_append (x y : Word Letter) :
    indicator (x++y)=indicatorMul (indicator x) (indicator y) := by
  cases x with
  | nil => simp [indicator,indicatorMul]
  | cons a x =>
    cases y with
    | nil => simp [indicator,indicatorMul]
    | cons b y => simp [indicator,indicatorMul,List.any_append,Bool.or_assoc]

def indicatorObservation : WordObservation Letter (Option Bool) :=
  ⟨indicator,none,indicatorMul,rfl,indicator_append,by
    intro s
    cases s with
    | none => exact ⟨[],rfl⟩
    | some b =>
      cases b with
      | false => exact ⟨[a],rfl⟩
      | true => exact ⟨[atSign],rfl⟩⟩

theorem indicator_marked_iff (w : Word Letter) :
    indicator w=some true ↔ atSign∈w := by
  cases w with
  | nil => simp [indicator]
  | cons a w =>
    simp [indicator,List.any_eq_true]
    exact or_congr (eq_comm : a=atSign ↔ atSign=a) Iff.rfl

theorem indicator_plain_nonempty (w : Word Letter) :
    indicator w=some false ↔ Plain w ∧ w≠[] := by
  cases w with
  | nil => simp [indicator]
  | cons a w =>
    change indicator (a::w)=some false ↔ atSign ∉ (a::w) ∧ a::w ≠ []
    rw [← indicator_marked_iff (a::w)]
    cases h : indicator (a::w) with
    | none => simp [indicator] at h
    | some b => cases b <;> simp

theorem indicator_absorb_left (x : Option Bool) :
    indicatorMul (some true) x=some true := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

theorem indicator_absorb_right (x : Option Bool) :
    indicatorMul x (some true)=some true := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

theorem indicator_restricted_language {N : Type*} (R : MixedRules N Letter)
    (I : Set N) (τ : N → Option Bool)
    (ht : RuleFiberConsistent R indicator τ)
    (hL : grammarLanguage R I=Lplus) :
    grammarLanguage (supportRules R (fun A => τ A≠some true))
      (supportInitial I (fun A => τ A≠some true))=Lprime := by
  have hτ := (ruleFiberConsistent_iff_syntactic indicatorObservation R τ).mp ht
  rw [absorbing_language R I indicator τ none (some true) indicatorMul
    indicator_absorb_left indicator_absorb_right hτ ht,hL]
  ext w
  constructor
  · rintro ⟨hw,hp⟩
    exact (Lplus_plain_iff w (fun hm => hp ((indicator_marked_iff w).mpr hm))).mp hw
  · intro hw
    exact ⟨Or.inl hw,fun h => Lprime_plain hw ((indicator_marked_iff w).mp h)⟩

def diagonal (n : Nat) : Word Letter := powWord c n++powWord d n++powWord e n

theorem diagonal_type (n : Nat) (hn : 0<n) : indicator (diagonal n)=some false := by
  apply (indicator_plain_nonempty _).mpr
  refine ⟨?_,?_⟩
  · simp only [diagonal,plain_append]
    exact ⟨⟨plain_pow c (by decide) n,plain_pow d (by decide) n⟩,plain_pow e (by decide) n⟩
  · intro he
    have h := congrArg List.length he
    simp [diagonal,powWord] at h
    omega

/-- The negative half of the paper's extension argument, conditional
on the original KY witness's eventual acceptance/exclusion properties. -/
theorem dollar_obstruction_transfer (K : Set (Word Letter))
    (hK : K ⊆ fiber indicator (some false))
    (hd : ∃ w∈K, dollar∈w)
    (haccept : ∀ c∈frames Lprime K, ∃ b : Nat, ∀ n≥b,
      c.1++diagonal n++c.2∈Lprime)
    (hreject : ∃ b : Nat, ∀ n≥b, diagonal n∉closure Lprime K)
    (k : Nat) :
    ¬ TypedFrameGenerated Lplus (typedClosure Lplus K indicator (some false))
      indicator (some false) k := by
  have hp : ∀ w∈K, Plain w := fun w hw => ((indicator_plain_nonempty w).mp (hK hw)).1
  obtain ⟨hf,hc⟩ := dollar_closure_agreement K hp hd
  apply typed_closure_no_finite_frames Lplus K indicator (some false) hK diagonal _ _ _ k
  · intro c h
    rw [← hf] at h
    obtain ⟨b,hb⟩ := haccept c h
    exact ⟨b,fun n hn => Or.inl (hb n hn)⟩
  · obtain ⟨b,hb⟩ := hreject
    refine ⟨max b 1,?_⟩
    intro n hn hw
    have hpos : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((Nat.le_max_right b 1).trans hn)
    exact hb n ((Nat.le_max_left b 1).trans hn)
      ((hc _ ((indicator_plain_nonempty _).mp (diagonal_type n hpos)).1).mpr hw)
  · exact ⟨1,fun n hn => diagonal_type n (by omega)⟩

end KuriyamaMathlib.WeakFCPWitness
