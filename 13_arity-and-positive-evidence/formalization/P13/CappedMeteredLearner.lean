import P13.NativeCappedOperator
import P13.CappedMeteredProducts
import P13.MeteredOrdinaryOperator
import P13.MeteredPrefixOperators
import P13.MeteredBoundedInventory
import P13.CollectRuntime

/-! Measured fixed-cap learner: DFA basis, bounded products, measured
normalization, explicit word comparisons, and the existing native query
driver. The finite sets used in the semantic specification are not
charged as constant-time oracles. -/
namespace P13.CappedMeteredLearner

open P11.FixedTyping P11.WordWork P13.Collect
open P13.Collect.BoundedWordEnumeration P13.Collect.BoundedWordEnumeration.Metered
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.NativeLearner.Metered
open P13.CappedProductDomain P13.NativeCappedBasis P13.NativeCappedOperator P13.CappedMeteredProducts
variable {A S Q : Type} [DecidableEq A] [Fintype A]
variable [Semigroup S] [DecidableEq S] [Fintype S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

variable (recognize : Word A → Work Bool)

def basisWork (bs : List (Word A)) (alphabet : List A) (l : ℕ) : Work (List (List A)) :=
  let b := boundedList bs l recognize
  let words := P11.WordWork.map (fun w : Word A => ⟨w.toList,1⟩) b.value
  let letters := if l=0 then ⟨[],1⟩ else
    P11.WordWork.map (fun a => (⟨[a],2⟩ : Work (List A))) alphabet
  ⟨words.value++letters.value,b.steps+words.steps+letters.steps+words.value.length+3⟩

omit [Fintype A] in
theorem basisWork_exact (bs : List (Word A)) (alphabet : List A)
    (all : ∀ a, a ∈ alphabet) (l : ℕ) (Reg : RegularExpression A)
    (he : ∀ w : Word A, (recognize w).value=true ↔ w.toList ∈ Reg.matches')
    (hR : ∀ w : Word A, w.toList ∈ Reg.matches' → Fits bs w) (v : List A) :
    v ∈ (basisWork recognize bs alphabet l).value ↔ fullFactor Reg v ∧ v.length ≤ l := by
  rw [basisWork]
  dsimp only
  rw [List.mem_append,map_value,List.mem_map]
  have hWord (w : Word A) : w ∈ (boundedList bs l recognize).value ↔
      w.toList ∈ Reg.matches' ∧ w.length ≤ l := by
    rw [boundedList_mem,words_exact,he]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨hR w h.1,h.2,h.1⟩⟩
  have hLeft : (∃ w : Word A, w ∈ (boundedList bs l recognize).value ∧ w.toList = v) ↔
      v ∈ Reg.matches' ∧ v.length ≤ l := by
    refine ⟨?_,?_⟩
    · rintro ⟨w,hw,rfl⟩
      exact (hWord w).1 hw
    · intro hv
      exact ⟨FreeMonoid.ofList v,(hWord _).2 hv,rfl⟩
  rw [hLeft]
  by_cases hl : l = 0
  · subst l
    constructor
    · rintro (h | h)
      · exact ⟨.inl h.1,h.2⟩
      · simp at h
    · rintro ⟨h,hn⟩
      rcases h with h | ⟨a,rfl⟩
      · exact .inl ⟨h,hn⟩
      · simp at hn
  · simp only [if_neg hl,map_value,List.mem_map,fullFactor,or_and_right]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨a,_,rfl⟩
      exact ⟨⟨a,rfl⟩,by simp; omega⟩
    · rintro ⟨⟨a,rfl⟩,_⟩
      exact ⟨a,all a,rfl⟩

def normalCheck (s : PosWord A →ₙ* S) (allowance : ℕ) (K : List (Word A))
    (v : List A) : Work Bool :=
  let nw := normalizeMetered s allowance (FreeMonoid.ofList v)
  let hit := P11.WordWork.mem wordCmp nw.1 K
  ⟨hit.value,nw.2+hit.steps+2⟩

def enlargedWork (bs : List (Word A)) (alphabet : List A) (k : ℕ)
    (s : PosWord A →ₙ* S) (allowance : ℕ) (K : List (Word A)) : Work (List (Word A)) :=
  let l := mass K
  let basis := basisWork recognize bs alphabet l
  let ps := shortProducts basis.value k l
  let hit := P11.WordWork.filter (normalCheck s allowance K) ps.value
  let ws := P11.WordWork.map (fun v => ⟨FreeMonoid.ofList v,1⟩) hit.value
  ⟨K++ws.value,basis.steps+ps.steps+hit.steps+ws.steps+l+K.length+5⟩

theorem enlargedWork_exact (bs : List (Word A)) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (Reg : RegularExpression A) (he : ∀ w : Word A, (recognize w).value=true ↔ w.toList ∈ Reg.matches')
    (hR : ∀ w : Word A, w.toList ∈ Reg.matches' → Fits bs w)
    (s : PosWord A →ₙ* S) (allowance : ℕ) (K : List (Word A)) (f cap : ℕ) :
    (enlargedWork recognize bs alphabet (2*f*cap+2*f+1) s allowance K).value.toFinset =
      enlargedData bs Reg alphabet s f cap K.toFinset := by
  ext w
  rw [List.mem_toFinset, enlargedData_exact bs Reg alphabet all s f cap K.toFinset hR]
  simp only [enlargedWork,List.mem_append,map_value,filter_value,shortProducts_exact,List.mem_map,List.mem_filter,
    normalCheck,mem_spec _ wordCmp_exact,normalizeMetered_fst,List.mem_toFinset]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨v,⟨hv,hn⟩,rfl⟩
    exact ⟨((listAt_complete _ _ _ _ (basisWork_exact recognize bs alphabet all _ Reg he hR) v).mp hv).1,hn⟩
  · rintro ⟨hd,hn⟩
    have hl := member_length_le_mass hn
    rw [←(normalize_sound s w).length_eq] at hl
    exact ⟨w.toList,⟨(listAt_complete _ _ _ _ (basisWork_exact recognize bs alphabet all _ Reg he hR) _).mpr
      ⟨hd,hl⟩,by simpa using hn⟩,FreeMonoid.ofList_toList w⟩

def run (bs : List (Word A)) (alphabet : List A) (s : PosWord A →ₙ* S) (allowance : ℕ)
    (hf : 0 < f) (cap : ℕ) (K : List (Word A)) (w : Word A) : Work Bool :=
  (enlargedWork recognize bs alphabet (2*f*cap+2*f+1) s allowance K).thenDo
    fun K' => ordinaryRun s K' hf cap w

theorem run_exact (bs : List (Word A)) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (Reg : RegularExpression A) (he : ∀ w : Word A, (recognize w).value=true ↔ w.toList ∈ Reg.matches')
    (hR : ∀ w : Word A, w.toList ∈ Reg.matches' → Fits bs w)
    (s : PosWord A →ₙ* S) (allowance : ℕ) (hf : 0 < f) (cap : ℕ)
    (K : List (Word A)) (w : Word A) :
    (run recognize bs alphabet s allowance hf cap K w).value =
      cappedAccepts bs Reg alphabet hf s cap K.toFinset w := by
  rw [run,Work.thenDo]
  dsimp only
  rw [ordinaryRun_correct,enlargedWork_exact recognize bs alphabet all Reg he hR]
  rfl


def basisBudget (bs : List (Word A)) (l a T : ℕ) :=
  invBudget bs.length (blockMass bs) l T + 3*(l+1)^bs.length + 3*a + 5

omit [Fintype A] in
theorem basis_bounds (bs : List (Word A)) (alphabet : List A) (l T : ℕ)
    (hRec : ∀ w, w.length ≤ l → (recognize w).steps ≤ T) :
    (basisWork recognize bs alphabet l).steps ≤ basisBudget bs l alphabet.length T ∧
      (basisWork recognize bs alphabet l).value.length ≤ (l+1)^bs.length+alphabet.length ∧
      ∀ v ∈ (basisWork recognize bs alphabet l).value, v.length ≤ l := by
  let b := boundedList bs l recognize
  let ws := P11.WordWork.map (fun w : Word A => ⟨w.toList,1⟩) b.value
  let as₀ := if l=0 then ⟨[],1⟩ else P11.WordWork.map (fun a => (⟨[a],2⟩ : Work (List A))) alphabet
  obtain ⟨hb,hLen⟩ := boundedList_bounds bs l recognize T hRec
  have hW := map_steps (fun w : Word A => (⟨w.toList,1⟩ : Work (List A))) b.value 1
    (fun _ _ => le_rfl)
  have hWl : ws.value.length = b.value.length := by simp [ws,map_value]
  have hA : as₀.steps ≤ 1+3*alphabet.length ∧ as₀.value.length ≤ alphabet.length := by
    by_cases hl : l = 0
    · simp [as₀,hl]
    · rw [show as₀ = P11.WordWork.map (fun a => (⟨[a],2⟩ : Work (List A))) alphabet by simp [as₀,hl]]
      refine ⟨?_,by simp [map_value]⟩
      have hh := map_steps (fun a => (⟨[a],2⟩ : Work (List A))) alphabet 2 (fun _ _ => le_rfl)
      exact hh.trans (by rw [Nat.mul_comm])
  refine ⟨?_,?_,?_⟩
  · change b.steps+ws.steps+as₀.steps+ws.value.length+3 ≤ _
    unfold basisBudget
    rw [hWl]
    change b.steps ≤ invBudget bs.length (blockMass bs) l T at hb
    change b.value.length ≤ (l+1)^bs.length at hLen
    change ws.steps ≤ 1+b.value.length*(1+1) at hW
    omega
  · change (ws.value ++ as₀.value).length ≤ _
    simp only [List.length_append,hWl]
    exact Nat.add_le_add hLen hA.2
  · intro v hv
    change v ∈ ws.value ++ as₀.value at hv
    rcases List.mem_append.mp hv with hw | ha
    · change v ∈ (P11.WordWork.map _ b.value).value at hw
      rw [map_value,List.mem_map] at hw
      obtain ⟨w,hw,rfl⟩ := hw
      exact ((words_exact bs l _ w).mp ((boundedList_mem bs l recognize w).mp hw)).2.1
    · by_cases hl : l = 0
      · simp [as₀,hl] at ha
      · rw [show as₀ = P11.WordWork.map (fun a => (⟨[a],2⟩ : Work (List A))) alphabet by simp [as₀,hl],
          map_value,List.mem_map] at ha
        obtain ⟨a,_,rfl⟩ := ha
        simpa using Nat.pos_of_ne_zero hl

def normBound (allowance l : ℕ) :=
  let c := blockLength A S
  let k := Fintype.card A^c
  l*(l+stepConstant c k allowance)+7*l+12*k+2

theorem check_steps (s : PosWord A →ₙ* S) (allowance : ℕ) (K : List (Word A))
    (v : List A) (hv : v.length ≤ mass K) :
    (normalCheck s allowance K v).steps ≤ normBound (A:=A) (S:=S) allowance (mass K) +
      (mass K)*(mass K+2)+3 := by
  let l := mass K
  let nw := normalizeMetered s allowance (FreeMonoid.ofList v)
  have hn := normalizeMetered_le s allowance (FreeMonoid.ofList v)
  change nw.2 ≤ v.length*(v.length+_)+7*v.length+_+2 at hn
  have hn' : nw.2 ≤ normBound (A:=A) (S:=S) allowance l := by
    apply hn.trans
    unfold normBound
    dsimp only
    gcongr
  have hw : nw.1.length ≤ l := by
    rw [show nw.1 = normalize s (FreeMonoid.ofList v) from normalizeMetered_fst ..,
      ←(normalize_sound s (FreeMonoid.ofList v)).length_eq]
    exact hv
  have hc := any_steps (wordCmp nw.1) K (l+1) (fun w _ => by
    exact (eqWord_steps nw.1.toList w.toList).trans (Nat.add_le_add_right hw 1))
  have km : K.length*(l+2) ≤ l*(l+2) := Nat.mul_le_mul_right (l+2) (mass_length K)
  change nw.2+(P11.WordWork.mem wordCmp nw.1 K).steps+2 ≤ _
  simp only [P11.WordWork.mem]
  rw [show l+1+1=l+2 by omega] at hc
  change _ ≤ normBound (A:=A) (S:=S) allowance l+l*(l+2)+3
  omega

omit [DecidableEq A] [Fintype A] in
private theorem mass_append (K K' : List (Word A)) :
    mass (K++K') = mass K+mass K' := by simp [mass,List.sum_append]

omit [DecidableEq A] [Fintype A] in
private theorem mass_upper (K : List (Word A)) (l : ℕ) (h : ∀ w ∈ K, w.length ≤ l) :
    mass K ≤ K.length*(l+1) := by
  induction K with
  | nil => simp [mass]
  | cons w K ih =>
    have hw := h w (List.mem_cons_self ..)
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at ht ⊢
    omega

def capDebit (bs : List (Word A)) (a k allowance l T : ℕ) :=
  let b := (l+1)^bs.length+a
  let q := (b+1)^k
  basisBudget bs l a T+productBudget b l k+q*(k*l+3) +
    q*(normBound (A:=A) (S:=S) allowance l+l*(l+2)+6)+2*l+9

def capMass (bs : List (Word A)) (a k l : ℕ) :=
  l+(((l+1)^bs.length+a)+1)^k*(l+1)

theorem enlargement_bounds (bs : List (Word A)) (alphabet : List A) (k : ℕ)
    (s : PosWord A →ₙ* S) (allowance : ℕ) (K : List (Word A)) (T : ℕ)
    (hRec : ∀ w, w.length ≤ mass K → (recognize w).steps ≤ T) :
    (enlargedWork recognize bs alphabet k s allowance K).steps ≤ capDebit (S:=S) bs alphabet.length k allowance (mass K) T ∧
    mass (enlargedWork recognize bs alphabet k s allowance K).value ≤ capMass bs alphabet.length k (mass K) := by
  let l := mass K
  let b := (l+1)^bs.length+alphabet.length
  let q := (b+1)^k
  let B := basisWork recognize bs alphabet l
  let P := shortProducts B.value k l
  let hit := P11.WordWork.filter (normalCheck s allowance K) P.value
  let ws := P11.WordWork.map (fun v : List A => ⟨FreeMonoid.ofList v,1⟩) hit.value
  obtain ⟨hB,hBl,hBw⟩ := basis_bounds recognize bs alphabet l T hRec
  have hQl : (B.value.length+1)^k ≤ q := Nat.pow_le_pow_left (Nat.add_le_add_right hBl 1) _
  have hp₀ := shortProducts_steps B.value k l hBw
  have hp₁ : productBudget B.value.length l k ≤ productBudget b l k := by
    unfold productBudget
    gcongr
  have hp₂ := Nat.mul_le_mul_right (k*l+3) hQl
  have hp : P.steps ≤ productBudget b l k + q*(k*l+3)+2 := by
    change _ ≤ productBudget B.value.length l k + (B.value.length+1)^k*(k*l+3)+2 at hp₀
    change P.steps ≤ _ at hp₀
    omega
  have hPl : P.value.length ≤ q := by
    rw [shortProducts_exact]
    exact (listAt_bound ..).trans hQl
  have hPw (v : List A) (hv : v ∈ P.value) : v.length ≤ l := by
    rw [shortProducts_exact,listAt,List.mem_filter] at hv
    exact of_decide_eq_true hv.2
  have hF := filter_steps (normalCheck s allowance K) P.value
    (normBound (A:=A) (S:=S) allowance l+l*(l+2)+3) (fun v hv => check_steps s allowance K v (hPw v hv)) |>.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hPl) _)
  have hHit : hit.value.length ≤ q := by
    rw [filter_value]
    exact (List.length_filter_le ..).trans hPl
  have hWs : ws.steps ≤ 1+q*2 := (map_steps _ _ 1 (fun _ _ => le_rfl)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hHit) _)
  have hWl : ws.value.length ≤ q := by simpa [ws,map_value] using hHit
  have hWw (w : Word A) (hw : w ∈ ws.value) : w.length ≤ l := by
    rw [map_value,List.mem_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    rw [filter_value,List.mem_filter] at hv
    exact hPw _ hv.1
  constructor
  · change B.steps+P.steps+hit.steps+ws.steps+l+K.length+5 ≤ _
    have hm := mass_length K
    change B.steps ≤ basisBudget bs l alphabet.length T at hB
    change hit.steps ≤ 1+q*(normBound (A:=A) (S:=S) allowance l+l*(l+2)+3+1) at hF
    have he : q*(normBound (A:=A) (S:=S) allowance l+l*(l+2)+3+1)+q*2 =
        q*(normBound (A:=A) (S:=S) allowance l+l*(l+2)+6) := by ring
    change _ ≤ basisBudget bs l alphabet.length T+productBudget b l k+q*(k*l+3)+
      q*(normBound (A:=A) (S:=S) allowance l+l*(l+2)+6)+2*l+9
    omega
  · change mass (K++ws.value) ≤ l+q*(l+1)
    rw [mass_append]
    exact Nat.add_le_add_left ((mass_upper _ _ hWw).trans (Nat.mul_le_mul_right _ hWl)) _

theorem run_steps (bs : List (Word A)) (alphabet : List A)
    (s : PosWord A →ₙ* S) (allowance : ℕ) (hf : 0 < f) (cap : ℕ)
    (K : List (Word A)) (w : Word A) (T : ℕ)
    (hRec : ∀ v, v.length ≤ mass K → (recognize v).steps ≤ T) :
    let k := 2*f*cap+2*f+1
    let l := mass K
    (run recognize bs alphabet s allowance hf cap K w).steps ≤
      capDebit (S:=S) bs alphabet.length k allowance l T +
        ordinaryRuntime f cap (capMass bs alphabet.length k l) w.length + 1 := by
  dsimp only
  let k := 2*f*cap+2*f+1
  let K' := enlargedWork recognize bs alphabet k s allowance K
  obtain ⟨he,hm⟩ := enlargement_bounds recognize bs alphabet k s allowance K T hRec
  have ho := (ordinaryRun_steps s K'.value hf cap w).trans
    (P13.OperatorTexts.Metered.ordinaryRuntime_prefix_mono f cap w.length hm)
  exact Nat.add_le_add_right (Nat.add_le_add he ho) _


open P13.Collect.ShapeRecognizer

def fixedRun (s : PosWord A →ₙ* S) (allowance : ℕ) (alphabet : List A)
    (hf : 0 < f) (cap : ℕ) (K : List (Word A)) (w : Word A) : Work Bool :=
  let c := blockLength A S
  let k := Fintype.card A^c
  run (fixedRecognize alphabet c k) (shapeBlocks alphabet c k) alphabet s allowance hf cap K w

def fixedBudget (_s : PosWord A →ₙ* S) (allowance f cap : ℕ) (alphabet : List A) (l n : ℕ) : ℕ :=
  let c := blockLength A S
  let k := Fintype.card A^c
  let bs := shapeBlocks alphabet c k
  let gs := skeletons alphabet c k
  let T := gs.steps+shapeBudget c k gs.value.length l+1
  let blocks := 2*f*cap+2*f+1
  capDebit (S:=S) bs alphabet.length blocks allowance l T +
    ordinaryRuntime f cap (capMass bs alphabet.length blocks l) n + 1

theorem fixedRun_steps (s : PosWord A →ₙ* S) (allowance : ℕ)
    (alphabet : List A) (hf : 0<f) (cap : ℕ) (K : List (Word A)) (w : Word A) :
    (fixedRun s allowance alphabet hf cap K w).steps ≤
      fixedBudget s allowance f cap alphabet (mass K) w.length := by
  exact run_steps _ _ _ s allowance hf cap K w _ (fun v hv => fixedRecognize_steps alphabet _ _ v _ hv)

theorem fixedRun_exact (s : PosWord A →ₙ* S) (allowance : ℕ)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (hf : 0<f) (cap : ℕ)
    (K : List (Word A)) (w : Word A) (Reg : RegularExpression A)
    (hReg : ∀ v : Word A, v.toList ∈ Reg.matches' ↔
      OnePowerShape (blockLength A S) (Fintype.card A^blockLength A S) v) :
    (fixedRun s allowance alphabet hf cap K w).value =
      cappedAccepts (shapeBlocks alphabet (blockLength A S) (Fintype.card A^blockLength A S))
        Reg alphabet hf s cap K.toFinset w := by
  unfold fixedRun
  exact run_exact _ _ alphabet all Reg
    (fun v => (fixedRecognize_exact alphabet all _ _ v).trans (hReg v).symm)
    (fun v hv => shapeBlocks_cover alphabet all ((hReg v).mp hv)) s allowance hf cap K w

end P13.CappedMeteredLearner
