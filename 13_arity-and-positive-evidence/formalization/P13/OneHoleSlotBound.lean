import P13.ShortestPowerSlot

/-! Count the actual original power pieces of a shortest slot.
The exponent in the final slot estimate is the number of distinct
image ranks, not the number of right actions or nonterminals. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Observation

variable {A N S T : Type*} {G : BinaryCFG N A}
variable [Semigroup S] [Fintype S] [Semigroup T] [Fintype N] [DecidableEq N]

noncomputable def allImageRanks (S : Type*) [Semigroup S] [Fintype S] : Finset ℕ :=
  Finset.univ.image (fun x : S => (P13.ImageReturn.image (x : WithOne S)).ncard)

theorem possibleImageRanks_card_le (e : S) : (possibleImageRanks e).card≤(allImageRanks S).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem SlotMinimum.factor {t : PosWord A →ₙ* T} {L : Set (Word A)}
    {x y w : Word A} (h : SlotMinimum t L (x*w*y)) : SlotMinimum t L w := by
  intro v hv ht
  have he : extendTyping t (x*v*y)=extendTyping t (x*w*y) := by simp only [map_mul,ht]
  have hl := h _ ((hv.append_left x).append_right y) he
  simp only [FreeMonoid.length_mul] at hl
  omega

theorem SlotPart.length_word (x : SlotPart A) :
    x.word.length=x.fringe+
      (match x with | .small _ => 0 | .periodic _ a k _ => k*a.val.length) := by
  cases x
  · simp [SlotPart.word,SlotPart.fringe]
  · simp only [SlotPart.word,SlotPart.fringe,FreeMonoid.length_mul,word_length_pow]
    omega

theorem SlotPart.fringe_sum {ps : List (SlotPart A)} {K : ℕ}
    (h : ∀ x∈ps, x.word.length≤K) : (ps.map SlotPart.word).prod.length≤ps.length*K := by
  induction ps with
  | nil => simp
  | cons x ps ih =>
    have hx := h x List.mem_cons_self
    have hp := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.prod_cons,FreeMonoid.length_mul,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem slot_part_realizes {ps : List (SlotPart A)} {x : SlotPart A} (hx : x∈ps) :
    ∃ l r : Word A, (ps.map SlotPart.word).prod=l*x.word*r := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
  refine ⟨(a.map SlotPart.word).prod,(b.map SlotPart.word).prod,?_⟩
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,mul_assoc]


noncomputable def baseConstant (s : PosWord A →ₙ* S) (a : Word A) : ℕ := by
  classical
  exact if h : a=1 then 1 else
    descentMultiplier a.length (siteQuota S)
      (nextGamma a.length (siteQuota S) (shortLevel a.length (possibleImageRanks (s ⟨a,h⟩)).card))

noncomputable def slotBaseCost (s : PosWord A →ₙ* S) (B : Finset (Word A)) : ℕ :=
  2*(B.sup FreeMonoid.length)*(max 1 (B.sup (baseConstant s)))^(allImageRanks S).card

theorem quantitative_slot_parts {X Z : N} (p : Parse G X) (outer : ParseContext G X Z)
    (hInit : Z∈G.initial) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (hSub : SubOne G.lang s)
    {τ Hr : ℕ} (short : ShortChoice G τ) (hτ : 0<τ) (B : Finset (Word A))
    (ps : List (SlotPart A)) (pre post w : Word A)
    (hOrig : FreeMonoid.ofList p.yield=pre*w*post)
    (hSpell : (ps.map SlotPart.word).prod=w)
    (hMin : SlotMinimum t G.lang w)
    (hParts : ∀ x∈ps, x.fringe≤Hr ∧ x.verified s t B) :
    let P := (2*p.height+1+Fintype.card N)*τ
    w.length≤ps.length*(Hr+slotBaseCost s B*(Fintype.card N^2*P^2)^(allImageRanks S).card) := by
  classical
  let P := (2*p.height+1+Fintype.card N)*τ
  let V := Fintype.card N^2*P^2
  let K := max 1 (B.sup (baseConstant s))
  let L := (allImageRanks S).card
  letI : Nonempty N := ⟨X⟩
  have hN : 0<Fintype.card N := Fintype.card_pos
  have hp : 0<P := Nat.mul_pos (by omega) hτ
  have hV : 0<V := Nat.mul_pos (pow_pos hN _) (pow_pos hp _)
  have hKV : 0<K*V := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hV
  rw [←hSpell]
  apply SlotPart.fringe_sum
  intro x hx
  have hX := hParts x hx
  cases x with
  | small y => exact hX.1.trans (Nat.le_add_right _ _)
  | periodic u a n v =>
    obtain ⟨hFr,ha,hn,hS,hT⟩ := hX
    obtain ⟨l,r,hlr⟩ := slot_part_realizes hx
    rw [hSpell] at hlr
    have hLocalMin := SlotMinimum.factor (hlr ▸ hMin)
    have hDoc : FreeMonoid.ofList p.yield=(pre*l)*(u*a.val^n*v)*(r*post) := by
      rw [hOrig,hlr]
      simp only [SlotPart.word,mul_assoc]
    have hb := local_power_in_slot p outer hInit s t hSub u v (pre*l) (r*post) a hS hT hn short hτ hDoc hLocalMin
    let I := (possibleImageRanks (s a)).card
    let M := descentMultiplier a.val.length (siteQuota S) (nextGamma a.val.length (siteQuota S) (shortLevel a.val.length I))
    have hB : n<2*(M*V)^I := by simpa only [M,V,P,I,mul_assoc] using hb
    have hM0 : baseConstant s a.val=M := by simp only [baseConstant,dif_neg a.property,M,I]; rfl
    have hMK : M≤K := by
      rw [←hM0]
      exact (Finset.le_sup (f:=baseConstant s) ha).trans (le_max_right _ _)
    have hI : I≤L := possibleImageRanks_card_le (s a)
    have hPow : (M*V)^I≤(K*V)^L :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right V hMK) I).trans (Nat.pow_le_pow_right hKV hI)
    have hTotal : n*a.val.length≤slotBaseCost s B*V^L := by
      have hlen : a.val.length≤B.sup FreeMonoid.length := Finset.le_sup (f:=FreeMonoid.length) ha
      calc
        _ ≤ (2*(K*V)^L)*(B.sup FreeMonoid.length) :=
          Nat.mul_le_mul (hB.le.trans (Nat.mul_le_mul_left _ hPow)) hlen
        _ = _ := by simp only [slotBaseCost, K, L, mul_pow]; ac_rfl
    rw [SlotPart.length_word]
    exact Nat.add_le_add hFr hTotal


/-- The coefficient is chosen before the grammar, the source
tree, or the test slot. The conclusion is the one-hole per-slot
estimate used after the annotated minimal-parse height bound. -/
theorem shortest_slot_bound [Fintype T] (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ U : ℕ, ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {J : BinaryCFG Q A}
      {Y Z : Q} (p : Parse J Y) (_outer : ParseContext J Y Z) (_ : Z∈J.initial)
      (_ : SubOne J.lang s) {τ l r : ℕ} (_ : ShortChoice J τ) (_ : 0<τ)
      (_ : l≤r) (_ : r≤p.yield.length) (P : Set T), P∈C →
      extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
        ∈ (fun z : T => (z : WithOne T)) '' P →
      (∀ d : ParseChange p l r,
        extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
        r-l≤d.factor.length) →
      SlotMinimum t J.lang (FreeMonoid.ofList (ParseChange.unchanged p l r).factor) →
      let H := (2*p.height+1)*τ
      let P' := (2*p.height+1+Fintype.card Q)*τ
      r-l≤U*(H+1+(Fintype.card Q^2*P'^2)^(allImageRanks S).card) := by
  obtain ⟨B,D,hDec⟩ := slot_decomposition s t onto C hFC
  let count := 2*homogeneousBudget ((Fintype.card T+1)^2) (2*(Fintype.card T).factorial+2)+1
  let R := max D 1
  let K := slotBaseCost s B
  refine ⟨count*(R+K+1),?_⟩
  intro Q _ _ J Y Z p outer hInit hSub τ l r short hτ hlr hr test hTest hOld hMinimal hMin
  let H := (2*p.height+1)*τ
  let P := (2*p.height+1+Fintype.card Q)*τ
  let W := (Fintype.card Q^2*P^2)^(allImageRanks S).card
  obtain ⟨ps,hCount,hSpell,hParts⟩ := hDec p short hlr hr test hTest hOld hMinimal
  let pre := FreeMonoid.ofList (p.yield.take l)
  let w := FreeMonoid.ofList (ParseChange.unchanged p l r).factor
  let post := FreeMonoid.ofList (p.yield.drop r)
  have hSource : FreeMonoid.ofList p.yield=pre*w*post := by
    rw [←FreeMonoid.ofList_append,←FreeMonoid.ofList_append]
    exact congrArg FreeMonoid.ofList ((ParseChange.unchanged p l r).result_split hlr)
  have hBound : w.length≤ps.length*(max H R+K*W) :=
    quantitative_slot_parts p outer hInit s t hSub short hτ B ps pre post w hSource hSpell hMin hParts
  have hLen : w.length=r-l := ParseChange.unchanged_len p hr
  have hHR : max H R≤(R+1)*(H+1) := by
    apply max_le
    · have h := Nat.mul_le_mul_right (H+1) (show 1≤R+1 by omega)
      rw [Nat.one_mul] at h
      exact (Nat.le_succ _).trans h
    · have h := Nat.mul_le_mul_left (R+1) (show 1≤H+1 by omega)
      rw [Nat.mul_one] at h
      exact (Nat.le_succ _).trans h
  have hExpand : max H R+K*W≤(R+K+1)*(H+1+W) := by
    have hA := Nat.mul_le_mul_right (H+1) (show R+1≤R+K+1 by omega)
    have hB := Nat.mul_le_mul_right W (show K≤R+K+1 by omega)
    rw [Nat.mul_add]
    exact Nat.add_le_add (hHR.trans hA) hB
  change r-l≤count*(R+K+1)*(H+1+W)
  rw [←hLen,Nat.mul_assoc]
  exact hBound.trans (Nat.mul_le_mul hCount hExpand)

end P13.OneHole
