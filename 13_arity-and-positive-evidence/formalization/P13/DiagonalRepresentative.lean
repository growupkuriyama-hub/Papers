import P13.DiagonalPowerBound
import P13.DiagonalTypedHeight
import P13.OneHoleSlotBound

/-! Appendix C.1 at its stated scope: a representative for each
realized positive binary nonterminal type, with an independent
grammar-free constant and the explicit degree N^4 T^3. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Observation

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N] [DecidableEq N]
    {G : BinaryCFG N A} {X Z : N} {p : Parse G X}

omit [Fintype S] [Fintype N] [DecidableEq N] in
theorem whole_parse_unchanged (p : Parse G X) :
    (ParseChange.unchanged p 0 p.yield.length).factor=p.yield := by
  simp [ParseChange.unchanged,ParseChange.factor,renderEdits]

omit [Fintype S] [Fintype N] [DecidableEq N] in
theorem typed_whole_min (s : PosWord A →ₙ* S) (best : p.typedShortest (extendTyping s))
    {T : ℕ} (short : ShortChoice G T)
    (d : ParseChange p 0 p.yield.length)
    (hd : extendTyping s (FreeMonoid.ofList d.factor)=extendTyping s (FreeMonoid.ofList p.yield)) :
    p.yield.length≤d.factor.length := by
  by_contra! h
  exact no_same_type_shorter_factor (extendTyping s) best d short (Nat.zero_le _) le_rfl
    (by rwa [whole_parse_unchanged]) (by simpa only [Nat.sub_zero] using h)

noncomputable def diagonalBaseCost (S : Type*) [Fintype S] (B : Finset (Word A)) : ℕ :=
  B.sup (fun a => diagonalPowerConstant a.length (Fintype.card S).factorial (siteQuota S)*a.length)

theorem diagonal_replace_parts (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) (hSub : SubOne G.lang s)
    (best : p.typedShortest (extendTyping s)) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T J : ℕ} (short : ShortChoice G T) (hT : 0<T)
    (B : Finset (Word A)) (ps : List (SlotPart A))
    (hSpell : (ps.map SlotPart.word).prod=FreeMonoid.ofList p.yield)
    (hParts : ∀ x∈ps, x.fringe≤J ∧ x.verified s s B) :
    let P := (2*p.height+1+Fintype.card N)*T
    ∃ w : Word A, WordDist G.lang (FreeMonoid.ofList p.yield) w ∧
      extendTyping s w=extendTyping s (FreeMonoid.ofList p.yield) ∧
      w.length≤ps.length*(J+diagonalBaseCost S B*(Fintype.card N)^2*T*P^2) := by
  let P := (2*p.height+1+Fintype.card N)*T
  let cap := J+diagonalBaseCost S B*(Fintype.card N)^2*T*P^2
  have hSingle (x : SlotPart A) (hx : x∈ps) :
      ∃ w : Word A, WordDist G.lang x.word w ∧ extendTyping s w=extendTyping s x.word ∧ w.length≤cap := by
    have h := hParts x hx
    cases x with
    | small w => exact ⟨w,WordDist.refl _,rfl,h.1.trans (Nat.le_add_right _ _)⟩
    | periodic u a n v =>
      obtain ⟨hFr,ha,hn,he,_⟩ := h
      obtain ⟨l,r,hFact⟩ := slot_part_realizes hx
      rw [hSpell] at hFact
      obtain ⟨j,_,hj,hDist,hType⟩ := replace_slot_power s a he hn u v (L:=G.lang)
      have hJN : j≤n := WithTop.coe_le_coe.mp (hj.trans (min_le_left _ _))
      have hJP : (j : WithTop ℕ)≤period G.lang a := hj.trans (min_le_right _ _)
      have hN : j+(n-j)=n := Nat.add_sub_of_le hJN
      have hDoc : p.yield=(l*u).toList++powerWord a.val.toList j++(a.val^(n-j)*v*r).toList := by
        apply FreeMonoid.ofList.injective
        rw [FreeMonoid.ofList_append,FreeMonoid.ofList_append,powerWord_ofList,
          FreeMonoid.ofList_toList,FreeMonoid.ofList_toList,FreeMonoid.ofList_toList,hFact]
        change l*(u*a.val^n*v)*r=l*u*a.val^j*(a.val^(n-j)*v*r)
        have heq : a.val^n=a.val^j*a.val^(n-j) := by rw [←pow_add,hN]
        conv => lhs; rw [heq]
        simp only [mul_assoc]
      have hBound := diagonal_power_bound K s onto hF hSub best a he hJP hDoc outer hZ short hT
      have hPower : j*a.val.length≤diagonalBaseCost S B*(Fintype.card N)^2*T*P^2 := by
        have hC : diagonalPowerConstant a.val.length (Fintype.card S).factorial (siteQuota S)*
            a.val.length≤diagonalBaseCost S B :=
          Finset.le_sup (f:=fun x : Word A => diagonalPowerConstant x.length (Fintype.card S).factorial
            (siteQuota S)*x.length) ha
        calc
          _ ≤ (diagonalPowerConstant a.val.length (Fintype.card S).factorial (siteQuota S)*
            (Fintype.card N)^2*T*P^2)*a.val.length := Nat.mul_le_mul_right _ hBound
          _ = (diagonalPowerConstant a.val.length (Fintype.card S).factorial (siteQuota S)*a.val.length)*
            (Fintype.card N)^2*T*P^2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
      refine ⟨u*a.val^j*v,hDist,hType,?_⟩
      dsimp only [SlotPart.fringe] at hFr
      simp only [FreeMonoid.length_mul,word_length_pow,cap]
      omega
  have assemble (qs : List (SlotPart A)) (hAll : ∀ x∈qs, ∃ w : Word A,
      WordDist G.lang x.word w ∧ extendTyping s w=extendTyping s x.word ∧ w.length≤cap) :
      ∃ w : Word A, WordDist G.lang (qs.map SlotPart.word).prod w ∧
        extendTyping s w=extendTyping s (qs.map SlotPart.word).prod ∧ w.length≤qs.length*cap := by
    induction qs with
    | nil => exact ⟨1,WordDist.refl _,rfl,by simp⟩
    | cons x xs ih =>
      obtain ⟨w,hw,ht,hl⟩ := hAll x List.mem_cons_self
      obtain ⟨v,hv,hvt,hvl⟩ := ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul]
      exact ⟨w*v,(hw.append_right _).trans (hv.append_left _),by simp only [map_mul,ht,hvt],
        by rw [FreeMonoid.length_mul]; omega⟩
  simpa only [hSpell,cap] using assemble ps hSingle

omit [Fintype N] [DecidableEq N] in
theorem diagonal_degree_arithmetic {n T h L D K : ℕ} (hN : 0<n) (hT : 0<T)
    (hh : h≤n*L) :
    let P := (2*h+1+n)*T
    max ((2*h+1)*T) (max D 1)+K*n^2*T*P^2≤
      (2*L+2+max D 1+K*(2*L+2)^2)*n^4*T^3 := by
  let P := (2*h+1+n)*T
  let C := 2*L+2
  let R := max D 1
  let Q := n^4*T^3
  have hB : 2*h+1+n≤C*n := by
    dsimp only [C]
    rw [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm L n]
    omega
  have hp := Nat.mul_le_mul_right T hB
  have hNT : n*T≤Q := by
    have h1 := Nat.pow_le_pow_right hN (show 1≤4 by decide)
    have h2 := Nat.pow_le_pow_right hT (show 1≤3 by decide)
    simpa only [pow_one] using Nat.mul_le_mul h1 h2
  have hQ := Nat.mul_pos (pow_pos hN 4) (pow_pos hT 3)
  have hH : (2*h+1)*T≤C*Q :=
    ((Nat.mul_le_mul_right T (Nat.le_add_right (2*h+1) n)).trans hp).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hNT)
  have hR : R≤R*Q := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left R hQ
  have hM : max ((2*h+1)*T) R≤(C+R)*Q := by
    rw [Nat.add_mul C R Q]
    exact max_le (hH.trans (Nat.le_add_right ..)) (hR.trans (Nat.le_add_left ..))
  have hW : K*n^2*T*P^2≤K*C^2*Q := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2)).trans_eq ?_
    dsimp only [Q]
    ring
  change max ((2*h+1)*T) R+K*n^2*T*P^2≤(C+R+K*C^2)*n^4*T^3
  rw [Nat.mul_assoc (C+R+K*C^2) (n^4) (T^3)]
  change max ((2*h+1)*T) R+K*n^2*T*P^2≤(C+R+K*C^2)*Q
  rw [Nat.add_mul (C+R) (K*C^2) Q]
  exact Nat.add_le_add hM hW

theorem diagonal_representative_bound (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ C : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] {G : BinaryCFG N A} {X Z : N}
      (p : Parse G X) (_outer : ParseContext G X Z) (_ : Z∈G.initial)
      (_ : SubOne G.lang s) {T : ℕ} (_ : ShortChoice G T) (_ : 0<T),
      ∃ w : Word A, w≠1 ∧ WordDist G.lang (FreeMonoid.ofList p.yield) w ∧
        extendTyping s w=extendTyping s (FreeMonoid.ofList p.yield) ∧
        w.length≤C*(Fintype.card N)^4*T^3 := by
  let W : Tests S := Set.univ
  have hf : RestrictedFibreCondition W s := (all_tests_iff_paper11 K s).mpr hF
  obtain ⟨B,D,hDecomp⟩ := slot_decomposition s s onto W hf
  let M := 2*homogeneousBudget ((Fintype.card S+1)^2) (2*(Fintype.card S).factorial+2)+1
  let L := Fintype.card S
  let C := 2*L+2+max D 1+diagonalBaseCost S B*(2*L+2)^2
  refine ⟨M*C,?_⟩
  intro N _ _ G X Z p outer hZ hSub T short hT
  obtain ⟨q,hBest,hTyped,hHeight⟩ := DiagonalTypedHeight.shortest_typed_parse (s:=s) p
  have hTy : extendTyping s (FreeMonoid.ofList q.yield)=extendTyping s (FreeMonoid.ofList p.yield) := by
    change extendTyping s (DiagonalTypedHeight.parseWord q).val=extendTyping s (DiagonalTypedHeight.parseWord p).val
    rw [extendTyping_pos,extendTyping_pos,hTyped]
  have hAcc : FreeMonoid.ofList outer.prefixWord*FreeMonoid.ofList p.yield*
      FreeMonoid.ofList outer.suffixWord∈G.lang := by
    rw [←FreeMonoid.ofList_append,←FreeMonoid.ofList_append,←outer.plug_yield]
    exact (outer.plug p).mem_lang hZ
  have hAcc' : FreeMonoid.ofList outer.prefixWord*FreeMonoid.ofList q.yield*
      FreeMonoid.ofList outer.suffixWord∈G.lang := by
    rw [←FreeMonoid.ofList_append,←FreeMonoid.ofList_append,←outer.plug_yield]
    exact (outer.plug q).mem_lang hZ
  have hDist₀ : WordDist G.lang (FreeMonoid.ofList p.yield) (FreeMonoid.ofList q.yield) :=
    hSub (x:=DiagonalTypedHeight.parseWord p) (y:=DiagonalTypedHeight.parseWord q) hTyped.symm
      ⟨_,_,hAcc,hAcc'⟩
  let test : Set S := {s (DiagonalTypedHeight.parseWord q)}
  have hChosen : extendTyping s (FreeMonoid.ofList q.yield)=(s (DiagonalTypedHeight.parseWord q) : WithOne S) :=
    extendTyping_pos s (DiagonalTypedHeight.parseWord q)
  have hOld : extendTyping s (FreeMonoid.ofList (ParseChange.unchanged q 0 q.yield.length).factor)
      ∈ (fun z : S => (z : WithOne S)) '' test := by
    rw [whole_parse_unchanged,hChosen]
    exact ⟨_,rfl,rfl⟩
  have hMin (d : ParseChange q 0 q.yield.length)
      (ht : extendTyping s (FreeMonoid.ofList d.factor)∈(fun z : S => (z : WithOne S)) '' test) :
      q.yield.length-0≤d.factor.length := by
    obtain ⟨a,ha,he⟩ := ht
    change a=s (DiagonalTypedHeight.parseWord q) at ha
    rw [ha] at he
    change (s (DiagonalTypedHeight.parseWord q) : WithOne S)=_ at he
    rw [←hChosen] at he
    simpa only [Nat.sub_zero] using typed_whole_min s hBest short d he.symm
  obtain ⟨ps,hLen,hSpell,hPieces⟩ := hDecomp q short (Nat.zero_le _) le_rfl test (Set.mem_univ _) hOld hMin
  rw [whole_parse_unchanged] at hSpell
  obtain ⟨w,hw,hType,hW⟩ :=
    diagonal_replace_parts K s onto hF hSub hBest outer hZ short hT B ps hSpell hPieces
  letI : Nonempty N := ⟨X⟩
  have hh := diagonal_degree_arithmetic (D:=D) (K:=diagonalBaseCost S B) Fintype.card_pos hT hHeight
  have hFinal : w.length≤M*C*(Fintype.card N)^4*T^3 := by
    calc
      _ ≤ _ := hW
      _ ≤ M*(C*(Fintype.card N)^4*T^3) := Nat.mul_le_mul hLen hh
      _ = _ := by ring
  have hp : w≠1 := by
    intro he
    rw [he,map_one,hChosen] at hType
    exact WithOne.one_ne_coe hType
  exact ⟨w,hp,hDist₀.trans hw,hType.trans hTy,hFinal⟩

end P13.OneHole
