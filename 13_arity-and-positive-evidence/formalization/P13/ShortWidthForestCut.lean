import P13.SafeWidthBound

/-! The sharper numerical line in Lemma 5.7 needs a bounded-height
factorization tree. This module checks the numerical and geometric
argument separately from the cited factorization-forest theorem. -/
namespace P13.OneHole.ForestCut

open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation
variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

abbrev PairValue (T : Type*) := WithOne T×WithOne T

/-- A factorization tree on a nonempty consecutive interval of
elementary pieces, with a height upper bound. A large node's children
must share an idempotent pair. -/
def GoodTree (value : ℕ→ℕ→PairValue T) : ℕ→ℕ→ℕ→Prop
  | 0, i,j => j=i+1
  | h+1,i,j =>
    j=i+1 ∨ ∃ (r : ℕ) (c : Fin (r+1)→ℕ), 2≤r ∧ c 0=i ∧ c (Fin.last r)=j ∧
      (∀ k : Fin r,c k.castSucc<c k.succ ∧ GoodTree value h (c k.castSucc) (c k.succ)) ∧
      (3≤r → ∃ a : PairValue T,a*a=a ∧ ∀ k : Fin r,value (c k.castSucc) (c k.succ)=a)

theorem total_cut_length {r : ℕ} (c : Fin (r+1)→ℕ) (B : ℕ)
    (h : ∀ i : Fin r,c i.succ≤c i.castSucc+B) : c (Fin.last r)≤c 0+r*B := by
  have hAll (k : ℕ) (hk : k≤r) : c ⟨k,Nat.lt_succ_of_le hk⟩≤c 0+k*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k<r := hk
      let j : Fin r := ⟨k,hk'⟩
      have hStep := h j
      change c ⟨k+1,_⟩≤c ⟨k,_⟩+B at hStep
      rw [Nat.add_mul,Nat.one_mul,←Nat.add_assoc]
      exact hStep.trans (Nat.add_le_add_right (ih (Nat.le_of_lt hk')) B)
  exact hAll r le_rfl

omit [Fintype T] in
theorem many_children {value : ℕ→ℕ→PairValue T} {h i j : ℕ}
    (tree : GoodTree value h i j) (B : ℕ) (hB : 2≤B) (hi : i≤j) (hlen : B^h<j-i) :
    ∃ (r : ℕ) (c : Fin (r+1)→ℕ) (a : PairValue T),
      B<r ∧ i≤c 0 ∧ c (Fin.last r)≤j ∧ a*a=a ∧
        ∀ k : Fin r,c k.castSucc<c k.succ ∧ value (c k.castSucc) (c k.succ)=a := by
  induction h generalizing i j with
  | zero =>
    change j=i+1 at tree
    simp [tree] at hlen
  | succ h ih =>
    change j=i+1 ∨ ∃ _ _, _ at tree
    rcases tree with he|⟨r,c,h₂,hs,ht,hChildren,hSame⟩
    · have hb : 1≤B^(h+1) := Nat.pow_pos (by omega)
      omega
    · by_cases hr : B<r
      · obtain ⟨a,ha,hc⟩ := hSame (by omega)
        exact ⟨r,c,a,hr,hs.ge,ht.le,ha,fun k => ⟨(hChildren k).1,hc k⟩⟩
      · have mono : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun k => (hChildren k).1)
        have hx : ∃ k : Fin r,B^h<c k.succ-c k.castSucc := by
          classical
          by_contra hh
          have hTot := total_cut_length c (B^h) (fun k => by
            have h := Nat.le_of_not_gt (fun h => hh ⟨k,h⟩)
            have h' := (hChildren k).1
            omega)
          rw [hs,ht] at hTot
          have hN := Nat.mul_le_mul_right (B^h) (Nat.le_of_not_gt hr)
          rw [←pow_succ'] at hN
          omega
        obtain ⟨k,hk⟩ := hx
        obtain ⟨r',c',a,hr',hs',ht',ha,hc⟩ :=
          ih (hChildren k).2 (hChildren k).1.le hk
        have h1 : i≤c k.castSucc := by rw [←hs]; exact mono.monotone (Fin.zero_le _)
        have h2 : c k.succ≤j := by rw [←ht]; exact mono.monotone (Fin.le_last _)
        exact ⟨r',c',a,hr',h1.trans hs',ht'.trans h2,ha,hc⟩

variable {n : ℕ} (q : ShorteningTape p n) (t : PosWord A→ₙ* T)

omit [Fintype T] in
private theorem adjacent_to_walk {r : ℕ} (c : Fin (r+1)→ℕ) (a : PairValue T)
    (idem : a*a=a) (hc : ∀ k : Fin r,c k.castSucc<c k.succ ∧ q.walk t (c k.castSucc) (c k.succ-c k.castSucc)=a) :
    ∀ i j : Fin (r+1), i<j → q.walk t (c i) (c j-c i)=a := by
  have hm : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun k => (hc k).1)
  intro i j hij
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  have eqj : j.val=i.val+1+d := hd
  clear hd
  induction d generalizing j with
  | zero =>
    let k : Fin r := ⟨i.val,by have := j.isLt; omega⟩
    have hI : k.castSucc=i := Fin.ext rfl
    have hJ : k.succ=j := Fin.ext (by simpa using eqj.symm)
    rw [←hI,←hJ]
    exact (hc k).2
  | succ d ih =>
    let j' : Fin (r+1) := ⟨i.val+1+d,by have := j.isLt; omega⟩
    have hj : j'.val+1=j.val := by dsimp [j']; omega
    let k : Fin r := ⟨j'.val,by have := j.isLt; omega⟩
    have hI : k.castSucc=j' := Fin.ext rfl
    have hJ : k.succ=j := Fin.ext hj
    have hEnd := (hc k).2
    rw [hI,hJ] at hEnd
    have hIJ : i<j' := by change i.val< i.val+1+d; omega
    have hJ' : j'<j := by change j'.val<j.val; omega
    have hFirst := ih j' hIJ rfl
    rw [q.walk_splits t (hm.monotone hIJ.le) (hm.monotone hJ'.le),hFirst,hEnd,idem]

private theorem sublist_of_fn {r : ℕ} (c : Fin (r+1)→ℕ) (h : StrictMono c) (k : ℕ) (hk : k≤r) :
    (List.ofFn (fun i : Fin (k+1) => c (Fin.castLE (Nat.succ_le_succ hk) i))).Pairwise (·<·) := by
  apply List.pairwise_ofFn.mpr
  intro i j hi
  exact h (show (Fin.castLE (Nat.succ_le_succ hk) i : Fin (r+1))<Fin.castLE (Nat.succ_le_succ hk) j from hi)

theorem safe_chain_from_tree (C : Tests T)
    (hSafe : ∀ i (hi : i<n), ∃ a∈safeIdeal C,((q.block i hi).colours t).1=(a : WithOne T))
    (height : ℕ) (tree : GoodTree (fun i j => q.walk t i (j-i)) height 0 n)
    (hBig : (2*(Fintype.card T).factorial)^height<n) : Nonempty (q.SafeChain t C) := by
  let m := (Fintype.card T).factorial
  have hm : 0<m := Nat.factorial_pos _
  obtain ⟨r,c,a,hr,_,hLast,ha,hc⟩ := many_children tree (2*m) (by omega) (Nat.zero_le n)
    (by simpa [m] using hBig)
  let k := 2*m+1
  have hk : k≤r := hr
  let use (i : Fin (k+1)) := c (Fin.castLE (Nat.succ_le_succ hk) i)
  have hm₀ : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun i => (hc i).1)
  have hm' : StrictMono use := fun _ _ h => hm₀ h
  have hFit (i : Fin (k+1)) : use i≤n :=
    (hm₀.monotone (Fin.le_last _)).trans hLast
  let i := use 0
  let j := use (Fin.last k)
  have hij : i<j := hm' (by apply Fin.lt_def.mpr; simp [k])
  have hCol (u v : Fin (k+1)) (huv : u<v) : q.walk t (use u) (use v-use u)=a :=
    adjacent_to_walk q t c a ha hc _ _ huv
  have hC : q.walk t i (j-i)=a := hCol 0 (Fin.last k) (by apply Fin.lt_def.mpr; simp [k])
  obtain ⟨e,he,hce⟩ := q.walk_before_safe t C hSafe hij (hFit _)
  obtain ⟨b,hb⟩ := q.block_for_interval t hij (hFit _)
  have hbEq : b.colours t=a := hb.trans hC
  let u := b.edit.positiveFactor b.pos b.fit
  let f := t u
  have hf : a.2=(f : WithOne T) := (congrArg Prod.snd hbEq).symm.trans (extendTyping_pos t u)
  have he' : a.1=(e : WithOne T) := (congrArg Prod.fst hC).symm.trans hce
  have hColours : a=((e : WithOne T),(f : WithOne T)) := Prod.ext he' hf
  have hId : e*e=e := WithOne.coe_inj.mp (by simpa only [hColours,Prod.mul_def,WithOne.coe_mul] using congrArg Prod.fst ha)
  let tail := List.ofFn (fun v : Fin k => use v.succ)
  have hAll : List.ofFn use=i::tail := List.ofFn_succ
  have ht : (i::tail).Pairwise (·<·) := hAll ▸ sublist_of_fn c hm₀ k hk
  have hPairs : (i::tail).Pairwise (fun i j => q.walk t i (j-i)=((e : WithOne T),(f : WithOne T))) := by
    rw [←hAll]
    apply List.pairwise_ofFn.mpr
    intro a b hab
    exact (hCol a b hab).trans hColours
  have hTL : tail.length=2*m+1 := by simp [tail,k]
  have hMem (v : ℕ) (hv : v∈tail) : v≤n := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hFit _
  obtain ⟨chain,hChain⟩ := q.extract_chain t e f i tail (hFit _) hMem ht hPairs
  have hEnd : tail.getLastD i=j := by
    unfold tail j
    have hne : List.ofFn (fun v : Fin k => use v.succ)≠[] := by
      intro h
      have hZ := congrArg List.length h
      rw [List.length_ofFn,List.length_nil] at hZ
      dsimp [k] at hZ
      omega
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getLast hne,Option.getD_some,List.getLast_ofFn]
    congr 1
  have hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p (q.cut i) (q.cut j)).factor)=(e : WithOne T) :=
    (congrArg Prod.fst hbEq).trans he'
  have hChain' : ∃ w : ShortChain p (q.cut i) (q.cut j) (2*m+1),w.homogeneous t e f := by
    rw [←hEnd,←hTL]
    exact ⟨chain,hChain⟩
  obtain ⟨chain',hChain'⟩ := hChain'
  exact ⟨⟨i,j,hij,hFit _,e,f,hId,he,hOld,chain',hChain'⟩⟩

/-- The exact printed cutoff, with the cited factorization-tree
height made explicit. The primary, uniform Ramsey bound does not
depend on this imported mathematical hypothesis. -/
theorem safe_width_of_forest_height (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p))
    (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T))
    (hForest : ∀ u : ShorteningTape p ds.length,
      GoodTree (fun i j => u.walk t i (j-i)) (3*(Fintype.card T)^2) 0 ds.length) :
    ds.length≤(2*(Fintype.card T).factorial)^(3*(Fintype.card T)^2) := by
  by_contra h
  have hn : ds≠[] := fun he => h (by simp [he])
  obtain ⟨u,hBounds,hStates⟩ := tape_of_designated t C ds hn hOrder hSpan hFit hSafe
  obtain ⟨w⟩ := safe_chain_from_tree u t C hStates _ (hForest u) (Nat.lt_of_not_ge h)
  obtain ⟨d,hD,hPass⟩ := u.shortening_in_slot t C P hP w
    (hBounds w.i (w.lt.le.trans w.fit)).1 (hBounds w.j w.fit).2 hFit hOld
  exact (Nat.not_le_of_gt hD) (hMinimal d hPass)

end P13.OneHole.ForestCut
