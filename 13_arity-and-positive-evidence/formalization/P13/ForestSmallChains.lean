import P13.ForestUnconditionalWidth
import P13.ShortIdempotentExponent

/-! A safe forest node needs only enough children to realize one
idempotent power. The exponent is selected after the before and
after types are known. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation
open P13.OneHole.ForestCut

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

namespace ShorteningTape
variable {n : ℕ} (q : ShorteningTape p n)

structure SmallSafeChain (t : PosWord A →ₙ* T) (C : Tests T) where
  i : ℕ
  j : ℕ
  lt : i<j
  fit : j≤n
  e : T
  f : T
  m : ℕ
  pos : 0 < m
  bound : m≤Fintype.card T
  idem : e*e=e
  safe : e∈safeIdeal C
  powerIdem : ((e*f*e : T) : WithOne T)^m*((e*f*e : T) : WithOne T)^m=
    ((e*f*e : T) : WithOne T)^m
  oldType : extendTyping t (FreeMonoid.ofList
    (ParseChange.unchanged p (q.cut i) (q.cut j)).factor)=(e : WithOne T)
  chain : ShortChain p (q.cut i) (q.cut j) (2*m+1)
  homogeneous : chain.homogeneous t e f

variable (t : PosWord A→ₙ* T)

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

theorem small_chain_from_tree (C : Tests T)
    (hSafe : ∀ i (hi : i<n), ∃ a∈safeIdeal C,((q.block i hi).colours t).1=(a : WithOne T))
    (height : ℕ) (tree : GoodTree (fun i j => q.walk t i (j-i)) height 0 n)
    (hBig : (2*Fintype.card T)^height<n) : Nonempty (q.SmallSafeChain t C) := by
  let N := Fintype.card T
  have hn : 0<N := by
    by_contra h
    have hPos : 0<n := (Nat.zero_le _).trans_lt hBig
    obtain ⟨e,_,_⟩ := hSafe 0 hPos
    exact h (Fintype.card_pos_iff.mpr ⟨e⟩)
  obtain ⟨r,c,a,hr,_,hLast,ha,hc⟩ := many_children tree (2*N) (by omega) (Nat.zero_le n) hBig
  have hcM : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun i => (hc i).1)
  let o : Fin r := ⟨0,by omega⟩
  have hF : c o.succ≤n := (hcM.monotone (Fin.le_last _)).trans hLast
  obtain ⟨e,he,hce⟩ := q.walk_before_safe t C hSafe (hc o).1 hF
  obtain ⟨b,hb⟩ := q.block_for_interval t (hc o).1 hF
  have hbEq : b.colours t=a := hb.trans (hc o).2
  let u := b.edit.positiveFactor b.pos b.fit
  let f := t u
  have hf : a.2=(f : WithOne T) := (congrArg Prod.snd hbEq).symm.trans (extendTyping_pos t u)
  have he' : a.1=(e : WithOne T) := (congrArg Prod.fst (hc o).2).symm.trans hce
  have hColours : a=((e : WithOne T),(f : WithOne T)) := Prod.ext he' hf
  have hId : e*e=e := WithOne.coe_inj.mp (by
    simpa only [hColours,Prod.mul_def,WithOne.coe_mul] using congrArg Prod.fst ha)
  obtain ⟨m,hm,hSize,hPow⟩ := small_idempotent_exponent (e*f*e)
  let k := 2*m+1
  have hk : k≤r := by dsimp [k,N] at *; omega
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
  obtain ⟨large,hLarge⟩ := q.block_for_interval t hij (hFit _)
  have hLargeEq : large.colours t=a := hLarge.trans hC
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
    (congrArg Prod.fst hLargeEq).trans he'
  have hChain' : ∃ w : ShortChain p (q.cut i) (q.cut j) (2*m+1),w.homogeneous t e f := by
    rw [←hEnd,←hTL]
    exact ⟨chain,hChain⟩
  obtain ⟨chain',hChain'⟩ := hChain'
  exact ⟨⟨i,j,hij,hFit _,e,f,m,hm,hSize,hId,he,hPow,hOld,chain',hChain'⟩⟩


end ShorteningTape
end P13.OneHole
