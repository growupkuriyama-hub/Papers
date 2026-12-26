import P13.EditionDec24
import P13.OperatorTexts

/-! Section 3.5. Two permutations of the same five data, evaluated by
the actual first-repeat state machine with the language of Rec_s.
Letters 0,1,2 stand for a,e,b. -/
namespace P13.Examples.Order
open P11 P11.TextLearner P11.FixedTyping P13.WordOperator

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev A := Fin 3
local instance wordDec : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

structure Flags where
  seen : Bool
  odd : Bool
  deriving DecidableEq

instance : Monoid Flags where
  one := ⟨false,false⟩
  mul x y := ⟨x.seen || y.seen, xor x.odd y.odd⟩
  one_mul := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  mul_one := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  mul_assoc := by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def flags : Word A →* Flags := FreeMonoid.lift fun a => ⟨a==1,a==0⟩

def typing : PosWord A →ₙ* Flags where
  toFun x := flags x.val
  map_mul' x y := map_mul flags x.val y.val

def name : ℕ → PosWord A
  | 0 => letter 1
  | i+1 => (letter 0 * name i) * letter 2

def X (i : ℕ) := (name i).val
def small : Finset (Word A) := {X 3,X 4}
def early : Finset (Word A) := insert (X 1) small
def full : Finset (Word A) := insert (X 2) early

private theorem keeps_type {K : Finset (Word A)} {x y : PosWord A}
    (d : Derives typing K x y) : typing x = typing y := by
  induction d with
  | letter => rfl
  | link _ _ ht _ _ _ ih => exact ht.trans ih
  | split _ _ _ ih jh => rw [map_mul,map_mul,ih,jh]

private theorem small_length {K : Finset (Word A)} (hk : K ⊆ small)
    {x y : PosWord A} (d : Derives typing K x y) : x.val.length=y.val.length := by
  induction d with
  | letter => rfl
  | @link x z y u v ht hx hz _ ih =>
    have he : flags (u*x.val*v) = flags (u*z.val*v) := by
      change flags x.val = flags z.val at ht
      rw [map_mul,map_mul,map_mul,map_mul,ht]
    have hl : (u*x.val*v).length=(u*z.val*v).length := by
      have same (p q : Word A) (hp : p∈small) (hq : q∈small) (eq : flags p=flags q) :
          p.length=q.length := by
        simp only [small,Finset.mem_insert,Finset.mem_singleton] at hp hq
        rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | rfl | exact absurd eq (by decide)
      exact same _ _ (hk hx) (hk hz) he
    simp only [FreeMonoid.length_mul] at hl
    omega
  | split _ _ _ ih jh => simp only [PosWord.val_mul,FreeMonoid.length_mul,ih,jh]

private theorem rejects_first {K : Finset (Word A)} (hk : K ⊆ small) :
    ¬ Generates typing K (X 1) := by
  rintro (⟨x,y,hx,hy,d⟩|h)
  · have hl := small_length hk d
    rw [hy] at hl
    have hm := hk hx
    simp only [small,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with he|he <;> rw [he] at hl <;> exact absurd hl (by decide)
  · exact (name 1).property h.1

private theorem no_zero {x y : PosWord A} (d : Derives typing early x y)
    (hx : x.val∈early) (hy : y.val=X 0) : False := by
  induction d with
  | @letter x _ _ _ =>
    rw [hy] at hx
    exact (by decide : X 0 ∉ early) hx
  | @link x z y u v ht ha hb dd ih =>
    have hf : flags x.val = flags (X 0) := by
      rw [←hy]
      exact ht.trans (keeps_type dd)
    have h4 : x.val=X 4 := by
      simp only [early,small,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with he|he|he
      · rw [he] at hf; exact absurd hf (by decide)
      · rw [he] at hf; exact absurd hf (by decide)
      · exact he
    have lim (w : Word A) (h : w∈early) : w.length≤9 := by
      simp only [early,small,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> decide
    have h := lim _ ha
    rw [h4,FreeMonoid.length_mul,FreeMonoid.length_mul,show (X 4).length=9 from rfl] at h
    have hu : u=1 := FreeMonoid.length_eq_zero.mp (by omega)
    have hv : v=1 := FreeMonoid.length_eq_zero.mp (by omega)
    rw [hu,hv,one_mul,mul_one] at hb
    exact ih hb hy
  | @split x z y w _ _ _ _ _ =>
    have h := congrArg FreeMonoid.length hy
    rw [PosWord.val_mul,FreeMonoid.length_mul,show (X 0).length=1 from rfl] at h
    have cy := mt FreeMonoid.length_eq_zero.mp y.property
    have cw := mt FreeMonoid.length_eq_zero.mp w.property
    omega

theorem early_misses_zero : ¬ Generates typing early (X 0) := by
  rintro (⟨x,y,hx,hy,d⟩|h)
  · exact no_zero d hx hy
  · exact (name 0).property h.1

private theorem seen {K : Finset (Word A)} {x : Word A} (h : x∈K) :
    Observed K x := ⟨1,1,by simpa only [one_mul,mul_one] using h⟩

theorem early_has_two : Generates typing early (X 2) := by
  have h4 : X 4 ∈ early := by decide
  have h3 : X 3 ∈ early := by decide
  have h1 : X 1 ∈ early := by decide
  have a : Observed early ((letter 0 : PosWord A).val*(name 3).val*(letter 2).val) := seen h4
  have b : Observed early ((letter 0 : PosWord A).val*(name 0).val*(letter 2).val) := seen h1
  have id1 : Derives typing early (name 1) (name 1) :=
    .split b (.split b.left (.letter 0 rfl b.left.left) (.letter 1 rfl b.left.right))
      (.letter 2 rfl b.right)
  have sub : Derives typing early (name 3) (name 1) :=
    .link (z:=name 1) 1 1 rfl (by simpa only [one_mul,mul_one] using h3)
      (by simpa only [one_mul,mul_one] using h1) id1
  exact .inl ⟨name 4,name 2,h4,rfl,
    .split a (.split a.left (.letter 0 rfl a.left.left) sub) (.letter 2 rfl a.right)⟩

theorem full_has_zero : Generates typing full (X 0) := by
  have h2 : X 2 ∈ full := by decide
  have h4 : X 4 ∈ full := by decide
  let a := FreeMonoid.of (0 : A)
  let b := FreeMonoid.of (2 : A)
  have obs : Observed full (name 0).val := ⟨a*a,b*b,h2⟩
  exact .inl ⟨name 2,name 0,h2,rfl,.link (z:=name 0) (a*a) (b*b) rfl h4 h2 (.letter 1 rfl obs)⟩

def earlyList := [X 4,X 4,X 3,X 1,X 2]
def lateList := [X 4,X 3,X 1,X 2,X 4]

theorem order_matters (M : Machine (Word A))
    (spec : ∀ K w, w∈M.lang K ↔ Generates typing K w) :
    earlyList.Perm lateList ∧ X 0 ∉ M.lang (M.hyp earlyList) ∧ X 0 ∈ M.lang (M.hyp lateList) := by
  have after (xs : List (Word A)) (hs : xs.toFinset=small) :
      (M.run (xs++[X 1])).code=early := by
    have hk : (M.run xs).code ⊆ small := by
      rw [←hs,←M.run_seen]
      exact M.run_code_subset xs
    have hr : M.accepts (M.run xs).code (X 1)=false :=
      Bool.eq_false_iff.mpr (fun e => rejects_first hk ((spec _ _).mp ((M.correct _ _).mp e)))
    rw [M.run_append_one]
    simp only [Machine.step,hr,M.run_seen,hs]
    rfl
  have code : (M.run [X 4,X 4,X 3,X 1]).code=early :=
    after [X 4,X 4,X 3] (by decide)
  have acc : M.accepts early (X 2)=true :=
    (M.correct _ _).mpr ((spec _ _).mpr early_has_two)
  have no : Machine.firstRepeat (M.run [X 4,X 4,X 3,X 1]) (X 2)=false := by
    have hn : X 2 ∉ (M.run [X 4,X 4,X 3,X 1]).seen := by rw [M.run_seen]; decide
    simp only [Machine.firstRepeat,decide_eq_false hn,Bool.and_false]
  have c₁ : M.hyp earlyList=early := by
    change (M.run ([X 4,X 4,X 3,X 1]++[X 2])).code=early
    rw [M.run_append_one]
    simp [Machine.step,no,code,acc]
  have c₂ : M.hyp lateList=full := by
    let xs := [X 4,X 3,X 1,X 2]
    have first : Machine.firstRepeat (M.run xs) (X 4)=true := by
      rw [Machine.firstRepeat,M.run_nodup_noRepeat (s:=xs) (by decide),M.run_seen]
      decide
    change (M.run (xs++[X 4])).code=full
    rw [M.run_append_one]
    simp only [Machine.step,first,Bool.or_true,if_true,M.run_seen]
    decide
  rw [c₁,c₂,spec,spec]
  exact ⟨List.Perm.cons _ ((List.Perm.swap (X 3) (X 4) [X 1,X 2]).trans
    (List.Perm.cons _ ((List.Perm.swap (X 1) (X 4) [X 2]).trans
      (List.Perm.cons _ (List.Perm.swap (X 2) (X 4) []))))),
    early_misses_zero,full_has_zero⟩

open P13.MCFG.TupleLearning P13.MCFG.TupleLearning.NativeLearner
open P13.MCFG.TupleLearning.Candidates

noncomputable def learner : Machine (Word A) :=
  OperatorTexts.machine (ordinaryCode (f:=1) (by decide) typing 2) codeLanguage
    (fun K w => ordinaryAccepts (f:=1) (by decide) typing K 2 w)
    (ordinaryCode_correct (by decide) typing 2)

theorem learner_order :
    earlyList.Perm lateList ∧ X 0 ∉ learner.lang (learner.hyp earlyList) ∧
    X 0 ∈ learner.lang (learner.hyp lateList) := by
  apply order_matters
  intro K w
  change w∈codeLanguage (ordinaryCode (f:=1) (by decide) typing 2 K) ↔ _
  rw [EditionDec24.word_language]
  exact Iff.rfl

end P13.Examples.Order
