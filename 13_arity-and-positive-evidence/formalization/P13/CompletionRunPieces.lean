import P13.CollectShape
import P11.UniformIdempotentPower
import Mathlib.Algebra.Group.WithOne.Basic

/-! Subdivide the bounded spelling of one slot into protected
words and runs. Run identities are positions in this list, not
identities of their block names. -/
namespace P13.Completion

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A S T : Type*} [Semigroup S] [Semigroup T]

inductive MarkedPiece (A : Type*) where
  | fixed (w : Word A)
  | run (block : PosWord A) (extra : ℕ)

def MarkedPiece.word : MarkedPiece A → Word A
  | .fixed w => w
  | .run a e => a.val^(e+6)

def MarkedPiece.marked : MarkedPiece A → ℕ
  | .fixed w => w.length
  | .run a _ => 5*a.val.length

def MarkedPiece.pieces : MarkedPiece A → List (Bool × Word A)
  | .fixed w => [(true,w)]
  | .run a e => [(true,a.val^4),(false,a.val^(e+1)),(true,a.val)]

theorem MarkedPiece.expand_word (p : MarkedPiece A) :
    (p.pieces.map Prod.snd).prod=p.word := by
  cases p with
  | fixed w => simp [MarkedPiece.pieces,MarkedPiece.word]
  | run a e =>
    simp only [MarkedPiece.pieces,MarkedPiece.word,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    calc
      a.val^4*(a.val^(e+1)*a.val) = a.val^4*(a.val^(e+1)*a.val^1) := by rw [pow_one]
      _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega

def MarkedPiece.OK (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) :
    MarkedPiece A → Prop
  | .fixed _ => True
  | .run a _ => a.val.length≤D ∧ s a*s a=s a ∧ t a*t a=t a

def runWords (ps : List (MarkedPiece A)) : Word A := (ps.map MarkedPiece.word).prod

def markedCount (ps : List (MarkedPiece A)) : ℕ := (ps.map MarkedPiece.marked).sum

def Uniform (s : PosWord A →ₙ* S) (ρ : ℕ) : Prop :=
  ∀ u : PosWord A, (↑(s u) : WithOne S)^ρ*(↑(s u) : WithOne S)^ρ=(↑(s u) : WithOne S)^ρ

theorem exists_uniform_joint [Finite S] [Finite T] (s : PosWord A →ₙ* S)
    (t : PosWord A →ₙ* T) : ∃ ρ : ℕ, 0<ρ ∧ Uniform s ρ ∧ Uniform t ρ := by
  obtain ⟨ρ,hρ,h⟩ := exists_uniform_semigroup_power (S×T)
  refine ⟨ρ,hρ,?_,?_⟩
  · intro u
    have he := congrArg (WithOne.map (MulHom.fst S T)) (h (s u,t u))
    simpa only [map_mul,map_pow,WithOne.map_coe,MulHom.coe_fst,Prod.fst] using he
  · intro u
    have he := congrArg (WithOne.map (MulHom.snd S T)) (h (s u,t u))
    simpa only [map_mul,map_pow,WithOne.map_coe,MulHom.coe_snd,Prod.snd] using he

theorem split_period_power (u : Word A) (e ρ : ℕ) :
    u^e=(u^ρ)^(e/ρ)*u^(e%ρ) := by
  rw [←pow_mul,←pow_add,Nat.div_add_mod]

theorem remainder_bounded (u : Word A) (e ρ c : ℕ)
    (hρ : 0<ρ) (hc : u.length≤c) :
    (u^(e%ρ)).length≤c*(ρ-1) := by
  rw [len_pow]
  exact Nat.mul_le_mul hc (by have h := Nat.mod_lt e hρ; omega)

private theorem idem_on_block (s : PosWord A →ₙ* S) (u a : PosWord A) {ρ : ℕ}
    (ha : a.val=u.val^ρ) (hs : Uniform s ρ) :
    s a*s a=s a := by
  have hl : (↑(s a) : WithOne S)=(↑(s u) : WithOne S)^ρ := by
    rw [←extendTyping_pos,ha,map_pow]
    exact congrArg (· ^ ρ) (extendTyping_pos s u)
  exact WithOne.coe_inj.mp (by rw [WithOne.coe_mul,hl]; exact hs u)

/-- The entire power is either short or yields a distinguished
head and a nonempty unmarked interior. Even the short case
marks at most six block lengths, including its remainder. -/
theorem split_bounded_power (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    {ρ c : ℕ} (hρ : 0<ρ) (hs : Uniform s ρ) (ht : Uniform t ρ)
    (u : Word A) (hu : u.length≤c) (e : ℕ) :
    ∃ ps : List (MarkedPiece A), runWords ps=u^e ∧
      markedCount ps≤6*(c*ρ) ∧ (∀ p∈ps, p.OK s t (c*ρ)) := by
  classical
  by_cases he : u=1
  · subst u
    refine ⟨[],by simp [runWords],by simp [markedCount],by simp⟩
  let a : PosWord A := ⟨u^ρ,fun h => he (FreeMonoid.length_eq_zero.mp (by
    have hh := congrArg FreeMonoid.length h
    rw [len_pow,FreeMonoid.length_one] at hh
    exact (Nat.mul_eq_zero.mp hh).resolve_right hρ.ne'))⟩
  have ha : a.val=u^ρ := rfl
  have hl : a.val.length≤c*ρ := by rw [ha,len_pow]; exact Nat.mul_le_mul_right _ hu
  have hRem : (u^(e%ρ)).length≤c*ρ :=
    (remainder_bounded u e ρ c hρ hu).trans (Nat.mul_le_mul_left _ (Nat.sub_le ρ 1))
  by_cases hn : 6≤e/ρ
  · let k := e/ρ-6
    have hk : k+6=e/ρ := by dsimp only [k]; omega
    refine ⟨[.run a k,.fixed (u^(e%ρ))],?_,?_,?_⟩
    · simp only [runWords,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        MarkedPiece.word,mul_one,hk,ha]
      exact (split_period_power u e ρ).symm
    · simp only [markedCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        MarkedPiece.marked,add_zero,Nat.succ_mul,one_mul]
      omega
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨hl,idem_on_block s ⟨u,he⟩ a ha hs,idem_on_block t ⟨u,he⟩ a ha ht⟩
      · trivial
  · refine ⟨[.fixed (u^e)],by simp [runWords,MarkedPiece.word],?_,by
      intro p hp; rw [List.mem_singleton.mp hp]; trivial⟩
    have hm : (a.val^(e/ρ)).length≤5*(c*ρ) := by
      rw [len_pow,Nat.mul_comm 5]
      exact Nat.mul_le_mul hl (by omega)
    have hdecomp : u^e=a.val^(e/ρ)*u^(e%ρ) := by rw [ha]; exact split_period_power u e ρ
    simp only [markedCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      MarkedPiece.marked,add_zero]
    rw [hdecomp,FreeMonoid.length_mul]
    omega


theorem runWords_append (p q : List (MarkedPiece A)) :
    runWords (p++q)=runWords p*runWords q := by simp [runWords,List.prod_append]

theorem markedCount_append (p q : List (MarkedPiece A)) :
    markedCount (p++q)=markedCount p+markedCount q := by simp [markedCount,List.sum_append]

/-- The exact factorization used by the marked-word argument comes
from any bounded spelling of the original slot. One constant
period works uniformly over all its factors. -/
theorem refine_shape (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    {ρ c b : ℕ} (hρ : 0<ρ) (hs : Uniform s ρ) (ht : Uniform t ρ)
    {w : Word A} (h : BoundedShape c b w) :
    ∃ ps : List (MarkedPiece A), runWords ps=w ∧ markedCount ps≤6*b*(c*ρ) ∧
      (∀ p∈ps, p.OK s t (c*ρ)) := by
  obtain ⟨base,hb,hc,rfl⟩ := h
  suffices H : ∃ ps : List (MarkedPiece A), runWords ps=Scan.product base ∧
      markedCount ps≤6*base.length*(c*ρ) ∧ (∀ p∈ps, p.OK s t (c*ρ)) by
    obtain ⟨ps,he,hn,ho⟩ := H
    exact ⟨ps,he,hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)),ho⟩
  clear hb
  induction base with
  | nil => exact ⟨[],rfl,Nat.zero_le _,by simp⟩
  | cons p ps ih =>
    obtain ⟨p',hp',hn,hk⟩ := split_bounded_power s t hρ hs ht p.1 (hc p List.mem_cons_self) p.2
    obtain ⟨ps',hps',hm,ho⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    refine ⟨p'++ps',by rw [runWords_append,hp',hps']; rfl,?_,?_⟩
    · rw [markedCount_append]
      have he : 6*(ps.length+1)*(c*ρ)=6*ps.length*(c*ρ)+6*(c*ρ) := by
        rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
      rw [List.length_cons,he]
      omega
    · intro p h
      rcases List.mem_append.mp h with h | h
      · exact hk p h
      · exact ho p h


def expandedWord (ps : List (Bool × Word A)) : Word A := (ps.map Prod.snd).prod

def expandedMarks (ps : List (Bool × Word A)) : ℕ :=
  (ps.map fun p => if p.1 then p.2.length else 0).sum

theorem expandedWord_append (xs ys : List (Bool × Word A)) :
    expandedWord (xs++ys)=expandedWord xs*expandedWord ys := by
  simp [expandedWord,List.prod_append]

theorem expandedMarks_append (xs ys : List (Bool × Word A)) :
    expandedMarks (xs++ys)=expandedMarks xs+expandedMarks ys := by
  simp [expandedMarks,List.sum_append]

theorem MarkedPiece.expand_marks (p : MarkedPiece A) :
    expandedMarks p.pieces=p.marked := by
  cases p with
  | fixed w => simp [expandedMarks,MarkedPiece.pieces,MarkedPiece.marked]
  | run a e =>
    simp only [expandedMarks,MarkedPiece.pieces,MarkedPiece.marked,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,if_true,if_false,Bool.false_eq_true,add_zero,zero_add,len_pow]
    rw [Nat.mul_comm a.val.length 4]
    omega

theorem expand_pieces_word (ps : List (MarkedPiece A)) :
    expandedWord (ps.flatMap MarkedPiece.pieces)=runWords ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,expandedWord_append,ih]
    exact congrArg (· * runWords ps) p.expand_word

theorem expand_pieces_marks (ps : List (MarkedPiece A)) :
    expandedMarks (ps.flatMap MarkedPiece.pieces)=markedCount ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,expandedMarks_append,ih,p.expand_marks]
    rfl

end P13.Completion
