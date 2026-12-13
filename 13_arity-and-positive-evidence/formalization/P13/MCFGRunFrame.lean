import P13.MCFGRunAssembly

/-! The common context is made of literal letters and the original
component addresses. Its gaps remain positive at every stage.
The heads are not normalized as part of the component residues. -/
namespace P13.MCFG.Record

open P11.FixedTyping
open P13.TupleContext P13.Completion

variable {A S T : Type*} [Semigroup S] [Semigroup T]

structure RunFrame (A : Type*) (h d : ℕ) where
  before : Fragment A d
  blocks : Tuple A (h+1)
  after : Fin (h+1) → {f : Fragment A d // f≠[]}

def RunFrame.layout {h d : ℕ} (F : RunFrame A h d) : Layout A (h+1) d :=
  ⟨F.before,fun i => F.after ⟨i.val,by have hi := i.isLt; omega⟩,(F.after (Fin.last h)).val⟩

theorem RunFrame.fill {h d : ℕ} (F : RunFrame A h d) (r : Tuple A d)
    (x : Tuple A (h+1)) :
    (F.layout.context r).fill x =
      spelling r F.before * (List.ofFn fun i => (x i).val*spelling r (F.after i).val).prod := by
  unfold TupleContext.fill
  rw [List.ofFn_succ',List.ofFn_succ',List.concat_eq_append,List.concat_eq_append,
    List.prod_append,List.prod_append,List.prod_singleton,List.prod_singleton]
  simp only [RunFrame.layout,Layout.context,Nat.add_sub_cancel,Fin.val_last,lt_self_iff_false,
    dif_neg,mul_one,mul_assoc]
  congr 2
  apply congrArg List.prod
  apply congrArg (List.ofFn (n:=h))
  funext i
  have hi : i.val < h := i.isLt
  simp only [Fin.coe_castSucc,hi,dif_pos]
  rfl

/-- The three preserved copies give the explicit nonempty part of
each gap. A list of component holes and fixed material follows. -/
def RunFrame.protected {h d : ℕ} (before : Fragment A d) (blocks : Tuple A (h+1))
    (suffix : Fin (h+1) → Fragment A d) : RunFrame A h d :=
  ⟨before,blocks,fun i =>
    ⟨((blocks i).val^3).toList.map Token.letter ++ suffix i,by
      intro he
      have hn := (List.append_eq_nil_iff.mp he).1
      have hv := (List.map_eq_nil_iff.mp hn)
      have hl := congrArg List.length hv
      change ((blocks i).val^3).length=0 at hl
      rw [P11.FixedTyping.LowerCodeWords.len_pow] at hl
      exact (blocks i).property (FreeMonoid.length_eq_zero.mp (by omega))⟩⟩

/-- The data specific to one reset selection. The after-head
template is shared, but the clipped parts and collected exponents
need not agree. -/
structure RunStage {h d : ℕ} (F : RunFrame A h d) where
  residues : Tuple A d
  cells : Fin (h+1) → List (RunCell A)
  exterior : Fin (h+1) → Word A
  spells : ∀ i,
    spelling residues (F.after i).val =
      (F.blocks i).val^3 * body (F.blocks i).val false (cells i) *
        (F.blocks i).val * exterior i

def RunStage.row {h d : ℕ} {F : RunFrame A h d} (Y : RunStage F) (i : Fin (h+1)) : RunRow A :=
  ⟨F.blocks i,Y.cells i⟩

def RunStage.raw {h d : ℕ} {F : RunFrame A h d} (Y : RunStage F) : Word A :=
  spelling Y.residues F.before * (List.ofFn fun i => (Y.row i).render true * Y.exterior i).prod

def RunStage.extra {h d : ℕ} {F : RunFrame A h d} (Y : RunStage F) (i : Fin (h+1)) : ℕ :=
  moved (Y.cells i)

private theorem prod_mirror {L : Set (Word A)} {n : ℕ} (x y : Fin n → Word A)
    (H : ∀ i, Mirrors L (x i) (y i)) :
    Mirrors L (List.ofFn x).prod (List.ofFn y).prod := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    exact (H 0).mul (ih (fun i => x i.succ) (fun i => y i.succ) (fun i => H i.succ))

theorem RunStage.gather {h d : ℕ} {F : RunFrame A h d} (Y : RunStage F)
    {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (idem : ∀ i, s (F.blocks i)*s (F.blocks i)=s (F.blocks i))
    (occurs : ∀ i, ∃ p q : Word A, p*(F.blocks i).val^4*q∈L) :
    Mirrors L Y.raw ((F.layout.context Y.residues).fill (heads F.blocks Y.extra)) := by
  rw [RunFrame.fill]
  apply Mirrors.mul (Mirrors.refl _ _)
  apply prod_mirror
  intro i
  rw [Y.spells]
  exact (by
    simpa only [RunRow.render,Bool.false_eq_true,if_false,RunStage.row,heads,
      positivePower,RunStage.extra,mul_assoc] using
      ((Y.row i).gather hL (idem i) (occurs i)).mul (Mirrors.refl L (Y.exterior i)))

section Compare
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

/-- Once actual reset words supply the run framing and original
head occurrences, the comparison theorem takes only their raw
membership. In particular it does not assume that the compressed
context passes the tests, or even that it was parsed by the grammar. -/
theorem RunStage.equal_record_equal_raw_length {L : Set (Word A)} {h d upper : ℕ}
    {s : PosWord A →ₙ* S} {t : PosWord A →ₙ* T} {p : List (Atom A T)} {W : Word A}
    (hSub : SubUpTo s L upper) (hTwo : 2≤upper) (hAr : h+1≤upper)
    (hMin : Shortest t L p W) (F : RunFrame A h d)
    (idemS : ∀ i, s (F.blocks i)*s (F.blocks i)=s (F.blocks i))
    (idemT : ∀ i, t (F.blocks i)*t (F.blocks i)=t (F.blocks i))
    (occurs : ∀ i, ∃ l r : Word A, l*(F.blocks i).val^4*r∈L)
    (X Y : RunStage F) (hx : X.raw∈L) (hy : Y.raw∈L)
    (ox : Occurrence t p W (heads F.blocks X.extra))
    (oy : Occurrence t p W (heads F.blocks Y.extra))
    (same : normalRecord s t X.residues=normalRecord s t Y.residues) :
    X.raw.length=Y.raw.length := by
  have h2 : SubTwo L s := (subAt_two_iff s L).mp (hSub 2 (by omega) hTwo)
  have mx := X.gather h2 idemS occurs
  have my := Y.gather h2 idemS occurs
  exact mx.length_eq.trans ((equal_records_equal_length s t hSub hTwo (by omega) hAr hMin
    F.layout F.blocks idemS idemT X.residues Y.residues X.extra Y.extra same ox oy
    (mx.membership.mp hx) (my.membership.mp hy)).trans my.length_eq.symm)

end Compare
end P13.MCFG.Record
