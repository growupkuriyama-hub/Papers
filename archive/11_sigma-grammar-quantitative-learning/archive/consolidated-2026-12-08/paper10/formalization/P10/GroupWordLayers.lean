import P10.IndexedProducts
import P10.GroupWords
import P10.QuotientEmbedding
import P10.CancellativeLayer

namespace P10

structure GroupWordExtension {S : Signature.{0}} (Q G : Type) [Group G] where
  quotient : Algebra S Q
  word : (f : S.Symbol) → (Fin (S.arity f) → Q) → GroupWord (Fin (S.arity f)) G
  linear : ∀ f v i, ((word f v).letters.count i)=1

variable {S : Signature.{0}} {Q G : Type} [Group G]

def GroupWordExtension.algebra (e : GroupWordExtension (S := S) Q G) : Algebra S (Q × G) :=
  ⟨fun f v => let b := fun i => (v i).1
             (e.quotient.op f b,(e.word f b).value fun i => (v i).2)⟩

def GroupWordExtension.fibre (e : GroupWordExtension (S := S) Q G) :
    ObserverCongruence e.algebra where
  eqv := ⟨fun x y => x.1=y.1,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
  compatible := fun f _ _ h => congrArg (e.quotient.op f) (funext h)

def LinearPolynomial.firstValue (a : Algebra S Q) {H : Type}
    (b : H → Q) : LinearPolynomial S (Q × G) H → Q
  | .param p => p.1
  | .hole => b PUnit.unit
  | .fork f cs => a.op f fun i => (cs i).firstValue a (fun k => b ⟨i,k⟩)

def LinearPolynomial.extensionWord (e : GroupWordExtension (S := S) Q G) {H : Type}
    (b : H → Q) : LinearPolynomial S (Q × G) H → GroupWord H G
  | .param p => [.constant p.2]
  | .hole => [.letter PUnit.unit GroupTransform.identity]
  | .fork f cs =>
    let q := fun i => (cs i).firstValue e.quotient (fun k => b ⟨i,k⟩)
    (e.word f q).substitute fun i =>
      ((cs i).extensionWord e (fun k => b ⟨i,k⟩)).rename (Sigma.mk i)

theorem LinearPolynomial.extensionWord_value (e : GroupWordExtension (S := S) Q G)
    {H : Type} (c : LinearPolynomial S (Q × G) H) (b : H → Q) (x : H → Q × G)
    (hx : ∀ i, (x i).1=b i) :
    c.value e.algebra x =
      (c.firstValue e.quotient b,(c.extensionWord e b).value (fun i => (x i).2)) := by
  induction c with
  | param p => simp [LinearPolynomial.value,firstValue,extensionWord,GroupWord.value_cons,WordAtom.eval]
  | hole =>
    simp [LinearPolynomial.value,firstValue,extensionWord,GroupWord.value_cons,WordAtom.eval,
      GroupTransform.identity]
    exact Prod.ext (hx PUnit.unit) rfl
  | fork f cs ih =>
    have hc (i : Fin (S.arity f)) :=
      ih i (fun k => b ⟨i,k⟩) (fun k => x ⟨i,k⟩) (fun k => hx ⟨i,k⟩)
    rw [LinearPolynomial.value,funext hc]
    simp only [GroupWordExtension.algebra,firstValue,extensionWord,
      GroupWord.value_substitute, GroupWord.value_rename, Function.comp_def]

theorem LinearPolynomial.extensionWord_count (e : GroupWordExtension (S := S) Q G)
    {H : Type} (c : LinearPolynomial S (Q × G) H) (b : H → Q) :
    ∀ [DecidableEq H] (i : H), (c.extensionWord e b).letters.count i=1 := by
  classical
  induction c with
  | param => intro _ i; exact i.elim
  | hole =>
    intro inst i
    cases i
    exact List.count_singleton_self
  | @fork f H cs ih =>
    intro inst i
    obtain ⟨j,k⟩ := i
    simp only [extensionWord,GroupWord.count_substitute,e.linear,Nat.one_mul]
    have hi (l : Fin (S.arity f)) :
        (GroupWord.rename (Sigma.mk l) ((cs l).extensionWord e (fun h => b ⟨l,h⟩))).letters.count
          ⟨j,k⟩ = if l=j then 1 else 0 := by
      rw [GroupWord.count_sigma_rename]
      by_cases he : l=j
      · subst l
        simp only [dif_pos rfl,if_true]
        exact ih j _ k
      · simp [he]
    simp [hi]

def GroupWord.readSecond {H : Type} : GroupWord H G → ReadProduct H (Q × G) G
  | [] => ReadProduct.scalar 1
  | .constant p :: w => (readSecond w).prepend p
  | .letter i f :: w => (ReadProduct.oneRead i (fun g => f.run g.2)).append (readSecond w)

@[simp] theorem GroupWord.readSecond_value {H : Type} (w : GroupWord H G) (x : H → Q × G) :
    w.readSecond.value x = w.value (fun i => (x i).2) := by
  induction w with
  | nil => simp [readSecond]
  | cons a w ih =>
    cases a <;> simp [readSecond,GroupWord.value_cons,WordAtom.eval,ih]

@[simp] theorem GroupWord.readSecond_labels {H : Type} (w : GroupWord H G) :
    (w.readSecond (Q := Q)).labels=w.letters := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | constant p => simpa only [readSecond,ReadProduct.labels_prepend] using ih
    | letter i f =>
      simp only [readSecond,ReadProduct.labels_append,ReadProduct.labels_oneRead,ih]
      rfl

theorem GroupWordExtension.sequentialAbelian (e : GroupWordExtension (S := S) Q G) :
    e.fibre.SequentialAbelian := by
  classical
  intro H hH c base
  let b := fun i => (base i).1
  let w : ReadProduct H (Q×G) G := (c.extensionWord e b).readSecond
  have he (x : H → Q×G) (hx : ∀ i, (x i).1=b i) :
      c.value e.algebra x = (c.firstValue e.quotient b,w.value x) := by
    simpa only [w,GroupWord.readSecond_value] using c.extensionWord_value e b x hx
  have hcount (i : H) : w.labels.count i=1 := by
    simp only [w,GroupWord.readSecond_labels]
    exact c.extensionWord_count _ _ _
  have nd : w.labels.Nodup := List.nodup_iff_count_le_one.mpr
    (fun i => (hcount i).le)
  have all (i : H) : i∈w.labels := List.count_pos_iff.mp (by rw [hcount]; decide)
  let E := w.order nd all
  refine ⟨E,fun l u v y z hlu _ hv hy hz hh => ?_⟩
  let x₁ (i : H) := if (E i).val < l then v i else z i
  let x₂ (i : H) := if (E i).val < l then v i else
    if (E i).val < u then y i else z i
  let x₃ (i : H) := if l ≤ (E i).val ∧ (E i).val < u then y i else z i
  have h₁ (i : H) : (x₁ i).1=b i := by
    by_cases hi : (E i).val < l
    · simpa only [x₁,if_pos hi] using (hv i).symm
    · simpa only [x₁,if_neg hi] using (hz i).symm
  have h₂ (i : H) : (x₂ i).1=b i := by
    by_cases hi : (E i).val < l <;> by_cases hj : (E i).val < u
    · simpa only [x₂,if_pos hi] using (hv i).symm
    · simpa only [x₂,if_pos hi] using (hv i).symm
    · simpa only [x₂,if_neg hi,if_pos hj] using (hy i).symm
    · simpa only [x₂,if_neg hi,if_neg hj] using (hz i).symm
  have h₃ (i : H) : (x₃ i).1=b i := by
    by_cases hi : l ≤ (E i).val ∧ (E i).val < u
    · simpa only [x₃,if_pos hi] using (hy i).symm
    · simpa only [x₃,if_neg hi] using (hz i).symm
  change c.value e.algebra x₁ = c.value e.algebra x₂ at hh
  rw [he _ h₁,he _ h₂] at hh
  change c.value e.algebra z = c.value e.algebra x₃
  rw [he _ (fun i => (hz i).symm),he _ h₃]
  exact congrArg (Prod.mk (c.firstValue e.quotient b))
    (w.transfer nd all l u hlu v y z (congrArg Prod.snd hh))

theorem WordObserver.total_sequentialAbelian {a : Algebra S G}
    (w : WordObserver a) (hw : w.Linear) :
    (ObserverCongruence.total a).SequentialAbelian := by
  let e : GroupWordExtension (S := S) PUnit G :=
    ⟨⟨fun _ _ => PUnit.unit⟩,fun f _ => w.word f,fun f _ i => hw f i⟩
  let E : ObserverEmbedding a e.algebra := ⟨fun g => (PUnit.unit,g),
    fun _ _ he => congrArg Prod.snd he,fun f v => by
      change (PUnit.unit,a.op f v)=(PUnit.unit,(w.word f).value v)
      rw [w.value_word]⟩
  exact ObserverCongruence.seqAbelian_of_same_relation (e := e.fibre.pullback E)
    (fun _ _ => ⟨fun _ => trivial,fun _ => rfl⟩) (e.sequentialAbelian.pullback E)

end P10
