import P13.DiagnosticClassification
import P11.UniformIdempotentPower

/-! Image characterization of transient words for a general faithful
finite right action. The path itself stays among distinct mergeable
pairs at every cut, not just at its two endpoints. -/
namespace P13.Diagnostics
open P11.FixedTyping P11.FixedTyping.LabelledGraph

variable {A Q S : Type*} [Semigroup S]

def actionOne (T : ReadingAction S Q) (x : WithOne S) : Q→Q :=
  WithOne.recOneCoe id T.act x

theorem actionOne_mul (T : ReadingAction S Q) (x y : WithOne S) (q : Q) :
    actionOne T (x*y) q=actionOne T y (actionOne T x q) := by
  cases x using WithOne.recOneCoe <;> cases y using WithOne.recOneCoe
  · rfl
  · rfl
  · rw [mul_one]
    rfl
  · rw [←WithOne.coe_mul]
    exact T.act_mul _ _ _

noncomputable def imagePoints [Fintype Q] (T : ReadingAction S Q) (x : WithOne S) : Finset Q := by
  classical
  exact Finset.univ.image (actionOne T x)

theorem imagePoints_exact [Fintype Q] (T : ReadingAction S Q) (x : WithOne S) (p : Q) :
    p∈imagePoints T x ↔ ∃ q, actionOne T x q=p := by
  classical
  simp [imagePoints]

theorem imagePoints_mul [Fintype Q] (T : ReadingAction S Q) (x y : WithOne S) :
    letI : DecidableEq Q := Classical.decEq _
    imagePoints T (x*y)=(imagePoints T x).image (actionOne T y) := by
  classical
  simp only [imagePoints,Finset.image_image,Function.comp_def]
  congr 1
  exact funext (actionOne_mul T x y)

theorem image_mul_bound [Fintype Q] (T : ReadingAction S Q) (x y : WithOne S) :
    (imagePoints T (x*y)).card≤(imagePoints T x).card ∧
      (imagePoints T (x*y)).card≤(imagePoints T y).card := by
  classical
  constructor
  · rw [imagePoints_mul]
    exact Finset.card_image_le
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨q,rfl⟩ := (imagePoints_exact T (x*y) p).mp hp
    exact (imagePoints_exact T y _).mpr ⟨actionOne T x q,(actionOne_mul T x y q).symm⟩

theorem ideal_image_le [Fintype Q] (T : ReadingAction S Q) (K : MinimalIdeal S)
    {x : S} (hx : x∈K.carrier) (y : S) :
    (imagePoints T (x : WithOne S)).card≤(imagePoints T (y : WithOne S)).card := by
  obtain ⟨a,b,he⟩ := K.mem_principal y hx
  rw [he]
  exact (image_mul_bound T _ _).1.trans (image_mul_bound T _ _).2

private theorem coe_pow_ends [Finite S] (K : MinimalIdeal S) {z : S} (hz : z∈K.carrier)
    (x : S) (n : ℕ) :
    ∃ y∈K.carrier, ((z*x : S) : WithOne S)^(n+1)=↑(y*x) := by
  induction n with
  | zero => exact ⟨z,hz,pow_one _⟩
  | succ j ih =>
    obtain ⟨y,hy,hY⟩ := ih
    exact ⟨y*x*z,K.mul_mem_right (K.mul_mem_right hy),by
      rw [pow_succ,hY,←WithOne.coe_mul]; simp only [mul_assoc]⟩

theorem transient_iff_merge_in_image [Fintype Q] [Finite S] (T : ReadingAction S Q)
    (K : MinimalIdeal S) (x : S) :
    x∉K.carrier ↔
      ∃ p q : Q, p∈imagePoints T (x : WithOne S) ∧ q∈imagePoints T (x : WithOne S) ∧ p≠q ∧
        ∃ y : S, T.act y p=T.act y q := by
  classical
  constructor
  · intro hOut
    by_contra hNo
    have hInj : ∀ y : S, Set.InjOn (T.act y) (imagePoints T (x : WithOne S) : Set Q) := by
      intro y p hp q hq he
      by_contra hn
      exact hNo ⟨p,q,hp,hq,hn,y,he⟩
    obtain ⟨z,hz⟩ := K.nonempty
    letI : Fintype S := Fintype.ofFinite S
    letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
    obtain ⟨n,hn,hIdem⟩ := exists_pos_idempotent_pow (↑(z*x) : WithOne S)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨y,hy,he⟩ := coe_pow_ends K hz x m
    rw [he,←WithOne.coe_mul] at hIdem
    have hIdem' : (y*x)*(y*x)=y*x := WithOne.coe_inj.mp hIdem
    have hFixed (p : Q) (hp : p∈imagePoints T (x : WithOne S)) :
        T.act (y*x) p=p := by
      have ha : T.act (y*x) p∈imagePoints T (x : WithOne S) :=
        (imagePoints_exact T _ _).mpr ⟨T.act y p,(T.act_mul y x p).symm⟩
      apply hInj (y*x) ha hp
      rw [←T.act_mul,hIdem']
    have hX : x*(y*x)=x := T.faithful (funext fun p => by
      rw [T.act_mul]
      exact hFixed _ ((imagePoints_exact T _ _).mpr ⟨p,rfl⟩))
    exact hOut (hX ▸ K.mul_mem_left (K.mul_mem_right hy))
  · rintro ⟨p,q,hp,hq,hNe,y,hY⟩ hx
    have hCard := ideal_image_le T K hx (x*y)
    have hStrict : (imagePoints T (↑(x*y) : WithOne S)).card<
        (imagePoints T (x : WithOne S)).card := by
      rw [WithOne.coe_mul,imagePoints_mul]
      refine lt_of_le_of_ne Finset.card_image_le ?_
      intro hEq
      exact hNe (Finset.injOn_of_card_image_eq hEq hp hq hY)
    exact (not_lt_of_ge hCard) hStrict

/-- The minimum-image lemma stated separately in the revised Paper 13,
for an arbitrary faithful action on a finite set. -/
theorem minimal_ideal_iff_minimum_image [Fintype Q] [Finite S]
    (T : ReadingAction S Q) (K : MinimalIdeal S) (x : S) :
    x∈K.carrier ↔ ∀ y : S,
      (imagePoints T (x : WithOne S)).card≤(imagePoints T (y : WithOne S)).card := by
  constructor
  · exact fun hx => ideal_image_le T K hx
  · intro h
    by_contra hOutside
    obtain ⟨p,q,hp,hq,hNe,y,hEq⟩ := (transient_iff_merge_in_image T K x).mp hOutside
    have hImage := h (x*y)
    classical
    rw [WithOne.coe_mul,imagePoints_mul] at hImage
    exact hNe (Finset.injOn_of_card_image_eq
      (le_antisymm Finset.card_image_le hImage) hp hq hEq)

def StaysMergeable (step : Q→A→Q) (p : Q×Q) (w : List A) : Prop :=
  ∀ a b, w=a++b → Mergeable step (read (pairStep step) p a)

theorem transient_iff_path [Fintype Q] [Finite S] (T : ReadingAction S Q) (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (w : PosWord A) :
    s w∉K.carrier ↔ ∃ p, StaysMergeable (T.step s) p w.val.toList := by
  constructor
  · intro hW
    obtain ⟨u,v,hu,hv,hne,y,he⟩ := (transient_iff_merge_in_image T K (s w)).mp hW
    obtain ⟨p,hp⟩ := (imagePoints_exact T _ _).mp hu
    obtain ⟨q,hq⟩ := (imagePoints_exact T _ _).mp hv
    obtain ⟨t,ht⟩ := onto y
    have hP : read (pairStep (T.step s)) (p,q) w.val.toList=(u,v) := by
      rw [read_pairStep,T.read_positive,T.read_positive]
      exact Prod.ext hp hq
    refine ⟨(p,q),fun a b hab => ?_⟩
    let p' := read (pairStep (T.step s)) (p,q) a
    have hh : read (pairStep (T.step s)) p' b=(u,v) := by
      rw [hab,read_append] at hP
      exact hP
    have hD : p'.1≠p'.2 := by
      intro h
      rw [read_pairStep] at hh
      exact hne ((congrArg Prod.fst hh).symm.trans
        ((congrArg (fun z => read (T.step s) z b) h).trans (congrArg Prod.snd hh)))
    refine ⟨hD,T.act y u,b++t.val.toList,?_⟩
    rw [read_append,hh,read_pairStep,T.read_positive,T.read_positive,ht,he]
  · rintro ⟨p,h⟩
    obtain ⟨hNe,v,t,ht⟩ := h w.val.toList [] (List.append_nil _).symm
    let q := read (pairStep (T.step s)) p w.val.toList
    have hU : q.1∈imagePoints T (s w : WithOne S) := by
      apply (imagePoints_exact T _ _).mpr
      refine ⟨p.1,?_⟩
      change T.act (s w) p.1=(read (pairStep (T.step s)) p w.val.toList).1
      simp only [read_pairStep,T.read_positive]
    have hV : q.2∈imagePoints T (s w : WithOne S) := by
      apply (imagePoints_exact T _ _).mpr
      refine ⟨p.2,?_⟩
      change T.act (s w) p.2=(read (pairStep (T.step s)) p w.val.toList).2
      simp only [read_pairStep,T.read_positive]
    have htNE : t≠[] := by
      rintro rfl
      exact hNe ((congrArg Prod.fst ht).trans (congrArg Prod.snd ht).symm)
    let v' : PosWord A := ⟨FreeMonoid.ofList t,fun h => htNE (congrArg FreeMonoid.toList h)⟩
    have he : T.act (s v') q.1=T.act (s v') q.2 := by
      rw [read_pairStep] at ht
      have hl := T.read_positive s q.1 v'
      have hr := T.read_positive s q.2 v'
      simp only [v',FreeMonoid.toList_ofList] at hl hr
      exact hl.symm.trans ((congrArg Prod.fst ht).trans ((congrArg Prod.snd ht).symm.trans hr))
    exact (transient_iff_merge_in_image T K _).mpr ⟨q.1,q.2,hU,hV,hNe,s v',he⟩

end P13.Diagnostics
