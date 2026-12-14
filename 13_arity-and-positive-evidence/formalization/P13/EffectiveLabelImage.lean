import P13.RegularTupleDFAs
import P13.DiagnosticSupport.CayleyShortPaths
import P13.MeteredFixedOperators

/-! Compute the image typing of Corollary 7.7, rather than selecting
a finite enumeration by choice. Saturation starts with positive
letter actions; the empty action enters only when positively
realized. A shortest path has no repeated state. -/
namespace P13.RegularTupleLabels

open P11.FixedTyping
open P11.FixedTyping.Cayley

variable {A S : Type*} [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S]

def act (s : PosWord A→ₙ* S) (p : S) (a : A) : S := p*s (letter a)

def imageStage (s : PosWord A→ₙ* S) : ℕ→Finset S
  | 0 => Finset.univ.image (fun a => s (letter a))
  | n+1 =>
    let prev := imageStage s n
    prev ∪ prev.biUnion (fun p => Finset.univ.image (act s p))

omit [Fintype S] in
theorem imageStage_exact (s : PosWord A→ₙ* S) (n : ℕ) (q : S) :
    q∈imageStage s n ↔ ∃ (a : A) (w : List A), w.length≤n ∧ run (act s) (s (letter a)) w=q := by
  induction n generalizing q with
  | zero =>
    simp only [imageStage,Finset.mem_image,Finset.mem_univ,true_and,Nat.le_zero,List.length_eq_zero_iff]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,[],rfl,ha⟩,fun ⟨a,w,hw,ha⟩ => ⟨a,by subst w; exact ha⟩⟩
  | succ n ih =>
    rw [imageStage,Finset.mem_union]
    constructor
    · rintro (hq|hq)
      · obtain ⟨a,w,hw,h⟩ := (ih q).mp hq
        exact ⟨a,w,hw.trans (Nat.le_succ _),h⟩
      · obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hq
        obtain ⟨a,w,hw,h⟩ := (ih p).mp hp
        refine ⟨a,w++[b],by simpa using Nat.succ_le_succ hw,?_⟩
        rw [run_append,h]
        exact hb
    · rintro ⟨a,w,hLen,h⟩
      by_cases hh : w.length≤n
      · exact .inl ((ih q).mpr ⟨a,w,hh,h⟩)
      · have hn : w≠[] := by rintro rfl; exact hh (Nat.zero_le _)
        let v := w.dropLast
        let b := w.getLast hn
        have hv : v++[b]=w := List.dropLast_append_getLast hn
        rw [←hv] at hLen h
        let p := run (act s) (s (letter a)) v
        simp only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right] at hLen
        have hp : p∈imageStage s n := (ih p).mpr ⟨a,v,hLen,rfl⟩
        apply Or.inr
        refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,?_⟩⟩
        rw [run_append] at h
        exact h

def headed (a : A) (w : List A) : PosWord A :=
  ⟨FreeMonoid.ofList (a::w),fun h => List.cons_ne_nil a w (congrArg FreeMonoid.toList h)⟩

omit [Fintype A] [Fintype S] [DecidableEq S] in
private theorem run_in_extension (s : PosWord A→ₙ* S) (p : S) (w : List A) :
    ((run (act s) p w : S) : WithOne S)=(p : WithOne S)*extendTyping s (FreeMonoid.ofList w) := by
  induction w generalizing p with
  | nil => simp
  | cons b w ih =>
    rw [run_cons,ih,act,WithOne.coe_mul,mul_assoc,FreeMonoid.ofList_cons,map_mul]
    rw [show FreeMonoid.of b=(letter b).val from rfl,extendTyping_pos]

omit [Fintype A] [Fintype S] [DecidableEq S] in
theorem headed_exact (s : PosWord A→ₙ* S) (a : A) (w : List A) :
    run (act s) (s (letter a)) w=s (headed a w) := by
  apply WithOne.coe_inj.mp
  rw [run_in_extension,←extendTyping_pos s (headed a w)]
  change _=extendTyping s (FreeMonoid.ofList (a::w))
  rw [FreeMonoid.ofList_cons,map_mul,show FreeMonoid.of a=(letter a).val from rfl,extendTyping_pos]

def positiveImage (s : PosWord A→ₙ* S) : Finset S := imageStage s (Fintype.card S-1)

theorem positiveImage_exact (s : PosWord A→ₙ* S) (q : S) :
    q∈positiveImage s ↔ q∈s.srange := by
  rw [positiveImage,imageStage_exact]
  constructor
  · rintro ⟨a,w,_,h⟩
    exact ⟨headed a w,(headed_exact s a w).symm.trans h⟩
  · rintro ⟨z,rfl⟩
    cases hz : z.val.toList with
    | nil =>
      exact (z.property (FreeMonoid.toList.injective hz)).elim
    | cons a w =>
      have hZ : z=headed a w := Subtype.ext (FreeMonoid.toList.injective hz)
      obtain ⟨v,hv,hTrace⟩ := exists_simple (act s) (p:=s (letter a)) (q:=s z)
        ⟨w, (headed_exact s a w).trans (congrArg s hZ).symm⟩
      exact ⟨a,v,by have := simple_length_le _ _ _ hTrace; omega,hv⟩

def effectiveImage (s : PosWord A→ₙ* S) : Fintype s.srange :=
  Fintype.ofFinset (positiveImage s) (positiveImage_exact s)

section DFA
variable {B : Type} {J : Type*} {Qj : J→Type*}
variable [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
variable [∀ j,Fintype (Qj j)] [∀ j,DecidableEq (Qj j)]

local instance endActionFintype (j : J) : Fintype ((Function.End (Qj j))ᵐᵒᵖ) :=
  Fintype.ofEquiv (Qj j→Qj j) MulOpposite.opEquiv

local instance endActionEq (j : J) : DecidableEq ((Function.End (Qj j))ᵐᵒᵖ) :=
  fun x y => by
    letI : DecidableEq (Function.End (Qj j)) := inferInstanceAs (DecidableEq (Qj j→Qj j))
    exact decidable_of_iff (MulOpposite.unop x=MulOpposite.unop y) MulOpposite.unop_injective.eq_iff

def effectiveDfaImage (Ds : ∀ j,DFA (B⊕Unit) (Qj j)) :
    Fintype (serializedType (jointAction Ds)).srange :=
  effectiveImage (serializedType (jointAction Ds))

open P11.WordWork P13.MCFG.TupleLearning.Candidates
open P13.MCFG.TupleLearning.NativeLearner P13.MCFG.TupleLearning.NativeLearner.Metered

local instance dfaWordEq : DecidableEq (Word B) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def effectiveDfaRun (Ds : ∀ j,DFA (B⊕Unit) (Qj j)) (allowance : ℕ)
    (alphabet : List B) (K : List (Word B)) {f : ℕ} (hf : 0<f) (R : ℕ)
    (w : Word B) : Work Bool :=
  letI := effectiveDfaImage Ds
  fixedReducedRun (compiledType (jointAction Ds)) allowance alphabet K hf R w

def effectiveDfaRuntime (Ds : ∀ j,DFA (B⊕Unit) (Qj j)) (allowance f R : ℕ)
    (alphabet : List B) (D n : ℕ) : ℕ :=
  letI := effectiveDfaImage Ds
  fixedReducedRuntime (compiledType (jointAction Ds)) allowance f R alphabet D n

theorem effectiveDfaRun_steps (Ds : ∀ j,DFA (B⊕Unit) (Qj j)) (allowance : ℕ)
    (alphabet : List B) (ha : ∀ a,a∈alphabet) (K : List (Word B)) {f : ℕ} (hf : 0<f) (R : ℕ)
    (w : Word B) :
    (effectiveDfaRun Ds allowance alphabet K hf R w).steps≤
      effectiveDfaRuntime Ds allowance f R alphabet (mass K) w.length := by
  letI := effectiveDfaImage Ds
  exact fixedReducedRun_steps (compiledType (jointAction Ds)) allowance alphabet ha K hf R w

theorem effectiveDfaRun_exact (Ds : ∀ j,DFA (B⊕Unit) (Qj j)) (allowance : ℕ)
    (alphabet : List B) (ha : ∀ a,a∈alphabet) {f : ℕ} (hf : 0<f) (R : ℕ) :
    letI := effectiveDfaImage Ds
    let s := compiledType (jointAction Ds)
    let c := P13.blockLength B (serializedType (jointAction Ds)).srange
    let k := Fintype.card B^c
    ∃ Reg : RegularExpression B,
      (∀ w : Word B,w.toList∈Reg.matches' ↔ P13.Collect.OnePowerShape c k w) ∧
      (∀ w : Word B,(P13.Collect.normalize s w).toList∈Reg.matches') ∧
      (∀ K w, (effectiveDfaRun Ds allowance alphabet K hf R w).value=
        reducedAccepts (inventory (P13.Collect.ShapeRecognizer.shapeBlocks alphabet c k)
          Reg (maximumLength K.toFinset)) hf s K.toFinset R w) := by
  letI := effectiveDfaImage Ds
  exact fixedReducedRun_exact (compiledType (jointAction Ds)) allowance alphabet ha hf R

end DFA

end P13.RegularTupleLabels
