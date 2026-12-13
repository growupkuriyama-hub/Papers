import P13.LowerPaddedSubstitution
import Mathlib.Tactic.FinCases

/-! Literal RHS grammar family used for the full language and the
language requiring at least one reduced token. The displayed rule
sizes count all terminal letters of the codewords. -/
namespace P13.Lower.WitnessGrammar

open FreeMonoid SourceParser
variable {A : Type*}

private theorem encode_nil (a b xi : P13.Word A) : encode a b xi []=1 := rfl

private theorem encode_cons (a b xi : P13.Word A) (x : Source) (xs : List Source) :
    encode a b xi (x::xs)=code a b xi x*encode a b xi xs := rfl

inductive NT where
  | all : ℕ → NT
  | required : ℕ → NT
  deriving DecidableEq

def NT.depth : NT → ℕ
  | .all i | .required i => i

def NT.source (q : NT) (w : List Source) : Prop :=
  match q with
  | .all i => SrcWord i w
  | .required i => SrcWord i w ∧ .reduced ∈ w

inductive Key where
  | leaf
  | full : ℕ → Key
  | reduce : ℕ → Key
  | requireReduce : ℕ → Key
  | requireLeft : ℕ → Key
  | requireRight : ℕ → Key
  deriving DecidableEq

def Key.legal (n : ℕ) : Key → Prop
  | .leaf => True
  | .full i | .reduce i | .requireReduce i => i < n
  | .requireLeft i | .requireRight i => i+1 < n

def keys (n : ℕ) : Finset Key :=
  {Key.leaf} ∪ ((Finset.range n).image Key.full ∪ (Finset.range n).image Key.reduce ∪
    (Finset.range n).image Key.requireReduce ∪
    (Finset.range (n-1)).image Key.requireLeft ∪ (Finset.range (n-1)).image Key.requireRight)

@[simp] theorem mem_keys {n : ℕ} {k : Key} : k ∈ keys n ↔ k.legal n := by
  cases k <;> simp [keys, Key.legal] <;> omega

theorem keys_count (n : ℕ) : (keys n).card ≤ 1+5*n := by
  unfold keys
  have hf := Finset.card_image_le (s := Finset.range n) (f := Key.full)
  have hr := Finset.card_image_le (s := Finset.range n) (f := Key.reduce)
  have hrr := Finset.card_image_le (s := Finset.range n) (f := Key.requireReduce)
  have hl := Finset.card_image_le (s := Finset.range (n-1)) (f := Key.requireLeft)
  have hri := Finset.card_image_le (s := Finset.range (n-1)) (f := Key.requireRight)
  have h₀ := Finset.card_union_le ({Key.leaf} : Finset Key)
    ((Finset.range n).image Key.full ∪ (Finset.range n).image Key.reduce ∪
      (Finset.range n).image Key.requireReduce ∪
      (Finset.range (n-1)).image Key.requireLeft ∪ (Finset.range (n-1)).image Key.requireRight)
  have h₁ := Finset.card_union_le
    ((Finset.range n).image Key.full ∪ (Finset.range n).image Key.reduce ∪
      (Finset.range n).image Key.requireReduce ∪ (Finset.range (n-1)).image Key.requireLeft)
    ((Finset.range (n-1)).image Key.requireRight)
  have h₂ := Finset.card_union_le
    ((Finset.range n).image Key.full ∪ (Finset.range n).image Key.reduce ∪
      (Finset.range n).image Key.requireReduce) ((Finset.range (n-1)).image Key.requireLeft)
  have h₃ := Finset.card_union_le
    ((Finset.range n).image Key.full ∪ (Finset.range n).image Key.reduce)
    ((Finset.range n).image Key.requireReduce)
  have h₄ := Finset.card_union_le ((Finset.range n).image Key.full)
    ((Finset.range n).image Key.reduce)
  simp only [Finset.card_singleton, Finset.card_range] at *
  omega

structure LitRule (A : Type*) where
  head : NT
  pre : FreeMonoid A
  children : List NT
  post : FreeMonoid A

def rule (a b xi : FreeMonoid A) : Key → LitRule A
  | .leaf => ⟨.all 0,code a b xi .leaf,[],1⟩
  | .full i => ⟨.all (i+1),code a b xi .full,[.all i,.all i],code a b xi .closeFull⟩
  | .reduce i => ⟨.all (i+1),code a b xi .reduced,[.all i],code a b xi .closeReduced⟩
  | .requireReduce i => ⟨.required (i+1),code a b xi .reduced,[.all i],code a b xi .closeReduced⟩
  | .requireLeft i =>
      ⟨.required (i+2),code a b xi .full,[.required (i+1),.all (i+1)],code a b xi .closeFull⟩
  | .requireRight i =>
      ⟨.required (i+2),code a b xi .full,[.all (i+1),.required (i+1)],code a b xi .closeFull⟩

noncomputable def table (a b xi : FreeMonoid A) (n : ℕ) : Finset (LitRule A) := by
  classical
  exact (keys n).image (rule a b xi)

inductive Derives (T : Finset (LitRule A)) : NT → FreeMonoid A → Prop where
  | step (r : LitRule A) (h : r ∈ T) (words : Fin r.children.length → FreeMonoid A)
      (hs : ∀ i, Derives T r.children[i] (words i)) :
      Derives T r.head (r.pre * (List.ofFn words).prod * r.post)

theorem rule_mem {a b xi : FreeMonoid A} {n : ℕ} {k : Key} (h : k.legal n) :
    rule a b xi k ∈ table a b xi n := by
  classical
  exact Finset.mem_image.mpr ⟨k,mem_keys.mpr h,rfl⟩

private theorem use_zero {T : Finset (LitRule A)} {r : LitRule A}
    (hr : r ∈ T) (h : r.children = []) : Derives T r.head (r.pre*r.post) := by
  obtain ⟨X,p,cs,q⟩ := r
  change cs = [] at h
  subst cs
  simpa using (Derives.step _ hr (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))

private theorem use_one {T : Finset (LitRule A)} {r : LitRule A} {x : NT} {w : FreeMonoid A}
    (hr : r ∈ T) (h : r.children = [x]) (hw : Derives T x w) :
    Derives T r.head (r.pre*w*r.post) := by
  obtain ⟨X,p,cs,q⟩ := r
  change cs = [x] at h
  subst cs
  have hh : ∀ i : Fin ([x] : List NT).length, Derives T ([x] : List NT)[i] w := by
    intro i
    fin_cases i
    exact hw
  simpa [List.ofFn_succ] using Derives.step ⟨X,p,[x],q⟩ hr (fun _ => w) hh

private theorem use_two {T : Finset (LitRule A)} {r : LitRule A}
    {x y : NT} {u v : FreeMonoid A}
    (hr : r ∈ T) (h : r.children = [x,y]) (hu : Derives T x u) (hv : Derives T y v) :
    Derives T r.head (r.pre*(u*v)*r.post) := by
  obtain ⟨X,p,cs,q⟩ := r
  change cs = [x,y] at h
  subst cs
  let f : Fin 2 → FreeMonoid A := fun i => if i=0 then u else v
  have hh : ∀ i : Fin ([x,y] : List NT).length, Derives T ([x,y] : List NT)[i] (f i) := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  simpa [f,List.ofFn_succ] using Derives.step ⟨X,p,[x,y],q⟩ hr f hh

theorem derives_sound {a b xi : FreeMonoid A} {n : ℕ} {q : NT} {z : FreeMonoid A}
    (h : Derives (table a b xi n) q z) :
    ∃ w, q.source w ∧ encode a b xi w = z := by
  classical
  induction h with
  | step r hr f hs ih =>
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    cases k with
    | leaf =>
      exact ⟨[.leaf], SrcWord.leaf, by simp [rule, encode]⟩
    | full i =>
      obtain ⟨x,hx,hex⟩ := ih ⟨0, by simp [rule]⟩
      obtain ⟨y,hy,hey⟩ := ih ⟨1, by simp [rule]⟩
      refine ⟨[Source.full]++x++y++[Source.closeFull], SrcWord.full hx hy, ?_⟩
      simp [rule, encode_append, encode_cons, encode_nil, List.ofFn_succ, hex, hey, mul_assoc]
    | reduce i =>
      obtain ⟨x,hx,hex⟩ := ih ⟨0, by simp [rule]⟩
      refine ⟨[Source.reduced]++x++[Source.closeReduced], SrcWord.reduce hx, ?_⟩
      simp [rule, encode_append, encode_cons, encode_nil, List.ofFn_succ, hex, mul_assoc]
    | requireReduce i =>
      obtain ⟨x,hx,hex⟩ := ih ⟨0, by simp [rule]⟩
      refine ⟨[Source.reduced]++x++[Source.closeReduced], ⟨SrcWord.reduce hx, by simp⟩, ?_⟩
      simp [rule, encode_append, encode_cons, encode_nil, List.ofFn_succ, hex, mul_assoc]
    | requireLeft i =>
      obtain ⟨x,⟨hx,hm⟩,hex⟩ := ih ⟨0, by simp [rule]⟩
      obtain ⟨y,hy,hey⟩ := ih ⟨1, by simp [rule]⟩
      refine ⟨[Source.full]++x++y++[Source.closeFull], ⟨SrcWord.full hx hy, by simp [hm]⟩, ?_⟩
      simp [rule, encode_append, encode_cons, encode_nil, List.ofFn_succ, hex, hey, mul_assoc]
    | requireRight i =>
      obtain ⟨x,hx,hex⟩ := ih ⟨0, by simp [rule]⟩
      obtain ⟨y,⟨hy,hm⟩,hey⟩ := ih ⟨1, by simp [rule]⟩
      refine ⟨[Source.full]++x++y++[Source.closeFull], ⟨SrcWord.full hx hy, by simp [hm]⟩, ?_⟩
      simp [rule, encode_append, encode_cons, encode_nil, List.ofFn_succ, hex, hey, mul_assoc]

private theorem contains_reduced_pos {i : ℕ} {w : List Source}
    (h : SrcWord i w) (hr : .reduced ∈ w) : 0 < i := by
  cases h with
  | leaf => simp at hr
  | reduce _ => omega
  | full _ _ => omega

theorem word_complete (a b xi : FreeMonoid A) {n i : ℕ} {w : List Source}
    (h : SrcWord i w) (hi : i ≤ n) :
    Derives (table a b xi n) (.all i) (encode a b xi w) ∧
      (.reduced ∈ w → Derives (table a b xi n) (.required i) (encode a b xi w)) := by
  induction h with
  | leaf =>
    exact ⟨by simpa [rule, encode] using
      (use_zero (rule_mem (a := a) (b := b) (xi := xi) (n := n) (k := .leaf) trivial) rfl),
      by simp⟩
  | @reduce i x h ih =>
    have hx := (ih (by omega)).1
    constructor
    · simpa [rule, encode_append, encode_cons, encode_nil, mul_assoc] using
        (use_one (rule_mem (k := .reduce i) (n := n) (by change i < n; omega)) rfl hx)
    · intro _
      simpa [rule, encode_append, encode_cons, encode_nil, mul_assoc] using
        (use_one (rule_mem (k := .requireReduce i) (n := n) (by change i < n; omega)) rfl hx)
  | @full i x y hx hy ihx ihy =>
    have hx' := ihx (by omega)
    have hy' := ihy (by omega)
    constructor
    · simpa [rule, encode_append, encode_cons, encode_nil, mul_assoc] using
        (use_two (rule_mem (k := .full i) (n := n) (by change i < n; omega)) rfl hx'.1 hy'.1)
    · intro hr
      have hb : .reduced ∈ x ∨ .reduced ∈ y := by simpa using hr
      rcases hb with hxMem | hyMem
      · have hp := contains_reduced_pos hx hxMem
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simpa [rule, encode_append, encode_cons, encode_nil, mul_assoc] using
          (use_two (rule_mem (k := .requireLeft j) (n := n) (by change j+1 < n; omega))
            rfl (hx'.2 hxMem) hy'.1)
      · have hp := contains_reduced_pos hy hyMem
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simpa [rule, encode_append, encode_cons, encode_nil, mul_assoc] using
          (use_two (rule_mem (k := .requireRight j) (n := n) (by change j+1 < n; omega))
            rfl hx'.1 (hy'.2 hyMem))

def lang (a b xi : FreeMonoid A) (n : ℕ) (start : NT) : Set (FreeMonoid A) :=
  {z | Derives (table a b xi n) start z}

theorem all_lang (a b xi : FreeMonoid A) (n : ℕ) :
    lang a b xi n (.all n) = {s | ∃ w, SrcWord n w ∧ encode a b xi w = s} := by
  ext z
  constructor
  · exact derives_sound
  · rintro ⟨w,h,rfl⟩
    exact (word_complete a b xi h le_rfl).1

theorem required_lang (a b xi : FreeMonoid A) (n : ℕ) :
    lang a b xi n (.required n) =
      {z | ∃ w, SrcWord n w ∧ .reduced ∈ w ∧ encode a b xi w = z} := by
  ext z
  constructor
  · intro h
    obtain ⟨w,⟨hw,hm⟩,hz⟩ := derives_sound h
    exact ⟨w,hw,hm,hz⟩
  · rintro ⟨w,h,hm,rfl⟩
    exact (word_complete a b xi h le_rfl).2 hm

/-- Rule plus every terminal/nonterminal occurrence on its RHS. -/
def ruleCost (r : LitRule A) : ℕ :=
  1+r.pre.length+r.children.length+r.post.length

noncomputable def presentationSize (a b xi : FreeMonoid A) (n : ℕ) : ℕ :=
  ∑ r ∈ table a b xi n, ruleCost r

theorem presentation_bound {a b xi : FreeMonoid A} (h : a.length = b.length) (n : ℕ) :
    presentationSize a b xi n ≤ (1+5*n)*(2*width a xi+3) := by
  classical
  have hc : (table a b xi n).card ≤ 1+5*n :=
    (Finset.card_image_le (s := keys n) (f := rule a b xi)).trans (keys_count n)
  have hcost {r : LitRule A} (hr : r ∈ table a b xi n) : ruleCost r ≤ 2*width a xi+3 := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
    cases k <;> simp only [ruleCost, rule, code_length h, List.length_cons,
      List.length_nil, length_one] <;> omega
  calc
    _ ≤ ∑ _r ∈ table a b xi n, (2*width a xi+3) := Finset.sum_le_sum (fun _ => hcost)
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

def reducedWord : ℕ → List Source
  | 0 => [.leaf]
  | i+1 => [.reduced] ++ reducedWord i ++ [.closeReduced]

theorem reducedWord_mem (i : ℕ) : SrcWord i (reducedWord i) := by
  induction i with
  | zero => exact .leaf
  | succ i ih => exact .reduce ih

theorem reducedWord_has_reduced {i : ℕ} (hi : 0 < i) : .reduced ∈ reducedWord i := by
  cases i with
  | zero => omega
  | succ i => simp [reducedWord]

theorem reducedWord_length (i : ℕ) : (reducedWord i).length = 2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [reducedWord,List.length_append,List.length_cons,List.length_nil,ih]; omega

theorem derives_depth {a b xi z : FreeMonoid A} {n : ℕ} {q : NT}
    (h : Derives (table a b xi n) q z) : q.depth ≤ n := by
  classical
  cases h with
  | step r hr _ _ =>
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
    have h := mem_keys.mp hk
    cases k <;> simp only [rule, NT.depth, Key.legal] at * <;> omega

/-- Ordinary, not type-split, thickness. The single reduced branch
gives a short yield at every productive original nonterminal. -/
theorem thickness_bound {a b xi : FreeMonoid A} (h : a.length = b.length) {n : ℕ}
    {q : NT} {z : FreeMonoid A} (hz : Derives (table a b xi n) q z) :
    ∃ z', Derives (table a b xi n) q z' ∧ z'.length ≤ (2*n+1)*width a xi := by
  have hd := derives_depth hz
  cases q with
  | all i =>
    refine ⟨_, (word_complete a b xi (reducedWord_mem i) hd).1, ?_⟩
    rw [encode_length h, reducedWord_length]
    exact Nat.mul_le_mul_right _ (by change i ≤ n at hd; omega)
  | required i =>
    obtain ⟨_,⟨hw,hm⟩,_⟩ := derives_sound hz
    refine ⟨_, (word_complete a b xi (reducedWord_mem i) hd).2
      (reducedWord_has_reduced (contains_reduced_pos hw hm)), ?_⟩
    rw [encode_length h, reducedWord_length]
    exact Nat.mul_le_mul_right _ (by change i ≤ n at hd; omega)

end P13.Lower.WitnessGrammar
