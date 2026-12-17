import P11.CharacteristicBound
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Max

namespace P11
namespace TextLearner

universe u
variable {T : Type u} [DecidableEq T]

/-- The stored finite sample is a syntactic hypothesis code. The code
    changes only on rejection or on the one-time repeat update. -/
structure Machine (T : Type u) [DecidableEq T] where
  lang : Finset T → Set T
  accepts : Finset T → T → Bool
  correct : ∀ D x, accepts D x = true ↔ x ∈ lang D

structure State (T : Type u) where
  seen : Finset T
  code : Finset T
  repeated : Bool

namespace Machine
variable (M : Machine T)

def init : State T := ⟨∅, ∅, false⟩

def firstRepeat (q : State T) (x : T) : Bool :=
  !q.repeated && decide (x ∈ q.seen)

def step (q : State T) (x : T) : State T :=
  let D := insert x q.seen
  let b := firstRepeat q x
  ⟨D, if !M.accepts q.code x || b then D else q.code, q.repeated || b⟩

def run (s : List T) : State T := s.foldl M.step init

def hyp (s : List T) : Finset T := (M.run s).code

@[simp] theorem run_nil : M.run [] = init := rfl

@[simp] theorem run_append_one (s : List T) (x : T) :
    M.run (s ++ [x]) = M.step (M.run s) x := by
  simp [run, List.foldl_append]

@[simp] theorem run_seen (s : List T) : (M.run s).seen = s.toFinset := by
  induction s using List.reverseRecOn with
  | nil => simp [init]
  | append_singleton s a ih => ext x; simp [step, ih, or_comm]

theorem run_code_subset (s : List T) : (M.run s).code ⊆ (M.run s).seen := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    simp only [run_append_one, step]
    split
    · exact Finset.Subset.rfl
    · exact ih.trans (Finset.subset_insert _ _)

theorem run_seen_accepted {L : Set T}
    (covers : ∀ D : Finset T, (↑D : Set T) ⊆ L → (↑D : Set T) ⊆ M.lang D)
    (s : List T) (hs : (↑(M.run s).seen : Set T) ⊆ L) : (↑(M.run s).seen : Set T) ⊆ M.lang (M.run s).code := by
  induction s using List.reverseRecOn with
  | nil => exact covers ∅ hs
  | append_singleton s a ih =>
    rw [run_append_one] at hs
    simp only [run_append_one, step]
    split
    · exact covers _ hs
    · rename_i hu
      have ha : M.accepts (M.run s).code a = true := by
        cases hb : M.accepts (M.run s).code a <;> simp_all
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (M.correct _ _).mp ha
      · exact ih (fun _ hz => hs (Finset.mem_insert_of_mem hz)) hx

theorem run_nodup_noRepeat {s : List T} (hn : s.Nodup) :
    (M.run s).repeated = false := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    have hs : s.Nodup := (List.nodup_append.mp hn).1
    have ha : a ∉ s := fun ha => (List.nodup_append.mp hn).2.2 ha (by simp)
    simp [step, firstRepeat, ih hs, ha]

theorem run_locked_code {L : Set T} {s : List T}
    (he : M.lang (M.run s).code = L) (hr : (M.run s).repeated = true)
    {e : List T} (hp : ∀ x ∈ e, x ∈ L) :
    (M.run (s ++ e)).code = (M.run s).code ∧ (M.run (s ++ e)).repeated = true := by
  induction e using List.reverseRecOn with
  | nil => simpa using hr
  | append_singleton e a ih =>
    have h := ih (fun x hx => hp x (by simp [hx]))
    have ha := hp a (by simp)
    rw [← List.append_assoc, run_append_one]
    have hacc : M.accepts (M.run (s ++ e)).code a = true :=
      (M.correct _ _).mpr (by rw [h.1, he]; exact ha)
    simp only [step, firstRepeat, h.2, hacc, Bool.not_true, Bool.false_and,
      Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false]
    exact ⟨h.1, trivial⟩

omit [DecidableEq T] in
theorem prefix_succ (t : Nat → T) (n : Nat) :
    textPrefix t (n + 1) = textPrefix t n ++ [t n] := by
  rw [textPrefix, List.ofFn_succ']
  simp [textPrefix, List.concat_eq_append, Fin.val_last]

omit [DecidableEq T] in
@[simp] theorem mem_prefix {t : Nat → T} {n : Nat} {x : T} :
    x ∈ textPrefix t n ↔ ∃ i : Nat, i < n ∧ t i = x := by
  simp only [textPrefix, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, h, hi⟩ => ⟨⟨i,h⟩,hi⟩⟩

theorem exists_seen {L : Set T} {t : Nat → T} (ht : IsText L t)
    (K : Finset T) (hK : (↑K : Set T) ⊆ L) :
    ∃ N, ∀ n ≥ N, K ⊆ (M.run (textPrefix t n)).seen := by
  simp only [run_seen]
  induction K using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => Finset.empty_subset _⟩
  | insert a K ha ih =>
    obtain ⟨i, hi⟩ := (ht a).mp (hK (Finset.mem_insert_self _ _))
    obtain ⟨N, hN⟩ := ih (fun x hx => hK (Finset.mem_insert_of_mem hx))
    refine ⟨max N (i+1), fun n hn => Finset.insert_subset_iff.mpr ⟨?_, hN n (by omega)⟩⟩
    exact List.mem_toFinset.mpr (mem_prefix.mpr ⟨i, by omega, hi⟩)



def Characteristic (L : Set T) (K : Finset T) : Prop :=
  (↑K : Set T) ⊆ L ∧
  ∀ D : Finset T, K ⊆ D → (↑D : Set T) ⊆ L → M.lang D = L

theorem char_of_set_operator (F : Set T → Set T) (hf : ∀ D : Finset T, M.lang D = F D)
    {L : Set T} {K : Finset T} (hc : CharSample F id L K) : M.Characteristic L K := by
  refine ⟨hc.2.1, ?_⟩
  intro D hKD hDL
  rw [hf]
  exact hc.2.2 _ D.finite_toSet hKD hDL

theorem txtEx {L : Set T} {K : Finset T} (hk : M.Characteristic L K)
    (covers : ∀ D : Finset T, (↑D : Set T) ⊆ L → (↑D : Set T) ⊆ M.lang D)
    (sound : ∀ D : Finset T, (↑D : Set T) ⊆ L → M.lang D ⊆ L) :
    TxtExOn M.hyp M.lang L := by
  intro t ht
  let q (n : Nat) := M.run (textPrefix t n)
  have hp (n) : t n ∈ L := (ht _).mpr ⟨n, rfl⟩
  have hs (n) : (↑(q n).seen : Set T) ⊆ L := by
    intro x hx
    have hx' : x ∈ textPrefix t n := by simpa [q] using hx
    obtain ⟨i, _, hx''⟩ := mem_prefix.mp hx'
    exact (ht x).mpr ⟨i, hx''⟩
  have hq (n) : q (n+1) = M.step (q n) (t n) := by
    simp [q, prefix_succ]
  obtain ⟨N, hN⟩ := M.exists_seen ht K hk.1
  let update (n : Nat) := !M.accepts (q n).code (t n) || firstRepeat (q n) (t n)
  have updated {n} (hu : update n = true) : (q (n+1)).code = (q (n+1)).seen := by
    rw [hq]
    simp [step, show (!M.accepts (q n).code (t n) || firstRepeat (q n) (t n)) = true from hu]
  have unchanged {n} (hu : update n ≠ true) : (q (n+1)).code = (q n).code := by
    rw [hq]
    simp [step, show (!M.accepts (q n).code (t n) || firstRepeat (q n) (t n)) ≠ true from hu]
  obtain ⟨B, hBN, hexact⟩ : ∃ B ≥ N, M.lang (q B).code = L := by
    by_cases happens : ∃ n ≥ N, update n = true
    · obtain ⟨n, hn, hu⟩ := happens
      exact ⟨n+1, by omega, (updated hu).symm ▸ hk.2 _ (hN _ (by omega)) (hs _)⟩
    · have constant : ∀ n ≥ N, (q n).code = (q N).code := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => rfl
        | succ m hm ih => exact (unchanged fun hh => happens ⟨m, hm, hh⟩).trans ih
      refine ⟨N, le_refl _, Set.Subset.antisymm
        (sound _ (fun _ hx => hs N (M.run_code_subset _ hx))) ?_⟩
      intro x hx
      obtain ⟨i, hi⟩ := (ht x).mp hx
      let n := max N (i+1)
      have hn : N ≤ n := le_max_left _ _
      have hmem : x ∈ (q n).seen := by
        have hin : x ∈ textPrefix t n := mem_prefix.mpr ⟨i, by dsimp [n]; omega, hi⟩
        simpa [q] using hin
      rw [← constant n hn]
      exact M.run_seen_accepted covers _ (hs n) hmem
  have exact_later : ∀ n ≥ B, M.lang (q n).code = L := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hexact
    | succ m hm ih =>
      by_cases hu : update m = true
      · rw [updated hu]
        exact hk.2 _ (hN _ (by omega)) (hs _)
      · rw [unchanged hu]
        exact ih
  have repeat_stops (n : Nat) (hn : B ≤ n) (hr : (q n).repeated = true) :
      ∀ m ≥ n, (q m).code = (q n).code ∧ (q m).repeated = true := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl, hr⟩
    | succ m hm ih =>
      have ha : M.accepts (q m).code (t m) = true :=
        (M.correct _ _).mpr (by rw [exact_later m (hn.trans hm)]; apply hp)
      rw [hq]
      simp only [step, firstRepeat, ih.2, ha, Bool.not_true, Bool.false_and,
        Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false]
      exact ⟨ih.1, trivial⟩
  by_cases hrep : ∃ n ≥ B, (q n).repeated = true
  · obtain ⟨n, hn, h⟩ := hrep
    exact ⟨(q n).code, exact_later n hn, n, fun m hm => (repeat_stops n hn h m hm).1⟩
  · refine ⟨(q B).code, hexact, B, ?_⟩
    intro m hm
    change (q m).code = _
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have ha : M.accepts (q m).code (t m) = true :=
        (M.correct _ _).mpr (by rw [exact_later m hm]; apply hp)
      have hb : firstRepeat (q m) (t m) = false := by
        cases hb : firstRepeat (q m) (t m)
        · rfl
        · exfalso
          apply hrep
          refine ⟨m+1, by omega, ?_⟩
          simp [hq, step, hb]
      rw [hq]
      simp only [step, ha, hb, Bool.not_true, Bool.false_or, Bool.false_eq_true, if_false]
      exact ih

theorem locking_repeat_cost {L : Set T} {K : Finset T} (hk : M.Characteristic L K)
    {a : T} (ha : a ∈ K) (size : T → Nat) :
    ∃ s, SemanticLock M.hyp M.lang L s ∧
      (s.map size).sum = (∑ x ∈ K, size x) + size a := by
  let l := K.toList
  let s := l ++ [a]
  have hnodup : l.Nodup := K.nodup_toList
  have hseen : (M.run l).seen = K := by simp [l]
  have ha' : a ∈ (M.run l).seen := hseen ▸ ha
  have hfirst : firstRepeat (M.run l) a = true := by
    rw [firstRepeat, M.run_nodup_noRepeat hnodup, decide_eq_true ha']
    rfl
  have hcode : (M.run s).code = K := by
    change (M.run (l ++ [a])).code = K
    rw [run_append_one]
    simp only [step, hfirst, Bool.or_true, if_true, hseen, Finset.insert_eq_of_mem ha]
  have hrepeat : (M.run s).repeated = true := by
    simp [s, step, hfirst]
  have he : M.lang (M.run s).code = L := hcode.symm ▸ hk.2 _ Finset.Subset.rfl hk.1
  refine ⟨s, ⟨?_, he, ?_⟩, ?_⟩
  · intro x hx
    apply hk.1
    simpa [s, l, Finset.mem_toList, or_iff_left_of_imp (fun e : x = a => e.symm ▸ ha)] using hx
  · intro e hp
    change M.lang (M.run (s ++ e)).code = L
    rw [(M.run_locked_code he hrepeat hp).1, he]
  · have hsum : (l.map size).sum = ∑ x ∈ K, size x := by
      simp [l, Finset.sum_toList]
    simp [s, hsum]

/-- Pick the cheapest element for the one repeat. -/
theorem locking_min_cost {L : Set T} {K : Finset T} (hk : M.Characteristic L K)
    (hne : K.Nonempty) (size : T → Nat) :
    ∃ a ∈ K, (∀ x ∈ K, size a ≤ size x) ∧
      ∃ s, SemanticLock M.hyp M.lang L s ∧
        (s.map size).sum = (∑ x ∈ K, size x) + size a := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image K size hne
  exact ⟨a, ha, hmin, M.locking_repeat_cost hk ha size⟩

theorem locking_bound {L : Set T} {K : Finset T} (hk : M.Characteristic L K)
    (hne : K.Nonempty) (size : T → Nat) :
    ∃ s, SemanticLock M.hyp M.lang L s ∧
      (s.map size).sum ≤ 2 * ∑ x ∈ K, size x := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨s, hs, heq⟩ := M.locking_repeat_cost hk ha size
  have hle : size a ≤ ∑ x ∈ K, size x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
  exact ⟨s, hs, by omega⟩

end Machine
end TextLearner
end P11

namespace P11
universe u v w

variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)}

namespace CoverFamily

theorem derives_in_sample (F : CoverFamily ops obs) (fc : F.Complete)
    (D : Set (O obs)) {i : S} {x : O i} (gx : Generated ops i x)
    (c : O i → O obs) (hc : LinearContext ops i obs c) (hx : c x ∈ D) :
    ∃ hh : x ∈ (F.ofSample D).sub i,
      ((F.ofSample D).reconstruct D).Derives i (Quotient.mk _ ⟨x, hh⟩) x := by
  induction gx with
  | step f hf xs gs ih =>
    have hout := (fc.sub_con D c (f.eval xs) hc (.step f hf xs gs) hx).1
    have hfun := fc.funs D f c xs hf hc gs hx
    have hchild (j : Fin f.arity) :
        ∃ hh : xs j ∈ (F.ofSample D).sub (f.arg j),
          ((F.ofSample D).reconstruct D).Derives (f.arg j) (Quotient.mk _ ⟨xs j, hh⟩) (xs j) := by
      let localC := fun y => f.eval (splice j (fun l _ => xs l) y)
      have hlocal : LinearContext ops (f.arg j) f.out localC :=
        .step f hf j _ (fun l _ => gs l) (.hole _)
      have he : splice j (fun l _ => xs l) (xs j) = xs := by
        funext l
        by_cases hl : l = j
        · subst l; simp only [splice_self]
        · exact splice_other _ _ hl
      exact ih j (fun y => c (localC y)) (hc.comp hlocal) (by simpa only [localC, he] using hx)
    let ys (j : Fin f.arity) : (F.ofSample D).Available (f.arg j) :=
      ⟨xs j, (hchild j).choose⟩
    let r := (F.ofSample D).rule D f ys hout
    exact ⟨hout, Grammar.Derives.step (G := (F.ofSample D).reconstruct D) r ⟨f, hfun, ys, hout, rfl⟩ xs
       (fun j => (hchild j).choose_spec)⟩

theorem sample_covered (F : CoverFamily ops obs) (fc : F.Complete)
    (D : Set (O obs)) (gen : ∀ x ∈ D, Generated ops obs x) :
    D ⊆ ((F.ofSample D).reconstruct D).lang := by
  intro x hx
  obtain ⟨hh, hd⟩ := F.derives_in_sample fc D (gen x hx) id (.hole _) hx
  exact ⟨_, ⟨⟨x, hh⟩, hx, rfl⟩, hd⟩

/-- Proposition 3.6's learner and locking bound given a correct
    executable membership interface for the reconstructed grammars.
    The syntactic output is the remembered finite sample code. -/
theorem textLearner_of_membership [DecidableEq (O obs)]
    (F : CoverFamily ops obs) (fc : F.Complete)
    (accept : Finset (O obs) → O obs → Bool)
    (haccept : ∀ D x, accept D x = true ↔ x ∈ ((F.ofSample D).reconstruct D).lang)
    {L : Set (O obs)} (gen : ∀ x ∈ L, Generated ops obs x)
    (sub : (termModel ops obs).Substitutable L) (K : Finset (O obs))
    (hk : CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id L K)
    (hne : K.Nonempty) (size : O obs → Nat) :
    let M : TextLearner.Machine (O obs) :=
      ⟨fun D => ((F.ofSample D).reconstruct D).lang, accept, haccept⟩
    TxtExOn M.hyp M.lang L ∧
      ∃ s, SemanticLock M.hyp M.lang L s ∧ (s.map size).sum ≤ 2 * ∑ x ∈ K, size x := by
  intro M
  have hc := M.char_of_set_operator (fun D => ((F.ofSample D).reconstruct D).lang) (fun _ => rfl) hk
  refine ⟨M.txtEx hc ?_ ?_, M.locking_bound hc hne size⟩
  · intro D hDL
    exact F.sample_covered fc D (fun x hx => gen x (hDL hx))
  · intro D hDL
    exact (F.ofSample D).soundness hDL sub

end CoverFamily
end P11
