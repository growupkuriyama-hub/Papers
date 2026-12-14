import P13.DiagnosticSupport.TransitionStreamWitness

/-! Soundness of the nondeterministic counting kernel used to certify
negative reachability. A survey passes over the state enumeration once,
incrementing a counter only for verified positive reachability guesses
and remembering a single flag. Finsets below are proof witnesses,
not data that need to be represented in the verifier. -/
namespace P11.FixedTyping.LabelledGraph.Stream

variable {Q A : Type*}

/-- A single scan of candidate vertices verifies at most one path per
vertex. Each accepted path uses the streaming bounded-walk machine. -/
inductive Survey (d : Q → A → Q) (s : Q) (depth : ℕ) (test : Q → Bool) :
    List Q → ℕ → Bool → Prop
  | done : Survey d s depth test [] 0 false
  | skip {q tail n b} : Survey d s depth test tail n b →
      Survey d s depth test (q::tail) n b
  | count {q tail n b} : Walk d q depth s → Survey d s depth test tail n b →
      Survey d s depth test (q::tail) (n+1) (test q || b)

variable [DecidableEq Q]

theorem Survey.sound {d : Q → A → Q} {s : Q} {depth : ℕ} {test : Q → Bool}
    {L : List Q} {c : ℕ} {b : Bool} (h : Survey d s depth test L c b) (hN : L.Nodup) :
    ∃ C : Finset Q, C.card = c ∧ (∀ q ∈ C, q ∈ L ∧ Walk d q depth s) ∧
      (b=true ↔ ∃ q ∈ C, test q=true) := by
  induction h with
  | done => exact ⟨∅,rfl,by simp,by simp⟩
  | @skip q tail n b h ih =>
    obtain ⟨C,hc,hv,hb⟩ := ih hN.of_cons
    exact ⟨C,hc,fun x hx => ⟨List.mem_cons_of_mem _ (hv x hx).1,(hv x hx).2⟩,hb⟩
  | @count q tail n b hq h ih =>
    obtain ⟨C,hc,hv,hb⟩ := ih hN.of_cons
    have hn : q ∉ C := fun h => (List.nodup_cons.mp hN).1 (hv q h).1
    refine ⟨insert q C,by rw [Finset.card_insert_of_not_mem hn,hc],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨List.mem_cons_self ..,hq⟩
      · exact ⟨List.mem_cons_of_mem _ (hv x hx).1,(hv x hx).2⟩
    · rw [Bool.or_eq_true,hb]
      constructor
      · rintro (ht | ⟨x,hx,ht⟩)
        · exact ⟨q,Finset.mem_insert_self ..,ht⟩
        · exact ⟨x,Finset.mem_insert_of_mem hx,ht⟩
      · rintro ⟨x,hx,ht⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl ht
        · exact Or.inr ⟨x,hx,ht⟩

/-- Any specified subset of positively reachable vertices has a
survey branch. This theorem expresses completeness, not a deterministic
search for the subset. -/
theorem Survey.complete (d : Q → A → Q) (s : Q) (depth : ℕ) (test : Q → Bool)
    (L : List Q) (hN : L.Nodup) (C : Finset Q)
    (hL : ∀ q ∈ C, q ∈ L) (hR : ∀ q ∈ C, Walk d q depth s) :
    ∃ b, Survey d s depth test L C.card b ∧ (b=true ↔ ∃ q ∈ C, test q=true) := by
  induction L generalizing C with
  | nil =>
    have he : C = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun q hq => List.not_mem_nil (hL q hq))
    subst C
    exact ⟨false,.done,by simp⟩
  | cons p L ih =>
    by_cases hp : p ∈ C
    · let D := C.erase p
      have he : insert p D = C := Finset.insert_erase hp
      obtain ⟨b,hb,hb'⟩ := ih hN.of_cons D (fun q hq => by
        have hmem := Finset.mem_erase.mp hq
        exact (List.mem_cons.mp (hL q hmem.2)).resolve_left hmem.1)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq))
      have hc : D.card+1=C.card := by
        rw [← Finset.card_insert_of_not_mem (Finset.not_mem_erase p C),he]
      refine ⟨test p || b,hc ▸ Survey.count (hR p hp) hb,?_⟩
      rw [Bool.or_eq_true,hb',← he]
      constructor
      · rintro (ht | ⟨q,hq,ht⟩)
        · exact ⟨p,Finset.mem_insert_self ..,ht⟩
        · exact ⟨q,Finset.mem_insert_of_mem hq,ht⟩
      · rintro ⟨q,hq,ht⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Or.inl ht
        · exact Or.inr ⟨q,hq,ht⟩
    · obtain ⟨b,hb,hb'⟩ := ih hN.of_cons C
        (fun q hq => (List.mem_cons.mp (hL q hq)).resolve_left (fun he => hp (he ▸ hq))) hR
      exact ⟨b,.skip hb,hb'⟩

variable [Fintype Q]

noncomputable def layer (d : Q → A → Q) (s : Q) (depth : ℕ) : Finset Q := by
  classical
  exact Finset.univ.filter (fun q => Walk d q depth s)

omit [DecidableEq Q] in
theorem mem_layer (d : Q → A → Q) (s : Q) (depth : ℕ) (q : Q) :
    q ∈ layer d s depth ↔ Walk d q depth s := by
  classical
  simp [layer]

/-- The cardinality check makes a survey's flag exact. No accepting
branch can omit one reachable vertex while compensating with an
unreachable substitute or duplicating a reachable one. -/
theorem Survey.flag_exact {d : Q → A → Q} {s : Q} {depth : ℕ} {test : Q → Bool}
    {L : List Q} {b : Bool} (h : Survey d s depth test L (layer d s depth).card b)
    (hN : L.Nodup) : b=true ↔ ∃ q ∈ layer d s depth, test q=true := by
  obtain ⟨C,hc,hv,hb⟩ := h.sound hN
  have hsub : C ⊆ layer d s depth := by intro q hq; exact (mem_layer _ _ _ _).mpr (hv q hq).2
  have he := Finset.eq_of_subset_of_card_le hsub hc.ge
  rwa [he] at hb

theorem Survey.at_exact_count (d : Q → A → Q) (s : Q) (depth : ℕ) (test : Q → Bool)
    (L : List Q) (hN : L.Nodup) (hL : ∀ q, q ∈ L) :
    ∃ b, Survey d s depth test L (layer d s depth).card b := by
  obtain ⟨b,hb,_⟩ := Survey.complete d s depth test L hN (layer d s depth)
    (fun q _ => hL q) (fun q h => (mem_layer d s depth q).mp h)
  exact ⟨b,hb⟩

/-- Once the size of a reachability layer is certified, this last
constant-memory pass certifies nonmembership of the target exactly. -/
theorem survey_nonmember_iff (d : Q → A → Q) (s z : Q) (depth : ℕ)
    (L : List Q) (hN : L.Nodup) (hL : ∀ q, q ∈ L) :
    Survey d s depth (fun q => decide (q=z)) L (layer d s depth).card false ↔
      ¬ Walk d z depth s := by
  constructor
  · intro hs hm
    have hb := (hs.flag_exact hN).mpr ⟨z,(mem_layer _ _ _ _).mpr hm,by simp⟩
    contradiction
  · intro hm
    obtain ⟨b,hb⟩ := Survey.at_exact_count d s depth (fun q => decide (q=z)) L hN hL
    cases b with
    | false => exact hb
    | true =>
      obtain ⟨x,hx,he⟩ := (hb.flag_exact hN).mp rfl
      have ht : x=z := of_decide_eq_true he
      subst x
      exact (hm ((mem_layer _ _ _ _).mp hx)).elim

end P11.FixedTyping.LabelledGraph.Stream
