import P13.LogspaceRuntime.IndexedMachine

/-! A rank decreases at each live local transition. Consequently a
verifier cannot prolong a failing branch by cycling indefinitely. -/
namespace P11.Complexity.IndexedMachine

def Ranked {S C R : Type*} (code : Code S C R) (weight : S → ℕ) : Prop :=
  ∀ s a t, code s a = some (.inl t) → weight t < weight s

def frameRank {S I : Type*} (outer base : S → ℕ) (sub : I → ℕ) : Frame S I → ℕ
  | .inl s => outer s
  | .inr (s,i) => base s+sub i+1

theorem driver_ranked {S I C R X : Type*} {call : Code I C X}
    {entry : S → C → Plan S I R} {resume : S → X → Option S}
    {outer base : S → ℕ} {sub : I → ℕ}
    (he : ∀ s a, match entry s a with
      | .again t => outer t<outer s
      | .invoke i => base s+sub i+1<outer s
      | _ => True)
    (hc : Ranked call sub)
    (hr : ∀ s x t, resume s x = some t → outer t≤base s) :
    Ranked (driver call entry resume) (frameRank outer base sub) := by
  intro f a t h
  cases f with
  | inl s =>
    have hi := he s a
    cases hh : entry s a <;> simp [driver,hh] at h
    case again u =>
      subst t
      rw [hh] at hi
      exact hi
    case invoke i =>
      subst t
      rw [hh] at hi
      exact hi
  | inr si =>
    obtain ⟨s,i⟩ := si
    cases hh : call i a with
    | none => simp [driver,hh] at h
    | some j =>
      cases j with
      | inl i' =>
        simp [driver,hh] at h
        subst t
        change base s+sub i'+1<base s+sub i+1
        have := hc i a i' hh
        omega
      | inr x =>
        cases ht : resume s x with
        | none => simp [driver,hh,ht] at h
        | some u =>
          simp [driver,hh,ht] at h
          subst t
          change outer u<base s+sub i+1
          have := hr s x u ht
          omega

theorem param_ranked {P S C R : Type*} {code : P → Code S C R} {w : P → S → ℕ}
    (h : ∀ p, Ranked (code p) (w p)) :
    Ranked (paramCode code) (fun s => w s.1 s.2) := by
  rintro ⟨p,s⟩ a t ht
  cases he : code p s a with
  | none => simp [paramCode,he] at ht
  | some u =>
    cases u with
    | inr r => simp [paramCode,he] at ht
    | inl v =>
      simp [paramCode,he] at ht
      subst t
      exact h p s a v he

theorem filter_ranked {S C X R : Type*} {code : Code S C X} {filter : X → Option R}
    {w : S → ℕ} (h : Ranked code w) :
    Ranked (filterCode code filter) w := by
  intro s a t ht
  cases he : code s a with
  | none => simp [filterCode,he] at ht
  | some v =>
    cases v with
    | inl u =>
      simp [filterCode,he] at ht
      subst t
      exact h s a u he
    | inr x => cases h' : filter x <;> simp [filterCode,he,h'] at ht

def thenRank {S I : Type*} (first : S → ℕ) (second : I → ℕ) (cap : ℕ) : S ⊕ I → ℕ
  | .inl s => first s+cap+1
  | .inr i => second i

theorem then_ranked {S I C X R : Type*} {first : Code S C X} {start : X → I}
    {second : Code I C R} {w : S → ℕ} {v : I → ℕ} {cap : ℕ}
    (h : Ranked first w) (j : Ranked second v) (hw : ∀ x, v (start x)≤cap) :
    Ranked (thenCode first start second) (thenRank w v cap) := by
  intro s a t ht
  cases s with
  | inl s =>
    cases he : first s a with
    | none => simp [thenCode,he] at ht
    | some u =>
      cases u with
      | inl u =>
        simp [thenCode,he] at ht
        subst t
        change w u+cap+1<w s+cap+1
        have := h s a u he
        omega
      | inr x =>
        simp [thenCode,he] at ht
        subst t
        change v (start x)<w s+cap+1
        have := hw x
        omega
  | inr i =>
    cases he : second i a with
    | none => simp [thenCode,he] at ht
    | some u =>
      cases u with
      | inl u =>
        simp [thenCode,he] at ht
        subst t
        exact j i a u he
      | inr r => simp [thenCode,he] at ht

inductive Live {S C R : Type*} (code : Code S C R) : S → ℕ → S → Prop
  | none (s) : Live code s 0 s
  | more {s a t k u} : code s a=some (.inl t) → Live code t k u → Live code s (k+1) u

theorem Live.length_le {S C R : Type*} {code : Code S C R} {w : S → ℕ}
    (rank : Ranked code w) {s k t} (h : Live code s k t) : w t+k≤w s := by
  induction h with
  | none => simp
  | @more s a t k u he _ ih =>
    have := rank s a t he
    omega

theorem bounded_replay {S C R : Type*} {code : Code S C R} {w : S → ℕ}
    (rank : Ranked code w) {s r} (h : Run code s r) :
    ∃ as, as.length≤w s+1 ∧ replay code as s=some r := by
  induction h with
  | @halt s a r he => exact ⟨[a],by simp,by simp [replay,he]⟩
  | @step s a t r he _ ih =>
    obtain ⟨as,hk,hr⟩ := ih
    have := rank s a t he
    exact ⟨a::as,by simp only [List.length_cons]; omega,by simpa [replay,he] using hr⟩

end P11.Complexity.IndexedMachine
