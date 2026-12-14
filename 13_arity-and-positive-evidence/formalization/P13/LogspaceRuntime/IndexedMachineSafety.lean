import P13.LogspaceRuntime.IndexedMachine

/-! Register invariants for the reusable driver. The invariants cover every
executed label, including branches that subsequently fail. -/
namespace P11.Complexity.IndexedMachine

abbrev Safe {S C R : Type*} (code : Code S C R) (inv : S → Prop) (out : R → Prop) :=
  ∀ s a, inv s → match code s a with
    | none => True
    | some (.inl t) => inv t
    | some (.inr r) => out r

def frameInv {S I : Type*} (main : S → Prop) (sub : S → I → Prop) : Frame S I → Prop
  | .inl s => main s
  | .inr (s,i) => main s ∧ sub s i

theorem driver_safe {S I C R X : Type*} {call : Code I C X}
    {entry : S → C → Plan S I R} {resume : S → X → Option S}
    {main : S → Prop} {sub : S → I → Prop} {ret : S → X → Prop} {out : R → Prop}
    (hentry : ∀ s a, main s → match entry s a with
      | .reject => True | .again t => main t | .invoke i => sub s i | .answer r => out r)
    (hcall : ∀ s, main s → Safe call (sub s) (ret s))
    (hresume : ∀ s x t, main s → ret s x → resume s x = some t → main t) :
    Safe (driver call entry resume) (frameInv main sub) out := by
  intro f a hf
  cases f with
  | inl s =>
    change main s at hf
    have h := hentry s a hf
    cases he : entry s a <;> simp [driver,he,frameInv,he ▸ h,hf]
  | inr si =>
    obtain ⟨s,i⟩ := si
    obtain ⟨hs,hi⟩ : main s ∧ sub s i := hf
    have h := hcall s hs i a hi
    cases he : call i a with
    | none => simp [driver,he]
    | some v =>
      rw [he] at h
      cases v with
      | inl j => exact (by simpa [driver,he,frameInv,hs] using h)
      | inr x =>
        cases hw : resume s x with
        | none => simp [driver,he,hw]
        | some t => exact (by simpa [driver,he,hw,frameInv] using hresume s x t hs h hw)

theorem param_safe {P S C R : Type*} {code : P → Code S C R}
    {inv : P → S → Prop} {out : P → R → Prop} {hp : P → Prop}
    (h : ∀ p, hp p → Safe (code p) (inv p) (out p)) {r : R → Prop}
    (hr : ∀ p x, hp p → out p x → r x) :
    Safe (paramCode code) (fun p => hp p.1 ∧ inv p.1 p.2) r := by
  rintro ⟨p,s⟩ a ⟨hp',hs⟩
  have hh := h p hp' s a hs
  cases he : code p s a with
  | none => simp [paramCode,he]
  | some v =>
    rw [he] at hh
    cases v with
    | inl t => exact (by simpa [paramCode,he,hp'] using hh)
    | inr x => exact (by simpa [paramCode,he] using hr p x hp' hh)

theorem filter_safe {S C R X : Type*} {code : Code S C X} {filter : X → Option R}
    {inv : S → Prop} {out : X → Prop} {ret : R → Prop}
    (h : Safe code inv out) (hf : ∀ x r, out x → filter x = some r → ret r) :
    Safe (filterCode code filter) inv ret := by
  intro s a hs
  have hh := h s a hs
  cases he : code s a with
  | none => simp [filterCode,he]
  | some v =>
    rw [he] at hh
    cases v with
    | inl t => exact (by simpa [filterCode,he] using hh)
    | inr x =>
      cases hw : filter x with
      | none => simp [filterCode,he,hw]
      | some r => exact (by simpa [filterCode,he,hw] using hf x r hh hw)

def seqInv {S I : Type*} (p : S → Prop) (q : I → Prop) : S ⊕ I → Prop
  | .inl s => p s
  | .inr i => q i

theorem then_safe {S I C X R : Type*} {first : Code S C X} {second : Code I C R}
    {start : X → I} {p : S → Prop} {q : I → Prop} {v : X → Prop} {w : R → Prop}
    (h : Safe first p v) (j : Safe second q w) (hi : ∀ x, v x → q (start x)) :
    Safe (thenCode first start second) (seqInv p q) w := by
  intro f a hf
  cases f with
  | inl s =>
    have hh := h s a hf
    cases he : first s a with
    | none => simp [thenCode,he]
    | some u =>
      rw [he] at hh
      cases u with
      | inl t => exact (by simpa [thenCode,he,seqInv] using hh)
      | inr x => exact (by simpa [thenCode,he,seqInv] using hi x hh)
  | inr i =>
    have hh := j i a hf
    cases he : second i a with
    | none => simp [thenCode,he]
    | some u =>
      rw [he] at hh
      cases u <;> simpa [thenCode,he,seqInv] using hh

/-- Projecting to the invariant-preserving register layout does not add
extra rejection cases or change which local choices can be taken. -/
def restrictCode {S C R : Type*} (code : Code S C R) {inv : S → Prop} {out : R → Prop}
    (safe : Safe code inv out) : Code {s // inv s} C R := fun s a =>
  match h : code s.val a with
  | none => none
  | some (.inr r) => some (.inr r)
  | some (.inl t) => some (.inl ⟨t,by simpa [h] using safe s.val a s.property⟩)

theorem restrict_forget {S C R : Type*} {code : Code S C R} {inv : S → Prop}
    {out : R → Prop} (safe : Safe code inv out) (s : {s // inv s}) (a : C) :
    (restrictCode code safe s a).map (Sum.map Subtype.val id)=code s.val a := by
  unfold restrictCode
  split <;> simp_all

theorem restrict_replay {S C R : Type*} {code : Code S C R} {inv : S → Prop} {out : R → Prop}
    (safe : Safe code inv out) (as : List C) (s : {s // inv s}) :
    replay (restrictCode code safe) as s = replay code as s.val := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    have hh := restrict_forget safe s a
    cases h : restrictCode code safe s a with
    | none => simp [replay,h,←hh]
    | some x =>
      cases x with
      | inr r => simp [replay,h,←hh]
      | inl t => simp only [replay,h,←hh,Option.map_some,Sum.map_inl]; exact ih _

theorem restrict_run_iff {S C R : Type*} {code : Code S C R} {inv : S → Prop} {out : R → Prop}
    (safe : Safe code inv out) (s : {s // inv s}) (r : R) :
    Run (restrictCode code safe) s r ↔ Run code s.val r := by
  simp only [run_iff_replay,restrict_replay]

end P11.Complexity.IndexedMachine
