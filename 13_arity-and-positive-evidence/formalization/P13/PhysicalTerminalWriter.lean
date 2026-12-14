import P13.PhysicalCounting.FleischerJackEmitBit
import P13.PhysicalCounting.CountingFixedTime

/-! Turn an exact writer handoff into actual machine acceptance.
A deterministic binary writer that has a bounded accepting trace
has bounded space on every trace and a unique accepting output. -/
namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter (silent_emission)

def acceptSilent (c : ℕ) : SourceWriter 1 c := ⟨⟨0,fun _ _ _ _ => .accept⟩,fun _ _ _ _ => none⟩

def acceptWriter {q c : ℕ} (W : SourceWriter q c) (stop : Fin q→Bool) :=
  linkWriter W (acceptSilent c) stop (fun _ => 0)

private theorem trace_read_head {q c n cap : ℕ} {M : Source q c} {x : Fin n→Bool}
    {p : Config q n} {as : List (Fin c)} (h : BoundedTrace M x cap p as) :
    head (read (TwoTrack.step M x) p as)≤cap := by
  induction h with
  | nil hp => exact hp
  | cons _ _ ih => exact ih

theorem WriterCall.accept_binary {q c n cap D : ℕ} {W : SourceWriter q c} {x : Fin n→Bool}
    {f : Fin q→Bool} {p u : Config q n} {out : List Bool} (a : Fin c)
    (h : WriterCall W x f cap D p u out) :
    let U := acceptWriter W f
    let M := compileWriter U
    let start := encode (mapConfig (leftPC (r:=1)) p)
    ∃ as, as.length≤4*(D+2) ∧ Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=out := by
  let V := acceptSilent c
  let U := acceptWriter W f
  let next := fun (_ : Fin q) => (0 : Fin 1)
  obtain ⟨as,hT,hE,hB,hO⟩ := h.witnessed
  have hS : head u≤cap := by simpa only [hE.before.replay] using trace_read_head hB
  have hTail : TwoTrack.step V.machine x (resumeConfig next u) a=none := by
    have ha := hE.at_end
    rcases u with _|(_|⟨pc,i,j,t⟩)
    · contradiction
    · contradiction
    · rfl
  have hBoundV : BoundedTrace V.machine x cap (resumeConfig next u) [a] := by
    refine .cons (by simpa [resumeConfig] using hS) ?_
    rw [hTail]
    exact .nil (Nat.zero_le _)
  obtain ⟨hAll,hRead⟩ := hE.chain_bounded W.machine V.machine f next x a hB hBoundV
  have hRead' : read (TwoTrack.step U.machine x) (mapConfig leftPC p) (as++a::[a])=none := by
    change read (TwoTrack.step (TwoTrack.link W.machine V.machine f next) x) (mapConfig leftPC p) _=_
    rw [hRead,read_cons,read_nil,hTail]
    rfl
  have hWord := linked_emission W V f next x hE a [a]
  rw [hO,silent_emission V x _ _ (fun _ _ _ _ => rfl),List.append_nil] at hWord
  refine ⟨TwoTrack.expand (as++a::[a]),?_,hAll.expand,?_,
    (emit_expand U x _ _).trans hWord⟩
  · rw [Counter.expand_length]
    exact Nat.mul_le_mul_left 4 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  · change read (unboundedStep (compile U.machine) x) (encode (mapConfig leftPC p)) _=none
    rw [read_expand,hRead']
    rfl

private theorem within_halted {q N cap : ℕ} (M : Program q 1) (x : Fin N→Bool) (bs : List (Fin 1)) :
    Within M x cap none bs := by
  induction bs with
  | nil => exact .nil trivial
  | cons _ _ ih => exact .cons trivial ih

theorem deterministic_within_all {q N cap : ℕ} (M : Program q 1) (x : Fin N→Bool)
    {p : UnboundedState q N} {as : List (Fin 1)}
    (h : Within M x cap p as) (hR : read (unboundedStep M x) p as=none)
    (bs : List (Fin 1)) : Within M x cap p bs := by
  induction h generalizing bs with
  | @nil p _ =>
    change p=none at hR
    subst p
    exact within_halted M x bs
  | @cons p a as hp _ ih =>
    cases bs with
    | nil => exact .nil hp
    | cons b bs =>
      have he : b=a := Subsingleton.elim _ _
      subst b
      exact .cons hp (ih hR bs)

private theorem binary_emission_halted {q N : ℕ} (W : BinaryWriter q 1) (x : Fin N→Bool)
    (bs : List (Fin 1)) :
    emission (unboundedStep W.machine x) (W.outputAt x) none bs=[] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem deterministic_success_output_unique {q N : ℕ} (W : BinaryWriter q 1) (x : Fin N→Bool)
    (p : UnboundedState q N) (as bs : List (Fin 1))
    (ha : read (unboundedStep W.machine x) p as=none) (hb : read (unboundedStep W.machine x) p bs=none) :
    emission (unboundedStep W.machine x) (W.outputAt x) p as=
      emission (unboundedStep W.machine x) (W.outputAt x) p bs := by
  induction as generalizing p bs with
  | nil =>
    change p=none at ha
    subst p
    exact (binary_emission_halted W x bs).symm
  | cons a as ih =>
    cases bs with
    | nil =>
      change p=none at hb
      subst p
      exact binary_emission_halted W x (a::as)
    | cons b bs =>
      have he : b=a := Subsingleton.elim _ _
      subst b
      simp only [emission]
      rw [ih _ _ ha hb]

theorem deterministic_short_output {q N cap : ℕ} (W : BinaryWriter q 1) (x : Fin N→Bool)
    {p : UnboundedState q N} {as : List (Fin 1)} {out : List Bool}
    (h : Within W.machine x cap p as) (hR : read (unboundedStep W.machine x) p as=none)
    (hO : emission (unboundedStep W.machine x) (W.outputAt x) p as=out) :
    ∃ bs, bs.length+1≤size q N cap ∧ Within W.machine x cap p bs ∧
      read (unboundedStep W.machine x) p bs=none ∧
      emission (unboundedStep W.machine x) (W.outputAt x) p bs=out := by
  obtain ⟨bs,hLen,hWith,hRead⟩ := shorten_within_accept W.machine x p as h hR
  exact ⟨bs,hLen,hWith,hRead,(deterministic_success_output_unique W x p bs as hRead hR).trans hO⟩

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
