import P13.PhysicalInputRead.TwoTrackSpace
import P13.PhysicalTableRead.TwoTrackBoundedLink

/-! A write-only output channel for a physical tape program. An
emission is a local finite-control action, not a read/write record of
past output. The binary compiler emits only at the decoded action
in each four-step packet. -/
namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open TwoTrack

structure SourceWriter (q c : ℕ) where
  machine : Source q c
  emit : Fin q→InputSymbol→Symbol→Fin c→Option Bool

structure BinaryWriter (q c : ℕ) where
  machine : Program q c
  emit : Fin q→InputSymbol→Bool→Fin c→Option Bool

def compileWriter {q c : ℕ} (W : SourceWriter q c) : BinaryWriter (controlSize q) c where
  machine := compile W.machine
  emit p i bit a :=
    match phaseCodec q p with
    | .inr (.inl (s,first)) => W.emit s i (first,bit) a
    | _ => none

def SourceWriter.outputAt {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (p : Config q N) (a : Fin c) : Option Bool :=
  match p with
  | some (some (s,i,j,t)) => W.emit s (readInput x i) (t j) a
  | _ => none

def BinaryWriter.outputAt {q c N : ℕ} (W : BinaryWriter q c) (x : Fin N→Bool)
    (p : UnboundedState q N) (a : Fin c) : Option Bool :=
  match p with
  | some (some (s,i,j,t)) => W.emit s (readInput x i) (t j) a
  | _ => none

/-- The output is derived from the trace. Neither the next state nor
the next emission can consult the output already produced. -/
def emission {P D : Type*} (step : P→D→P) (emit : P→D→Option Bool) (p : P) :
    List D→List Bool
  | [] => []
  | a::as => (emit p a).toList ++ emission step emit (step p a) as

theorem emission_append {P D : Type*} (step : P→D→P) (emit : P→D→Option Bool)
    (p : P) (as bs : List D) :
    emission step emit p (as++bs)=emission step emit p as++emission step emit (read step p as) bs := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,emission,read_cons,ih,List.append_assoc]

private theorem output_aligned {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (p : Config q N) (a : Fin c) :
    (compileWriter W).outputAt x (encode p) a=none := by
  rcases p with _|(_|⟨s,i,j,t⟩) <;> simp [compileWriter,BinaryWriter.outputAt,encode,active,aligned]

private theorem output_other_phase {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (h : Fin q × Bool × Direction ⊕ Fin q × Direction) (i : Fin (N+2)) (j : ℕ)
    (t : ℕ→Bool) (a : Fin c) :
    (compileWriter W).outputAt x (active (.inr (.inr h)) i j t) a=none := by
  simp [compileWriter,BinaryWriter.outputAt,active]

theorem emit_packet {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (p : Config q N) (a₀ a a₂ a₃ : Fin c) :
    emission (unboundedStep (compileWriter W).machine x) ((compileWriter W).outputAt x) (encode p)
      [a₀,a,a₂,a₃]=(W.outputAt x p a).toList := by
  rcases p with _|(_|⟨pc,i,j,t⟩)
  · rfl
  · rfl
  let M := W.machine
  let V := compileWriter W
  let F := unboundedStep V.machine x
  let p : Config q N := some (some (pc,i,j,t))
  let r := active (reading pc (t j).1) i (2*j+1) (pack t)
  have h₁ : F (encode p) a₀=r := by
    change unboundedStep (compile M) x (active (aligned pc) i (2*j) (pack t)) a₀=r
    have hWrite : writeNat (pack t) (2*j) (t j).1=pack t := by rw [←pack_first,write_same_value]
    simp only [micro_step,codeAction,aligned,move,moveNat,pack_first,hWrite]
    rfl
  have hE : V.outputAt x r a=W.outputAt x p a := by
    simp [V,r,p,compileWriter,BinaryWriter.outputAt,SourceWriter.outputAt,active,reading,pack_second]
  change emission F (V.outputAt x) (encode p) [a₀,a,a₂,a₃]=_
  have hAlign : V.outputAt x (encode p) a₀=none := output_aligned W x p a₀
  simp only [emission,hAlign,h₁,hE,Option.toList_none,List.nil_append]
  suffices hRest : V.outputAt x (F r a) a₂=none ∧ V.outputAt x (F (F r a) a₂) a₃=none by
    rw [hRest.1,hRest.2]
    simp
    rfl
  have hLeft : moveNat .left (2*j+1)=some (2*j) := by
    simp [moveNat,show 2*j+1≠0 by omega]
  have hMicro : F r a=
      match M.action pc (readInput x i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next k v di dj =>
        match move di i with
        | none => some none
        | some i' => active (writing k v.1 dj) i' (2*j) (writeNat (pack t) (2*j+1) v.2) := by
    change unboundedStep (compile M) x (active (reading pc (t j).1) i (2*j+1) (pack t)) a=_
    rw [micro_step]
    simp only [codeAction,reading,pack_second,Prod.eta,hLeft]
    cases he : M.action pc (readInput x i) (t j) a with
    | accept => rfl
    | reject => rfl
    | next k v di dj => cases hi : move di i <;> simp [hi,hLeft,active]
  rw [hMicro]
  cases he : M.action pc (readInput x i) (t j) a with
  | accept => exact ⟨rfl,rfl⟩
  | reject => exact ⟨rfl,rfl⟩
  | next k v di dj =>
    cases hi : move di i with
    | none => simp only [hi]; exact ⟨rfl,rfl⟩
    | some i' =>
      simp only [hi]
      refine ⟨output_other_phase W x _ _ _ _ _,?_⟩
      change V.outputAt x (unboundedStep (compile M) x (active (writing k v.1 dj) i' (2*j)
        (writeNat (pack t) (2*j+1) v.2)) a₂) a₃=none
      rw [micro_step]
      simp only [codeAction,writing,move]
      cases hMove : moveNat dj (2*j) with
      | none => simp only [hMove]; rfl
      | some j' => simp only [hMove]; exact output_other_phase W x _ _ _ _ _

theorem emit_expand {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (p : Config q N) (choices : List (Fin c)) :
    emission (unboundedStep (compileWriter W).machine x) ((compileWriter W).outputAt x)
      (encode p) (TwoTrack.expand choices) =
      emission (TwoTrack.step W.machine x) (W.outputAt x) p choices := by
  induction choices generalizing p with
  | nil => rfl
  | cons a as ih =>
    change emission _ _ (encode p) ([a,a,a,a]++TwoTrack.expand as)=_
    rw [emission_append,emit_packet]
    change _ ++ emission _ _
      (read (unboundedStep (compile W.machine) x) (encode p) [a,a,a,a]) _ =_
    rw [four_steps,ih]
    rfl

theorem extract_output_packets {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (p : Config q N) (k : ℕ) (as : List (Fin c)) (hlen : as.length=4*k) :
    ∃ bs, bs.length=k ∧
      read (unboundedStep (compileWriter W).machine x) (encode p) as=
        encode (read (TwoTrack.step W.machine x) p bs) ∧
      emission (unboundedStep (compileWriter W).machine x) ((compileWriter W).outputAt x) (encode p) as=
        emission (TwoTrack.step W.machine x) (W.outputAt x) p bs := by
  induction k generalizing as p with
  | zero =>
    have he : as=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst as
    exact ⟨[],rfl,rfl,rfl⟩
  | succ k ih =>
    match as with
    | a₀::a::a₂::a₃::as =>
      have hh : as.length=4*k := by simp at hlen; omega
      obtain ⟨bs,hLen,hState,hOut⟩ := ih (TwoTrack.step W.machine x p a) as hh
      refine ⟨a::bs,by simp [hLen],?_,?_⟩
      · change read (unboundedStep (compile W.machine) x) (encode p) ([a₀,a,a₂,a₃]++as)=_
        rw [read_append,four_steps,read_cons]
        exact hState
      · change emission _ _ (encode p) ([a₀,a,a₂,a₃]++as)=_
        rw [emission_append,emit_packet]
        change _ ++ emission _ _
          (read (unboundedStep (compile W.machine) x) (encode p) [a₀,a,a₂,a₃]) as=_
        rw [four_steps,hOut]
        rfl
    | [] => simp at hlen
    | [_] => simp at hlen; omega
    | [_,_] => simp at hlen; omega
    | [_,_,_] => simp at hlen; omega


/-- The prepared writer's reported macro trace is replayed on the
fixed binary program with the same output, including its returned
configuration and all intermediate work-head bounds. -/
theorem replay_writer_first_exit {q c N cap : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (f : Fin q→Bool) {p u : Config q N} {as : List (Fin c)} {out : List Bool}
    (he : FirstExit W.machine x f p as u) (hB : BoundedTrace W.machine x cap p as)
    (hO : emission (TwoTrack.step W.machine x) (W.outputAt x) p as=out) :
    Within (compileWriter W).machine x (2*cap+1) (encode p) (TwoTrack.expand as) ∧
    read (unboundedStep (compileWriter W).machine x) (encode p) (TwoTrack.expand as)=encode u ∧
    emission (unboundedStep (compileWriter W).machine x) ((compileWriter W).outputAt x)
      (encode p) (TwoTrack.expand as)=out := by
  refine ⟨hB.expand,?_,(emit_expand W x p as).trans hO⟩
  change read (unboundedStep (compile W.machine) x) (encode p) (TwoTrack.expand as)=encode u
  rw [read_expand,he.before.replay]

private theorem no_output_after_accept {q c N : ℕ} (W : BinaryWriter q c) (x : Fin N→Bool)
    (as : List (Fin c)) :
    emission (unboundedStep W.machine x) (W.outputAt x) none as=[] := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

/-- The compiler preserves the output, even for a physical trace
that first halts during its final packet and uses different choices
within a packet. Padding an accepting trace adds no output. -/
theorem binary_output_accepts_iff {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool)
    (p : Config q N) (out : List Bool) :
    (∃ as, read (unboundedStep (compileWriter W).machine x) (encode p) as=none ∧
      emission (unboundedStep (compileWriter W).machine x) ((compileWriter W).outputAt x) (encode p) as=out) ↔
    ∃ bs, read (TwoTrack.step W.machine x) p bs=none ∧ emission (TwoTrack.step W.machine x) (W.outputAt x) p bs=out := by
  constructor
  · rintro ⟨as,hR,hO⟩
    cases as with
    | nil => exact ⟨[],(encode_accept p).mp hR,hO⟩
    | cons a as =>
      let w := a::as
      let t := List.replicate (4-w.length%4) a
      have hLen : (w++t).length=4*(w.length/4+1) := by
        simp only [t,List.length_append,List.length_replicate]
        omega
      have hR' : read (unboundedStep (compileWriter W).machine x) (encode p) (w++t)=none := by
        rw [read_append,show read _ _ w=none from hR]
        exact accept_absorbs W.machine x t
      have hO' : emission (unboundedStep (compileWriter W).machine x) ((compileWriter W).outputAt x)
          (encode p) (w++t)=out := by
        rw [emission_append,show read _ _ w=none from hR,no_output_after_accept,
          List.append_nil]
        exact hO
      obtain ⟨bs,_,hP,hB⟩ := extract_output_packets W x p _ _ hLen
      exact ⟨bs,(encode_accept _).mp (hP.symm.trans hR'),hB.symm.trans hO'⟩
  · rintro ⟨bs,hR,hO⟩
    exact ⟨TwoTrack.expand bs,by change read (unboundedStep (compile W.machine) x) _ _=none; rw [read_expand,hR]; rfl,
      (emit_expand W x p bs).trans hO⟩

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
