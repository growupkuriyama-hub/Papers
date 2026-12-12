import P11.TwoTrackWideBank

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

private def image {C : ℕ} (w : ℕ) (rs : Fin C → ℕ) (b p : ℕ) : Symbol :=
  if p=b ∨ p=b+1+C*w then Counter.marker
  else if h : b<p ∧ p<b+1+C*w then
    let hp : 0<C := by
      by_contra hn
      have he : C=0 := by omega
      rw [he,Nat.zero_mul,Nat.add_zero] at h
      omega
    Counter.payload ((rs ⟨(p-b-1)%C,Nat.mod_lt _ hp⟩).testBit ((p-b-1)/C))
  else if p%2=0 then Counter.payload true else blank

private def check {C : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool)
    (w : ℕ) (rs : Fin C → ℕ) (g : Bool) (expected : ℕ) : Bool :=
  let m := compile (Wide.program (c:=1) mode src dst f)
  let t := image w rs 2
  let exp := image w (fun i => if i=dst then expected else rs i) 2
  let p₀ := encode (Wide.active (Wide.ready src f) (2 : Fin (2+2)) 3 t)
  let fuel := 16*(C*w)+8
  let limit := 2*(3+C*w)+1
  let data := fun j : Fin 2 => j.val=1
  let run := (List.replicate fuel (0 : Fin 1)).foldl (fun (p,ok) a =>
    let p' := unboundedStep m data p a
    (p',ok && decide (workHead p'≤limit))) (p₀,true)
  match run with
  | (some (some (s,i,j,u)),ok) =>
    ok && (i.val==2) && (j==4) &&
    (s == (phaseCodec _).symm (aligned ((Wide.codec C).symm (Wide.done g)))) &&
    (List.range (limit+6)).all (fun p => u p==pack exp p)
  | _ => false

private def regs (i : Fin 4) : ℕ := if i.val=0 then 1 else if i.val=1 then 5 else if i.val=2 then 6 else 3

example : check .copy (0 : Fin 4) 3 false 3 regs false 1 = true := by native_decide
example : check .copy (3 : Fin 4) 0 false 3 regs false 3 = true := by native_decide
example : check .compare (2 : Fin 4) 3 false 3 regs true 3 = true := by native_decide
example : check .add (2 : Fin 4) 1 false 3 regs true 3 = true := by native_decide
example : check .subtract (2 : Fin 4) 0 false 3 regs true 3 = true := by native_decide
example : check .subtract (0 : Fin 4) 3 false 3 regs false 2 = true := by native_decide
example : check .add (0 : Fin 1) 0 false 3 (fun _ => 5) true 2 = true := by native_decide
example : check .add (0 : Fin 4) 1 true 0 (fun _ => 0) true 0 = true := by native_decide
