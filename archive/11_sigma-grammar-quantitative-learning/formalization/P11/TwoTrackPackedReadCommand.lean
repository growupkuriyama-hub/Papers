import P11.TwoTrackPatchAddress

/-! Read the indexed work bit without changing the packed tape.
The controller computes its own shift count from a preserved
width-minus-one register, using just one supplied work address. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (Row Rows column Snapshot Jump nextLive Until)

def readPC (p : Fin 5) : Fin 8 := Fin.natAdd 3 p

private def readJump : Jump 5 → Jump 8
  | .next p d => .next (readPC p) d
  | .accept => .accept
  | .reject => .reject

def packedReadDriver (r : AddressedPatch) : Wide.Driver slots 8 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.copy,r.patch.target,r.patch.copy,false⟩
    else if p=1 then ⟨.copy,r.width,r.patch.reverseIndex,false⟩
    else if p=2 then ⟨.subtract,r.patch.index,r.patch.reverseIndex,false⟩
    else (selectBitDriver r.patch.reverseIndex r.patch.copy).cmd ⟨p.val-3,by omega⟩
  branch p f x a :=
    if p=0 then .next 1 .stay
    else if p=1 then .next 2 .stay
    else if p=2 then .next 3 .stay
    else readJump ((selectBitDriver r.patch.reverseIndex r.patch.copy).branch ⟨p.val-3,by omega⟩ f x a)

def packedReadStop (p : Fin 8) : Bool := p==6 || p==7

private theorem relabel_read_stop (p : Fin 5) : packedReadStop (readPC p)=selectBitStop p := by
  fin_cases p <;> decide

private theorem relabel_read_step {n : ℕ} (r : AddressedPatch) (inp : Fin n → Bool)
    (s t : Snapshot slots 5 n) (a : Fin 1) (_ : selectBitStop s.pc=false)
    (h : nextLive (selectBitDriver r.patch.reverseIndex r.patch.copy) inp s a=some t) :
    nextLive (packedReadDriver r) inp (s.relabel readPC) a=some (t.relabel readPC) := by
  have hv : (readPC s.pc).val=3+s.pc.val := rfl
  have hn : readPC s.pc≠0 := by intro he; have := congrArg Fin.val he; omega
  have hn' : readPC s.pc≠1 := by intro he; have := congrArg Fin.val he; omega
  have hn'' : readPC s.pc≠2 := by intro he; have := congrArg Fin.val he; omega
  have hh : (⟨(readPC s.pc).val-3,by omega⟩ : Fin 5)=s.pc :=
    Fin.ext (by change (readPC s.pc).val-3=s.pc.val; omega)
  apply Wide.nextLive_relabel readPC _ _ h
  · simp only [packedReadDriver,if_neg hn,if_neg hn',if_neg hn'',hh]
  · intro d hd
    simp only [packedReadDriver,if_neg hn,if_neg hn',if_neg hn'',hh,readJump,hd]

theorem packed_read_until {n : ℕ} (r : AddressedPatch) (inp : Fin n → Bool)
    (i : Fin (n+2)) (xs : List (Row slots)) (j : ℕ)
    (hjW : j<xs.length) (hz : value (column (ev zero) xs)=0)
    (hj : value (column r.patch.index xs)=j)
    (hlim : value (column r.width xs)=xs.length-1) :
    ∃ w ys, w.length≤2*(xs.length-j)+3 ∧
      Until (packedReadDriver r) inp packedReadStop ⟨0,i,xs⟩ w
        ⟨if (value (column r.patch.target xs)).testBit j then 7 else 6,i,ys⟩ ∧
      ∀ p, p≠r.patch.reverseIndex → p≠r.patch.copy → column p ys=column p xs := by
  let R := r.patch
  let u := (Wide.evaluate .copy R.target R.copy false xs).2
  let v := (Wide.evaluate .copy r.width R.reverseIndex false u).2
  let z := (Wide.evaluate .subtract R.index R.reverseIndex false v).2
  have huL : u.length=xs.length := Wide.eval_length ..
  have hvL : v.length=xs.length := (Wide.eval_length ..).trans huL
  have hzL : z.length=xs.length := (Wide.eval_length ..).trans hvL
  have huF (p : Fin slots) (hp : p≠R.copy) : column p u=column p xs :=
    Wide.other_column _ _ _ _ _ _ hp
  have hzF (p : Fin slots) (hr : p≠R.reverseIndex) : column p z=column p u :=
    (Wide.other_column _ _ _ _ _ _ hr).trans (Wide.other_column _ _ _ _ _ _ hr)
  have hvJ : value (column R.index v)=j := by
    rw [show column R.index v=column R.index u from Wide.other_column _ _ _ _ _ _ (R.apart (by decide))]
    rw [huF _ (R.apart (by decide)),hj]
  have hvR : value (column R.reverseIndex v)=xs.length-1 := by
    change value (column R.reverseIndex (Wide.evaluate .copy r.width R.reverseIndex false u).2)=_
    rw [Wide.copy_destination,huF _ (r.widthAway _),hlim]
  have ha := Wide.subtract_value R.index R.reverseIndex false v
  change value (column R.reverseIndex z)+value (column R.index v)+Register.bit false =
    value (column R.reverseIndex v)+2^v.length*Register.bit
      (Wide.evaluate .subtract R.index R.reverseIndex false v).1 at ha
  rw [hvJ,hvR,hvL] at ha
  have hzlt : value (column R.reverseIndex z)<2^xs.length := by
    simpa only [column,List.length_map,hzL] using Counter.value_lt (column R.reverseIndex z)
  have hzR : value (column R.reverseIndex z)=xs.length-1-j := by
    cases hf : (Wide.evaluate .subtract R.index R.reverseIndex false v).1 <;>
      simp only [hf,Register.bit,Bool.false_eq_true,if_false,if_true,
        Nat.mul_zero,Nat.mul_one,Nat.add_zero] at ha <;> omega
  have hzZ : value (column (ev zero) z)=0 := by rw [hzF _ (R.notZero _),huF _ (R.notZero _),hz]
  have hzC : column R.copy z=column R.target xs :=
    (hzF _ (R.apart (by decide))).trans (Wide.copy_destination R.target R.copy false xs)
  let m := xs.length-1-j
  obtain ⟨w,ys,hl,he,hkeep⟩ := select_bit_until R.reverseIndex R.copy
    (R.notZero _) (R.notZero _) (R.apart (by decide)) inp i z m hzZ hzR
      (by rw [hzL]; dsimp [m]; omega)
  have hj' : z.length-1-m=j := by rw [hzL]; dsimp [m]; omega
  rw [hj',hzC] at he
  let f := (value (column R.target xs)).testBit j
  have h0 : nextLive (packedReadDriver r) inp ⟨0,i,xs⟩ 0=some ⟨1,i,u⟩ := rfl
  have h1 : nextLive (packedReadDriver r) inp ⟨1,i,u⟩ 0=some ⟨2,i,v⟩ := rfl
  have h2 : nextLive (packedReadDriver r) inp ⟨2,i,v⟩ 0=some ⟨3,i,z⟩ := rfl
  have hpc : readPC (if f then 4 else 3)=if f then 7 else 6 := by cases f <;> rfl
  have hdone : packedReadStop (if f then 7 else 6)=true := by cases f <;> decide
  have htail : Until (packedReadDriver r) inp packedReadStop
      (Snapshot.relabel readPC ⟨if f then 4 else 3,i,ys⟩) [] ⟨if f then 7 else 6,i,ys⟩ := by
    have hEq : Snapshot.relabel readPC ⟨if f then 4 else 3,i,ys⟩ =
        (⟨if f then 7 else 6,i,ys⟩ : Snapshot slots 8 n) := by
      change (⟨readPC (if f then 4 else 3),i,ys⟩ : Snapshot slots 8 n)=_
      rw [hpc]
    rw [hEq]
    exact .done hdone
  refine ⟨0::0::0::(w++[]),ys,?_,.more rfl h0 (.more rfl h1 (.more rfl h2 ?_)),?_⟩
  · simp only [List.length_cons,List.append_nil]
    dsimp [m] at hl
    omega
  · exact Until.graft readPC (fun p hp => (relabel_read_stop p).trans hp)
      (relabel_read_step r inp) he htail
  · intro p hr hc
    exact (hkeep p hr hc).trans ((hzF p hr).trans (huF p hc))

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
