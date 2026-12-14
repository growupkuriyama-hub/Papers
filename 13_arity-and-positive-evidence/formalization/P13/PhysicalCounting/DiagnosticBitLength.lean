import P13.PhysicalCounting.SurveyArithmetic
import P13.PhysicalCounting.TwoTrackVertexRange

/-! Compute a binary bit length by comparing against successive
powers of two. The count is the least exponent whose power exceeds
the unchanged input. Every operation is a checked physical bank sweep. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

structure BitLengthColumns (C : ℕ) where
  zero : Fin C
  arg : Fin C
  count : Fin C
  power : Fin C
  scratch : Fin C
  zeroCount : zero ≠ count
  zeroPower : zero ≠ power
  zeroScratch : zero ≠ scratch
  argCount : arg ≠ count
  argPower : arg ≠ power
  argScratch : arg ≠ scratch
  countPower : count ≠ power
  countScratch : count ≠ scratch
  powerScratch : power ≠ scratch

def bitLengthStop (p : Fin 8) : Bool := decide (p=7)

def bitLengthDriver {C : ℕ} (L : BitLengthColumns C) : Driver C 8 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.copy,L.zero,L.power,false⟩
    else if p=1 then increaseCommand L.zero L.power
    else if p=2 then ⟨.copy,L.zero,L.count,false⟩
    else if p=3 then ⟨.copy,L.arg,L.scratch,false⟩
    else if p=4 then ⟨.subtract,L.power,L.scratch,false⟩
    else if p=5 then ⟨.add,L.power,L.power,false⟩
    else if p=6 then increaseCommand L.zero L.count
    else ⟨.copy,L.zero,L.scratch,false⟩
  branch p f _ _ :=
    if p=0 then .next 1 .stay
    else if p=1 then .next 2 .stay
    else if p=2 then .next 3 .stay
    else if p=3 then .next 4 .stay
    else if p=4 then .next (if f then 7 else 5) .stay
    else if p=5 then .next 6 .stay
    else .next 3 .stay

private def preserved {C : ℕ} (L : BitLengthColumns C) (before after : List (Row C)) : Prop :=
  ∀ p,p≠L.count → p≠L.power → p≠L.scratch → column p after=column p before

private theorem eval_preserved {C : ℕ} (L : BitLengthColumns C) (m : Register.Mode)
    (src dst : Fin C) (f : Bool) (ws : List (Row C))
    (h : dst=L.count ∨ dst=L.power ∨ dst=L.scratch) :
    preserved L ws (evaluate m src dst f ws).2 := by
  intro p hc hp hs
  exact other_column m src dst p f ws (fun he => h.elim (fun hd => hc (he.trans hd))
    (fun hd => hd.elim (fun hd => hp (he.trans hd)) (fun hd => hs (he.trans hd))))

private theorem preserved_trans {C : ℕ} {L : BitLengthColumns C} {xs ys zs : List (Row C)}
    (h : preserved L xs ys) (h' : preserved L ys zs) : preserved L xs zs :=
  fun p hc hp hs => (h' p hc hp hs).trans (h p hc hp hs)

private theorem power_borrow {C : ℕ} (L : BitLengthColumns C) (ws : List (Row C)) :
    (evaluate .subtract L.power L.scratch false (evaluate .copy L.arg L.scratch false ws).2).1=true ↔
      value (column L.arg ws)<value (column L.power ws) :=
  vertex_borrow_iff L.power L.arg L.scratch L.powerScratch ws

private theorem double_exact {C : ℕ} (p : Fin C) (ws : List (Row C))
    (hf : value (column p ws)*2<2^ws.length) :
    value (column p (evaluate .add p p false ws).2)=value (column p ws)*2 := by
  have ha := add_value p p false ws
  cases h : (evaluate .add p p false ws).1 <;> simp [h,Register.bit] at ha <;> omega

private theorem until_power {C N : ℕ} (L : BitLengthColumns C) (x : Fin N→Bool) (i : Fin (N+2))
    (left : ℕ) (ws : List (Row C)) (j a : ℕ)
    (hA : value (column L.arg ws)=a) (hZ : value (column L.zero ws)=0)
    (hJ : value (column L.count ws)=j) (hP : value (column L.power ws)=2^j)
    (hLeft : j+left=Length.width a) (hFit : Length.width a<ws.length) :
    ∃ out, Until (bitLengthDriver L) x bitLengthStop ⟨3,i,ws⟩
        (List.replicate (4*left+2) 0) ⟨7,i,out⟩ ∧
      value (column L.count out)=Length.width a ∧ preserved L ws out := by
  induction left generalizing ws j with
  | zero =>
    let q := (evaluate .copy L.arg L.scratch false ws).2
    let r := evaluate .subtract L.power L.scratch false q
    have hE : j=Length.width a := by omega
    have hB : r.1=true := (power_borrow L ws).mpr (by rw [hA,hP,hE]; exact Length.fits_width _)
    have h3 : nextLive (bitLengthDriver L) x ⟨3,i,ws⟩ 0=some ⟨4,i,q⟩ := by
      simp [nextLive,bitLengthDriver,Command.effect,q,move]
    have h4 : nextLive (bitLengthDriver L) x ⟨4,i,q⟩ 0=some ⟨7,i,r.2⟩ := by
      simp [nextLive,bitLengthDriver,Command.effect,move,←show r=evaluate .subtract L.power L.scratch false q from rfl,hB]
    have hKeep := preserved_trans (eval_preserved L .copy L.arg L.scratch false ws (.inr (.inr rfl)))
      (eval_preserved L .subtract L.power L.scratch false q (.inr (.inr rfl)))
    have hCount : column L.count r.2=column L.count ws :=
      (other_column .subtract L.power L.scratch L.count false q L.countScratch).trans
        (other_column .copy L.arg L.scratch L.count false ws L.countScratch)
    exact ⟨r.2,.more rfl h3 (.more rfl h4 (.done rfl)),
      (congrArg value hCount).trans (hJ.trans hE),hKeep⟩
  | succ left ih =>
    let q := (evaluate .copy L.arg L.scratch false ws).2
    let r := evaluate .subtract L.power L.scratch false q
    let s := (evaluate .add L.power L.power false r.2).2
    let t := (evaluate .add L.zero L.count true s).2
    have hSm : j<Length.width a := by omega
    have hB : r.1=false := by
      cases hb : r.1
      · rfl
      · have h := (power_borrow L ws).mp hb
        rw [hA,hP] at h
        exact (Nat.not_le_of_lt hSm (Length.width_min h)).elim
    have hKeepQR (p : Fin C) (h : p≠L.scratch) : column p r.2=column p ws :=
      (other_column .subtract L.power L.scratch p false q h).trans
        (other_column .copy L.arg L.scratch p false ws h)
    have hLenR : r.2.length=ws.length := (eval_length ..).trans (eval_length ..)
    have hLenS : s.length=ws.length := (eval_length ..).trans hLenR
    have hLenT : t.length=ws.length := (eval_length ..).trans hLenS
    have hRP : value (column L.power r.2)=2^j := (congrArg value (hKeepQR _ L.powerScratch)).trans hP
    have hSP : value (column L.power s)=2^(j+1) := by
      rw [double_exact _ _ (by rw [hRP,hLenR,←pow_succ]; exact Nat.pow_lt_pow_right (by decide) (by omega)),
        hRP,pow_succ]
    have hS0 : value (column L.zero s)=0 := by
      rw [other_column .add L.power L.power L.zero false _ L.zeroPower,hKeepQR _ L.zeroScratch,hZ]
    have hSJ : value (column L.count s)=j := by
      rw [other_column .add L.power L.power L.count false _ L.countPower,hKeepQR _ L.countScratch,hJ]
    have hTJ : value (column L.count t)=j+1 :=
      (survey_increase_exact L.zero L.count s hS0
        (by rw [hSJ,hLenS]; exact (show j+1≤ws.length by omega).trans_lt Nat.lt_two_pow_self)).2.trans
          (congrArg (·+1) hSJ)
    have hKeepR := preserved_trans (eval_preserved L .copy L.arg L.scratch false ws (.inr (.inr rfl)))
      (eval_preserved L .subtract L.power L.scratch false q (.inr (.inr rfl)))
    have hKeepS := preserved_trans hKeepR (eval_preserved L .add L.power L.power false r.2 (.inr (.inl rfl)))
    have hKeepT := preserved_trans hKeepS (eval_preserved L .add L.zero L.count true s (.inl rfl))
    have hTA := (congrArg value (hKeepT _ L.argCount L.argPower L.argScratch)).trans hA
    have hTZ := (congrArg value (hKeepT _ L.zeroCount L.zeroPower L.zeroScratch)).trans hZ
    have hTP := (congrArg value (other_column .add L.zero L.count L.power true s L.countPower.symm)).trans hSP
    have h3 : nextLive (bitLengthDriver L) x ⟨3,i,ws⟩ 0=some ⟨4,i,q⟩ := by
      simp [nextLive,bitLengthDriver,Command.effect,q,move]
    have h4 : nextLive (bitLengthDriver L) x ⟨4,i,q⟩ 0=some ⟨5,i,r.2⟩ := by
      simp [nextLive,bitLengthDriver,Command.effect,move,←show r=evaluate .subtract L.power L.scratch false q from rfl,hB]
    have h5 : nextLive (bitLengthDriver L) x ⟨5,i,r.2⟩ 0=some ⟨6,i,s⟩ := by
      simp [nextLive,bitLengthDriver,Command.effect,s,move]
    have h6 : nextLive (bitLengthDriver L) x ⟨6,i,s⟩ 0=some ⟨3,i,t⟩ := by
      simp [nextLive,bitLengthDriver,Command.effect,increaseCommand,t,move]
    obtain ⟨u,hU,hCount,hKeep⟩ :=
      ih t (j+1) hTA hTZ hTJ hTP (by omega) (by rwa [hLenT])
    refine ⟨u,?_,hCount,preserved_trans hKeepT hKeep⟩
    rw [show 4*(left+1)+2=(4*left+2)+1+1+1+1 by omega]
    exact .more rfl h3 (.more rfl h4 (.more rfl h5 (.more rfl h6 hU)))

theorem bit_length_until {C N : ℕ} (L : BitLengthColumns C) (x : Fin N→Bool) (i : Fin (N+2))
    (ws : List (Row C)) (hZero : value (column L.zero ws)=0)
    (hFit : Length.width (value (column L.arg ws))<ws.length) :
    ∃ out, Until (bitLengthDriver L) x bitLengthStop ⟨0,i,ws⟩
        (List.replicate (4*Length.width (value (column L.arg ws))+5) 0) ⟨7,i,out⟩ ∧
      value (column L.count out)=Length.width (value (column L.arg ws)) ∧
      ∀ p,p≠L.count → p≠L.power → p≠L.scratch → column p out=column p ws := by
  let q := (evaluate .copy L.zero L.power false ws).2
  let r := (evaluate .add L.zero L.power true q).2
  let s := (evaluate .copy L.zero L.count false r).2
  have hLenQ : q.length=ws.length := eval_length ..
  have hLenR : r.length=ws.length := (eval_length ..).trans hLenQ
  have hLenS : s.length=ws.length := (eval_length ..).trans hLenR
  have hQZ : value (column L.zero q)=0 :=
    (congrArg value (other_column .copy L.zero L.power L.zero false ws L.zeroPower)).trans hZero
  have hQP : value (column L.power q)=0 := (congrArg value (copy_destination L.zero L.power false ws)).trans hZero
  have hRP : value (column L.power r)=1 :=
    (survey_increase_exact L.zero L.power q hQZ (by rw [hQP,hLenQ]; exact Nat.one_lt_two_pow (by omega))).2.trans
      (congrArg (·+1) hQP)
  have hKeepQ := eval_preserved L .copy L.zero L.power false ws (.inr (.inl rfl))
  have hKeepR := preserved_trans hKeepQ (eval_preserved L .add L.zero L.power true q (.inr (.inl rfl)))
  have hKeepS := preserved_trans hKeepR (eval_preserved L .copy L.zero L.count false r (.inl rfl))
  have hSZ := (congrArg value (hKeepS _ L.zeroCount L.zeroPower L.zeroScratch)).trans hZero
  have hSA := congrArg value (hKeepS _ L.argCount L.argPower L.argScratch)
  have hSJ : value (column L.count s)=0 := by
    rw [copy_destination,congrArg value (hKeepR _ L.zeroCount L.zeroPower L.zeroScratch),hZero]
  have hSP : value (column L.power s)=2^0 :=
    (congrArg value (other_column .copy L.zero L.count L.power false r L.countPower.symm)).trans hRP
  have h0 : nextLive (bitLengthDriver L) x ⟨0,i,ws⟩ 0=some ⟨1,i,q⟩ := by
    simp [nextLive,bitLengthDriver,Command.effect,q,move]
  have h1 : nextLive (bitLengthDriver L) x ⟨1,i,q⟩ 0=some ⟨2,i,r⟩ := by
    simp [nextLive,bitLengthDriver,Command.effect,increaseCommand,r,move]
  have h2 : nextLive (bitLengthDriver L) x ⟨2,i,r⟩ 0=some ⟨3,i,s⟩ := by
    simp [nextLive,bitLengthDriver,Command.effect,s,move]
  obtain ⟨out,hRun,hV,hKeep⟩ := until_power L x i _ s 0 _ hSA hSZ hSJ hSP
    (Nat.zero_add _) (by rwa [hLenS])
  exact ⟨out,.more rfl h0 (.more rfl h1 (.more rfl h2 hRun)),hV,preserved_trans hKeepS hKeep⟩

theorem bit_length_first {C N : ℕ} (L : BitLengthColumns C) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hZero : value (column L.zero ws)=0)
    (hFit : Length.width (value (column L.arg ws))<ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let D := bitLengthDriver L
    let cap := b+1+C*ws.length
    ∃ as u out,
      as.length≤(4*Length.width (value (column L.arg ws))+5)*(4*(C*ws.length)+3) ∧
      FirstExit (drive D) x (nodeExit bitLengthStop)
        (driveStart D 0 i (b+1) t) as (driveStart D 7 i (b+1) u) ∧
      BoundedTrace (drive D) x cap (driveStart D 0 i (b+1) t) as ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      value (column L.count out)=Length.width (value (column L.arg ws)) ∧
      ∀ p,p≠L.count → p≠L.power → p≠L.scratch → column p out=column p ws := by
  obtain ⟨out,hRun,hV,hKeep⟩ := bit_length_until L x i ws hZero hFit
  obtain ⟨as,u,hLen,hB,hE,hU,hF⟩ := hRun.replay b t hL hRows hR
  rw [List.length_replicate] at hLen
  have hLast : b+C*ws.length<b+1+C*ws.length := by omega
  exact ⟨as,u,out,hLen,hE,hB,hU,hRun.live.width,(hF _ (.inl le_rfl)).trans hL,
    (hF (b+1+C*ws.length) (.inr hLast)).trans hR,hV,hKeep⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
