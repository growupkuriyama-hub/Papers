import P13.PhysicalCounting.DiagnosticPositiveDimensions

/-! A checked closed interval comparison. Both endpoint equalities
succeed. Either strict failure enters a genuine rejecting arm. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open TwoTrack.CommandLoop

def intervalStop (p : Fin 6) : Bool := decide (4≤p.val)

def intervalFlag {C : ℕ} (p : Fin (6*Wide.size C)) : Bool :=
  ((finProdFinEquiv (m:=6) (n:=Wide.size C)).symm p).1==4

def intervalDriver {C : ℕ} (lo hi arg scratch : Fin C) : Driver C 6 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.copy,arg,scratch,false⟩
    else if p=1 then ⟨.subtract,lo,scratch,false⟩
    else if p=2 then ⟨.copy,hi,scratch,false⟩
    else ⟨.subtract,arg,scratch,false⟩
  branch p f _ _ :=
    if p=0 then .next 1 .stay
    else if p=1 then .next (if f then 5 else 2) .stay
    else if p=2 then .next 3 .stay
    else .next (if f then 5 else 4) .stay

theorem interval_bounded_first {C N : ℕ} (lo hi arg scratch : Fin C)
    (hLo : lo≠scratch) (hHi : hi≠scratch) (hArg : arg≠scratch) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let D := intervalDriver lo hi arg scratch
    let passed := (value (column lo ws)≤value (column arg ws) ∧ value (column arg ws)≤value (column hi ws))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (zs : List (Row C)) (p : Fin (6*Wide.size C)),
      as.length≤4*(4*(C*ws.length)+3) ∧
      FirstExit (drive D) x (nodeExit intervalStop) (driveStart D 0 i (b+1) t) as (some (some (p,i,b+1,u))) ∧
      BoundedTrace (drive D) x cap (driveStart D 0 i (b+1) t) as ∧
      (intervalFlag p=true ↔ passed) ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      ∀ k,k≠scratch → column k zs=column k ws := by
  let D := intervalDriver lo hi arg scratch
  let q := (evaluate .copy arg scratch false ws).2
  let r := evaluate .subtract lo scratch false q
  let s := (evaluate .copy hi scratch false r.2).2
  let v := evaluate .subtract arg scratch false s
  have hKeepR (k : Fin C) (hk : k≠scratch) : column k r.2=column k ws :=
    (other_column .subtract lo scratch k false q hk).trans (other_column .copy arg scratch k false ws hk)
  have hKeepV (k : Fin C) (hk : k≠scratch) : column k v.2=column k ws :=
    (other_column .subtract arg scratch k false s hk).trans
      ((other_column .copy hi scratch k false r.2 hk).trans (hKeepR k hk))
  have hR : r.1=true ↔ value (column arg ws)<value (column lo ws) := vertex_borrow_iff lo arg scratch hLo ws
  have hV : v.1=true ↔ value (column hi ws)<value (column arg ws) := by
    have h := vertex_borrow_iff arg hi scratch hArg r.2
    change v.1=true ↔ value (column hi r.2)<value (column arg r.2) at h
    rwa [hKeepR _ hArg,hKeepR _ hHi] at h
  have h1 : nextLive D x ⟨0,i,ws⟩ 0=some ⟨1,i,q⟩ := by
    simp [nextLive,D,intervalDriver,Command.effect,q,move]
  have h2 : nextLive D x ⟨1,i,q⟩ 0=some ⟨if r.1 then 5 else 2,i,r.2⟩ := by
    simp [nextLive,D,intervalDriver,Command.effect,r,move]
  have h3 : nextLive D x ⟨2,i,r.2⟩ 0=some ⟨3,i,s⟩ := by
    simp [nextLive,D,intervalDriver,Command.effect,s,move]
  have h4 : nextLive D x ⟨3,i,s⟩ 0=some ⟨if v.1 then 5 else 4,i,v.2⟩ := by
    simp [nextLive,D,intervalDriver,Command.effect,v,move]
  dsimp only
  have emit (pc : Fin 6) (zs : List (Row C)) (cs : List (Fin 1))
      (ha : cs.length≤4) (hExit : Until D x intervalStop ⟨0,i,ws⟩ cs ⟨pc,i,zs⟩)
      (hFlag : (pc==4)=true ↔ value (column lo ws)≤value (column arg ws) ∧ value (column arg ws)≤value (column hi ws))
      (hKeep : ∀ k,k≠scratch → column k zs=column k ws) :
      ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (zs : List (Row C)) (p : Fin (6*Wide.size C)),
        as.length≤4*(4*(C*ws.length)+3) ∧
        FirstExit (drive D) x (nodeExit intervalStop) (driveStart D 0 i (b+1) t) as (some (some (p,i,b+1,u))) ∧
        BoundedTrace (drive D) x (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
        (intervalFlag p=true ↔ value (column lo ws)≤value (column arg ws) ∧ value (column arg ws)≤value (column hi ws)) ∧
        Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
        ∀ k,k≠scratch → column k zs=column k ws := by
    obtain ⟨as,u,hTime,hB,hE,hData,hFrame⟩ := hExit.replay b t hl hRows hr
    let st := drivePC (C:=C) pc ((Wide.codec C).symm (ready (D.cmd pc).src (D.cmd pc).flag))
    have hDone : driveStart D pc i (b+1) u=some (some (st,i,b+1,u)) := rfl
    have hF : intervalFlag st=(pc==4) := by simp [intervalFlag,st,drivePC]
    have hLast : b+C*ws.length<b+1+C*ws.length := by omega
    exact ⟨as,u,zs,st,hTime.trans (Nat.mul_le_mul_right _ ha),hDone ▸ hE,hB,
      by rw [hF]; exact hFlag,hData,hExit.live.width,(hFrame b (.inl le_rfl)).trans hl,
      (hFrame (b+1+C*ws.length) (.inr hLast)).trans hr,hKeep⟩
  cases hBadL : r.1 with
  | true =>
    rw [hBadL,if_pos rfl] at h2
    exact emit 5 r.2 [0,0] (by decide) (.more rfl h1 (.more rfl h2 (.done rfl)))
      (by simp [Nat.not_le_of_gt (hR.mp hBadL)]) hKeepR
  | false =>
    rw [hBadL,if_neg (by decide : false≠true)] at h2
    cases hBadU : v.1 with
    | true =>
      rw [hBadU,if_pos rfl] at h4
      exact emit 5 v.2 [0,0,0,0] (by decide) (.more rfl h1 (.more rfl h2 (.more rfl h3 (.more rfl h4 (.done rfl)))))
        (by simp [Nat.not_le_of_gt (hV.mp hBadU)]) hKeepV
    | false =>
      rw [hBadU,if_neg (by decide : false≠true)] at h4
      have hA : value (column lo ws)≤value (column arg ws) := Nat.le_of_not_gt fun h =>
        Bool.false_ne_true (hBadL.symm.trans (hR.mpr h))
      have hB : value (column arg ws)≤value (column hi ws) := Nat.le_of_not_gt fun h =>
        Bool.false_ne_true (hBadU.symm.trans (hV.mpr h))
      exact emit 4 v.2 [0,0,0,0] (by decide) (.more rfl h1 (.more rfl h2 (.more rfl h3 (.more rfl h4 (.done rfl)))))
        (by simp [hA,hB]) hKeepV

end P13.Diagnostics.Indexed.PhysicalAdapter
