import P13.PhysicalCounting.OracleWalkDeterministic

/-! Connect a strict physical guess to the indexed chosen-vertex
state. Both the arbitrary-choice and every-legal-choice directions
preserve all live counters and the fixed dimensions. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem walk_choose_preserve {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (geom : OracleWalkGeometry L n m b w width) (g p a : WalkV n m b) (f : ℕ)
    (ws zs : List (Row C)) (bank : WalkBank L n m b w width (.choose g p f) ws)
    (hLen : zs.length=ws.length) (hGuess : value (column L.guess zs)=a.val)
    (keep : ∀ j,j≠L.guess → j≠L.rangeScratch → column j zs=column j ws) :
    WalkBank L n m b w width (.move g p a f) zs := by
  have hd : [L.current,L.guess,L.rangeScratch,L.fuel].Nodup := geom.distinct
  have hC : L.current≠L.guess := by intro he; simp [he] at hd
  have hC' : L.current≠L.rangeScratch := by intro he; simp [he] at hd
  have hF : L.fuel≠L.guess := by intro he; simp [he] at hd
  have hF' : L.fuel≠L.rangeScratch := by intro he; simp [he] at hd
  have hk (j : Fin C) (h : j∉L.mutables) : column j zs=column j ws :=
    keep j (fun he => h (by simp [OracleWalkLayout.mutables,he]))
      (fun he => h (by simp [OracleWalkLayout.mutables,he]))
  refine ⟨hLen.trans bank.length,?_,?_,?_,?_,⟨bank.extra,hGuess⟩⟩
  · exact L.fixed_transport n m b w ws zs bank.fixed (fun kv h => hk kv.1 (geom.constantsSafe kv h).2)
  · exact (congrArg value (keep L.current hC hC')).trans bank.current
  · exact (congrArg value (hk L.goal geom.goalStable)).trans bank.goal
  · exact (congrArg value (keep L.fuel hF hF')).trans bank.fuel

theorem walk_selection_distinct {C n m b w width : ℕ} (L : OracleWalkLayout C)
    (geom : OracleWalkGeometry L n m b w width) :
    L.vertexCount≠L.guess ∧ L.vertexCount≠L.rangeScratch ∧ L.guess≠L.rangeScratch := by
  have hn := (geom.constantsSafe (L.vertexCount,vertexWidth n m b)
    (by simp [OracleWalkLayout.constants])).2
  refine ⟨fun he => hn (by simp [OracleWalkLayout.mutables,he]),
    fun he => hn (by simp [OracleWalkLayout.mutables,he]),?_⟩
  have hd : [L.current,L.guess,L.rangeScratch,L.fuel].Nodup := geom.distinct
  intro he; simp [he] at hd

theorem walk_choose_call_sound_framed_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool)
    (g p : WalkV n m b) (f : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.choose g p f) ws)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (r : Result 4 L.control N) (cost : ℕ)
    (hCall : Call (oracleWalkDriver L) x (origin+1+C*width) 1
      (oracleWalkAt L 1 origin t) r cost) :
    r=.reject ∨ ∃ a : WalkV n m b,
      walkStepRelOn (w:=w) (width:=width) L origin (oracleWalkCode d (.choose g p f) a) r ∧
      (match r with
      | .regular _ cfg => ∃ t' zs, bankTape cfg=some t' ∧ Rows t' (origin+1) zs ∧
          zs.length=width ∧ WalkKeeps L ws zs
      | _ => True) := by
  obtain ⟨v,trace,c,hE,hB,hR⟩ := walk_call_unpack L _ 1 origin t r cost hCall
  obtain ⟨hsg,hst,hgt⟩ := walk_selection_distinct L geom
  have hN := bank.fixed (L.vertexCount,vertexWidth n m b) (by simp [OracleWalkLayout.constants])
  have hRight : t (origin+1+C*ws.length)=marker := by rwa [bank.length]
  have ha := selection_report_sound L.vertexCount L.guess L.rangeScratch x origin
    t ws hst hsg hgt hl hw hRight hE hB
  rcases ha with ⟨u,hv,hFlag⟩ | ⟨a,u,zs,hv,hFlag,hRows,hLen,hValue,hFrame,hTape⟩
  · rw [hv,select_return_aligned,walk_resume_report L 1 _ 0 _ _ hFlag] at hR
    exact .inl hR.symm
  · rw [hv,select_return_aligned,walk_resume_report L 1 _ 1 _ _ hFlag] at hR
    let a' : WalkV n m b := a.cast hN
    have hBank := walk_choose_preserve L geom g p a' f ws zs bank hLen hValue hFrame
    subst r
    refine .inr ⟨a',?_,?_⟩
    swap
    · refine ⟨u,zs,rfl,hRows,hLen.trans bank.length,?_⟩
      intro j _ hSafe
      exact hFrame j (fun he => hSafe (by simp [OracleWalkLayout.mutables,he]))
        (fun he => hSafe (by simp [OracleWalkLayout.mutables,he]))
    change oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin (.move g p a' f) 2 (oracleWalkAt L 2 origin u)
    refine ⟨u,zs,rfl,rfl,hBank,(hTape _ (.inl le_rfl)).trans hl,hRows,?_⟩
    rw [←bank.length]
    exact (hTape _ (.inr (by omega))).trans hRight

theorem walk_choose_call_sound_framed {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (f : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.choose g p f) ws)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (r : Result 4 L.control (n*(m*w))) (cost : ℕ)
    (hCall : Call (oracleWalkDriver L) (raw geom.stateFits d) (origin+1+C*width) 1
      (oracleWalkAt L 1 origin t) r cost) :
    r=.reject ∨ ∃ a : WalkV n m b,
      walkStepRel (width:=width) L origin (oracleWalkCode d (.choose g p f) a) r ∧
      (match r with
      | .regular _ cfg => ∃ t' zs, bankTape cfg=some t' ∧ Rows t' (origin+1) zs ∧
          zs.length=width ∧ WalkKeeps L ws zs
      | _ => True) := by
  rcases walk_choose_call_sound_framed_on L origin geom d (raw geom.stateFits d) g p f t ws bank hl hw hr r cost hCall with he | ⟨a,ha,hFrame⟩
  · exact .inl he
  · exact .inr ⟨a,ha,by cases r <;> exact hFrame⟩

theorem walk_choose_call_sound_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool)
    (g p : WalkV n m b) (f : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.choose g p f) ws)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (r : Result 4 L.control N) (cost : ℕ)
    (hCall : Call (oracleWalkDriver L) x (origin+1+C*width) 1
      (oracleWalkAt L 1 origin t) r cost) :
    r=.reject ∨ ∃ a : WalkV n m b,
      walkStepRelOn (w:=w) (width:=width) L origin (oracleWalkCode d (.choose g p f) a) r := by
  rcases walk_choose_call_sound_framed_on L origin geom d x g p f t ws bank hl hw hr r cost hCall with h|⟨a,h,_⟩
  · exact .inl h
  · exact .inr ⟨a,h⟩

theorem walk_choose_call_sound {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (f : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.choose g p f) ws)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (r : Result 4 L.control (n*(m*w))) (cost : ℕ)
    (hCall : Call (oracleWalkDriver L) (raw geom.stateFits d) (origin+1+C*width) 1
      (oracleWalkAt L 1 origin t) r cost) :
    r=.reject ∨ ∃ a : WalkV n m b,
      walkStepRel (width:=width) L origin (oracleWalkCode d (.choose g p f) a) r :=
  walk_choose_call_sound_on L origin geom d (raw geom.stateFits d) g p f t ws bank hl hw hr r cost hCall

theorem walk_choose_call_complete_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (x : Fin N→Bool)
    (g p a : WalkV n m b) (f : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.choose g p f) ws)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    ∃ u cost, Call (oracleWalkDriver L) x (origin+1+C*width) 1
        (oracleWalkAt L 1 origin t) (.regular 2 (oracleWalkAt L 2 origin u)) cost ∧
      cost≤walkSiteDebit (w:=w) L width (.choose g p f) ∧
      oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin (.move g p a f) 2 (oracleWalkAt L 2 origin u) := by
  obtain ⟨hsg,hst,hgt⟩ := walk_selection_distinct L geom
  have hN := bank.fixed (L.vertexCount,vertexWidth n m b) (by simp [OracleWalkLayout.constants])
  have hRight : t (origin+1+C*ws.length)=marker := by rwa [bank.length]
  let a' : Fin (value (column L.vertexCount ws)) := a.cast hN.symm
  obtain ⟨u,zs,hRep,hRows,hLen,hValue,hFrame,hTape⟩ :=
    selection_report_complete L.vertexCount L.guess L.rangeScratch x origin t ws
      hst hsg hgt hl hw hRight (by rw [bank.length]) a'
  have hBank := walk_choose_preserve L geom g p a f ws zs bank hLen hValue hFrame
  rw [bank.length] at hRep
  obtain ⟨cost,hCost,hCall⟩ := report_makes_call L 1 x _ origin t 1 _ u _ hRep
  refine ⟨u,cost,hCall,hCost,⟨u,zs,rfl,rfl,hBank,(hTape _ (.inl le_rfl)).trans hl,hRows,?_⟩⟩
  rw [←bank.length]
  exact (hTape _ (.inr (by omega))).trans hRight

theorem walk_choose_call_complete {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p a : WalkV n m b) (f : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.choose g p f) ws)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    ∃ u cost, Call (oracleWalkDriver L) (raw geom.stateFits d) (origin+1+C*width) 1
        (oracleWalkAt L 1 origin t) (.regular 2 (oracleWalkAt L 2 origin u)) cost ∧
      cost≤walkSiteDebit (w:=w) L width (.choose g p f) ∧
      oracleWalkState (w:=w) (width:=width) L origin (.move g p a f) 2 (oracleWalkAt L 2 origin u) :=
  walk_choose_call_complete_on L origin geom (raw geom.stateFits d) g p a f t ws bank hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
