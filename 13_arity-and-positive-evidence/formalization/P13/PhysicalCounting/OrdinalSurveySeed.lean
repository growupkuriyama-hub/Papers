import P13.PhysicalCounting.OrdinalSurveyControl

/-! Prepare the three live registers of a selected walk, without
changing the outer ordinal or count. The three actual copy blocks
have explicit first-exit certificates. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph.Stream.Config
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

structure OrdinalSurveyGeometry {C : ℕ} (L : OrdinalSurveyLayout C) (n m b w width : ℕ) : Prop where
  walk : OracleWalkGeometry L.walk n m b w width
  callerDistinct : L.caller.Nodup
  callerSafe : ∀ k∈L.caller,OutsideEdgeWork L.walk.edge k ∧ k∉L.walk.mutables ∧ k≠L.walk.goal
  goalNotConstant : ∀ kv∈L.walk.constants n m b w,kv.1≠L.walk.goal
  capacity : vertexWidth n m b<2^width

def seedCopies {C : ℕ} (L : OrdinalSurveyLayout C) (ws : List (Row C)) :
    List (Row C) × List (Row C) × List (Row C) :=
  let v₁ := (evaluate .copy L.source L.walk.current false ws).2
  let v₂ := (evaluate .copy L.remaining L.walk.goal false v₁).2
  let v₃ := (evaluate .copy L.depth L.walk.fuel false v₂).2
  (v₁,v₂,v₃)

theorem seed_copies_bank {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (geom : OrdinalSurveyGeometry L n m b w width)
    (ws : List (Row C)) (g p : WalkV n m b) (fuel : ℕ) (hLen : ws.length=width)
    (hFixed : L.walk.fixedBank n m b w ws) (hSrc : value (column L.source ws)=p.val)
    (hGoal : value (column L.remaining ws)=g.val) (hFuel : value (column L.depth ws)=fuel) :
    let out := (seedCopies L ws).2.2
    WalkBank L.walk n m b w width (.count g p fuel) out ∧
      ∀ k∈L.caller,column k out=column k ws := by
  let a := L.walk.current
  let d := L.walk.goal
  let f := L.walk.fuel
  let v₁ := (evaluate .copy L.source a false ws).2
  let v₂ := (evaluate .copy L.remaining d false v₁).2
  let v₃ := (evaluate .copy L.depth f false v₂).2
  have h₁ (k : Fin C) (h : k≠a) : column k v₁=column k ws := other_column .copy _ _ k false _ h
  have h₂ (k : Fin C) (h : k≠d) : column k v₂=column k v₁ := other_column .copy _ _ k false _ h
  have h₃ (k : Fin C) (h : k≠f) : column k v₃=column k v₂ := other_column .copy _ _ k false _ h
  have stays (k : Fin C) (ha : k≠a) (hd : k≠d) (hf : k≠f) : column k v₃=column k ws :=
    (h₃ k hf).trans ((h₂ k hd).trans (h₁ k ha))
  have hAd : a≠d := by
    intro he; change L.walk.current=L.walk.goal at he; exact geom.walk.goalStable (by simp [OracleWalkLayout.mutables,←he])
  have hDf : d≠f := by
    intro he; change L.walk.goal=L.walk.fuel at he; exact geom.walk.goalStable (by simp [OracleWalkLayout.mutables,he])
  have hAf : a≠f := by
    have hh := (List.nodup_cons.mp geom.walk.distinct).1
    exact fun he => hh (by simp [←he,a,f])
  have hCaller (k : Fin C) (hk : k∈L.caller) : k≠a ∧ k≠d ∧ k≠f := by
    have h := geom.callerSafe k hk
    exact ⟨fun he => h.2.1 (by simp [OracleWalkLayout.mutables,he,a]),h.2.2,
      fun he => h.2.1 (by simp [OracleWalkLayout.mutables,he,f])⟩
  change WalkBank L.walk n m b w width (.count g p fuel) v₃ ∧ _
  refine ⟨⟨?_,?_,?_,?_,?_,trivial⟩,fun k hk => ?_⟩
  · change v₃.length=width
    simp only [v₃,v₂,v₁,eval_length,hLen]
  · apply L.walk.fixed_transport n m b w ws v₃ hFixed
    intro kv hk
    have hs := (geom.walk.constantsSafe kv hk).2
    exact stays kv.1 (fun he => hs (by simp [OracleWalkLayout.mutables,he,a]))
      (geom.goalNotConstant kv hk) (fun he => hs (by simp [OracleWalkLayout.mutables,he,f]))
  · change value (column a v₃)=p.val
    rw [h₃ _ hAf,h₂ _ hAd,copy_destination]
    exact hSrc
  · change value (column d v₃)=g.val
    have hs := hCaller L.remaining (by simp [OrdinalSurveyLayout.caller])
    rw [h₃ _ hDf,copy_destination,h₁ _ hs.1]
    exact hGoal
  · change value (column f v₃)=fuel
    have hs := hCaller L.depth (by simp [OrdinalSurveyLayout.caller])
    rw [copy_destination,h₂ _ hs.2.1,h₁ _ hs.1]
    exact hFuel
  · obtain ⟨ha,hd,hf⟩ := hCaller k hk
    exact stays k ha hd hf

theorem survey_seed_reports {C n : ℕ} (L : OrdinalSurveyLayout C) (x : Fin n→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let K := 4*(C*ws.length)+3
    let out := seedCopies L ws
    ∃ (t₁ t₂ t₃ : ℕ→Symbol) (f₁ f₂ f₃ : Fin 2),
      Block.Report (L.block 2) x (b+1+C*ws.length) b t f₁ b t₁ K ∧
      Block.Report (L.block 3) x (b+1+C*ws.length) b t₁ f₂ b t₂ K ∧
      Block.Report (L.block 4) x (b+1+C*ws.length) b t₂ f₃ b t₃ K ∧
      Rows t₃ (b+1) out.2.2 ∧ t₃ b=marker ∧ t₃ (b+1+C*ws.length)=marker := by
  let A : Wide.Command C := ⟨.copy,L.source,L.walk.current,false⟩
  let B : Wide.Command C := ⟨.copy,L.remaining,L.walk.goal,false⟩
  let D : Wide.Command C := ⟨.copy,L.depth,L.walk.fuel,false⟩
  obtain ⟨t₁,hA,hRows₁,hL₁,hR₁⟩ := arithmetic_bank_report A x b t ws hl hw hr
  have hN₁ := eval_length A.mode A.src A.dst A.flag ws
  obtain ⟨t₂,hB,hRows₂,hL₂,hR₂⟩ := arithmetic_bank_report B x b t₁
    (evaluate A.mode A.src A.dst A.flag ws).2 hL₁ hRows₁ (by rw [hN₁]; exact hR₁)
  have hN₂ := (eval_length B.mode B.src B.dst B.flag (evaluate A.mode A.src A.dst A.flag ws).2).trans hN₁
  obtain ⟨t₃,hD,hRows₃,hL₃,hR₃⟩ := arithmetic_bank_report D x b t₂
    (evaluate B.mode B.src B.dst B.flag (evaluate A.mode A.src A.dst A.flag ws).2).2
    hL₂ hRows₂ (by simpa only [hN₂,hN₁] using hR₂)
  rw [hN₁] at hB
  rw [hN₂] at hD hR₃
  exact ⟨t₁,t₂,t₃,_,_,_,hA,hB,hD,hRows₃,hL₃,hR₃⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
