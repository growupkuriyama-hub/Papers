import P11.TwoTrackFinalTarget

/-! Full complement decision for the explicit input graph from a
prepared bank. Iteration produces the exact layer count; the actual
input target is reloaded and tested for absence using that count. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

abbrev targetCheckSize := 4*Wide.size slots+(4*ctl .target+1)
def targetCheck : Source targetCheckSize 2 :=
  link roundPrep (returning .target false) roundPrepExit (fun _ => (returning .target false).initial)
def targetCheckExit : Fin targetCheckSize → Bool := finalExit AcceptReturn.exit
def targetCheckStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config targetCheckSize n :=
  mapConfig leftPC (roundPrepStart i b t)

private theorem target_resume {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin (4*Wide.size slots)) => (returning .target false).initial)
      (roundPrepDone i b t)=returningStart .target false 0 i b t := rfl

private theorem target_check_iff {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hq : value (column querySlot B.rows)=z.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    (∃ (w : List (Fin 2)) (p : Config targetCheckSize (Wide.graphSize s z)),
      FirstExit targetCheck inp targetCheckExit (targetCheckStart i b B.tape) w p ∧
      BoundedTrace targetCheck inp (2*(b+1+C*W)+1) (targetCheckStart i b B.tape) w) ↔
    ¬ Walk (Wide.graphDelta A) z d source := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  have hfields (D : Bank N b W) (h : Protected B D) :
      value (column sourceSlot D.rows)=source.val ∧ value (column depthSlot D.rows)=d ∧
      value (column querySlot D.rows)=z.val ∧
      value (column priorSlot D.rows)=(layer (Wide.graphDelta A) source d).card :=
    ⟨(congrArg value (h _ (by decide) (by decide) (by decide) ⟨0,rfl⟩)).trans hs,
      (congrArg value (h _ (by decide) (by decide) (by decide) ⟨1,rfl⟩)).trans hd,
      (congrArg value (h _ (by decide) (by decide) (by decide) ⟨5,rfl⟩)).trans hq,
      (congrArg value (h _ (by decide) (by decide) (by decide) ⟨7,rfl⟩)).trans hp⟩
  constructor
  · rintro ⟨w,p,h,ht⟩
    obtain ⟨u,v,a,_,w',_,rfl,he,_,hr,hb⟩ :=
      h.sequential_inverse roundPrep (returning .target false) roundPrepExit AcceptReturn.exit
        (fun _ => (returning .target false).initial) inp _ _ _ ht
    obtain ⟨D,rfl,hm,hc,hf,hp'⟩ := round_prepare_first_return inp i B he
    rw [target_resume] at hr hb
    obtain ⟨hDs,hDd,hDq,hDp⟩ := hfields D hp'
    exact (prepared_return_target_absent_iff A s z source z d i D hcap hW hDs hDd hDq hDp hm hc hf).mp
      ⟨w',v,hr,hb⟩
  · intro h
    obtain ⟨w,D,_,hf,hb,hm,hc,hflag,hprot⟩ := round_prepare_replay inp i B
    obtain ⟨hDs,hDd,hDq,hDp⟩ := hfields D hprot
    obtain ⟨v,p,hr,ht⟩ :=
      (prepared_return_target_absent_iff A s z source z d i D hcap hW hDs hDd hDq hDp hm hc hflag).mpr h
    have he := target_resume i b D.tape
    obtain ⟨hr',hb'⟩ := hf.sequential roundPrep (returning .target false) roundPrepExit AcceptReturn.exit
      (fun _ => (returning .target false).initial) inp 0 (he.symm ▸ hr) (hb.mono (by omega)) (he.symm ▸ ht)
    exact ⟨w++0::v,_,hr',hb'⟩

abbrev readCheckSize := finalTargetSize+targetCheckSize
def readCheck : Source readCheckSize 2 :=
  link finalTarget targetCheck finalTargetExit (fun _ => targetCheck.initial)
def readCheckExit : Fin readCheckSize → Bool := finalExit targetCheckExit
def readCheckStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config readCheckSize n :=
  mapConfig leftPC (finalTargetStart i b t)

private theorem test_after_input {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin finalTargetSize) => targetCheck.initial) (finalTargetDone i b t)=
      targetCheckStart i b t := rfl

private theorem read_check_iff {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    (∃ (w : List (Fin 2)) (p : Config readCheckSize (Wide.graphSize s z)),
      FirstExit readCheck inp readCheckExit (readCheckStart i b B.tape) w p ∧
      BoundedTrace readCheck inp (2*(b+1+C*W)+1) (readCheckStart i b B.tape) w) ↔
    ¬ Walk (Wide.graphDelta A) z d source := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let j := Wide.graphDataStart s z
  have hfields (D : Bank N b W) (h : ∀ p, p≠querySlot → column p D.rows=column p B.rows) :
      value (column sourceSlot D.rows)=source.val ∧ value (column depthSlot D.rows)=d ∧
      value (column priorSlot D.rows)=(layer (Wide.graphDelta A) source d).card :=
    ⟨(congrArg value (h sourceSlot (by decide))).trans hs,
      (congrArg value (h depthSlot (by decide))).trans hd,
      (congrArg value (h priorSlot (by decide))).trans hp⟩
  constructor
  · rintro ⟨w,p,h,ht⟩
    obtain ⟨u,v,a,_,w',_,rfl,he,_,hr,hb⟩ :=
      h.sequential_inverse finalTarget targetCheck finalTargetExit targetCheckExit
        (fun _ => targetCheck.initial) inp _ _ _ ht
    obtain ⟨D,rfl,hq,hf⟩ := final_target_first_return (Wide.graphArc A) s z i B hcap he
    rw [test_after_input] at hr hb
    obtain ⟨hDs,hDd,hDp⟩ := hfields D hf
    exact (target_check_iff A s z source d j D hcap hW hDs hDd hq hDp).mp ⟨w',v,hr,hb⟩
  · intro h
    obtain ⟨w,D,hf,hb,hq,hcols⟩ := final_target_replay (Wide.graphArc A) s z i B hcap
    obtain ⟨hDs,hDd,hDp⟩ := hfields D hcols
    obtain ⟨v,p,hr,ht⟩ := (target_check_iff A s z source d j D hcap hW hDs hDd hq hDp).mpr h
    have he := test_after_input j b D.tape
    obtain ⟨hr',hb'⟩ := hf.sequential finalTarget targetCheck finalTargetExit targetCheckExit
      (fun _ => targetCheck.initial) inp 0 (he.symm ▸ hr) (hb.mono (by omega)) (he.symm ▸ ht)
    exact ⟨w++0::v,_,hr',hb'⟩

abbrev preparedComplementSize := (2*LayerLoop.size+1)+readCheckSize
def preparedComplement : Source preparedComplementSize 2 :=
  link LayerLoop.returning readCheck AcceptReturn.exit (fun _ => readCheck.initial)
def preparedComplementExit : Fin preparedComplementSize → Bool := finalExit readCheckExit
def preparedComplementStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config preparedComplementSize n :=
  mapConfig leftPC (LayerLoop.loopStart i b t)

private theorem read_after_loop {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin (2*LayerLoop.size+1)) => readCheck.initial) (LayerLoop.loopDone i b t)=
      readCheckStart i b t := rfl

private theorem walk_final_iff_reach {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N) :
    Walk (Wide.graphDelta A) z (N-1) s ↔ Relation.ReflTransGen (fun p q => A p q=true) s z := by
  rw [←Wide.graphDelta_reach_iff,walk_spec,reach_iff_short,Fintype.card_fin]
  have hN := s.isLt
  exact ⟨fun ⟨w,he,hl⟩ => ⟨w,he,by omega⟩,fun ⟨w,he,hl⟩ => ⟨w,he,by omega⟩⟩

private theorem first_layer_count {N : ℕ} (A : Fin N → Fin N → Bool) (s : Fin N) :
    (layer (Wide.graphDelta A) s 0).card=1 := by
  have h : layer (Wide.graphDelta A) s 0 = {s} := by
    ext q
    rw [mem_layer,Finset.mem_singleton]
    constructor
    · intro he
      obtain ⟨w,hw,hl⟩ := (walk_spec _ _ _ _).mp he
      have hr : w=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      subst w
      exact hw.symm
    · rintro rfl
      exact .stop _
  rw [h,Finset.card_singleton]

/-- Genuine physical complement on the explicit graph, from a
prepared zero-depth bank with previous count one. The test reloads
the actual target from the read-only input. -/
theorem prepared_complement_iff {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=s.val) (hd : value (column depthSlot B.rows)=0)
    (hp : value (column priorSlot B.rows)=1) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    (∃ (w : List (Fin 2)) (p : Config preparedComplementSize (Wide.graphSize s z)),
      FirstExit preparedComplement inp preparedComplementExit (preparedComplementStart i b B.tape) w p ∧
      BoundedTrace preparedComplement inp (2*(b+1+C*W)+1) (preparedComplementStart i b B.tape) w) ↔
    ¬ Relation.ReflTransGen (fun p q => A p q=true) s z := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  have hp' : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) s 0).card :=
    hp.trans (first_layer_count A s).symm
  rw [←walk_final_iff_reach]
  constructor
  · rintro ⟨w,p,h,ht⟩
    obtain ⟨x,y,a,_,v,_,rfl,h₁,hb,h₂,hs₂⟩ :=
      h.sequential_inverse LayerLoop.returning readCheck AcceptReturn.exit readCheckExit
        (fun _ => readCheck.initial) inp _ _ _ ht
    obtain ⟨j,D,rfl,hDs,hDd,hDp⟩ := LayerLoop.loop_sound A s z s 0 i B hcap hW (Nat.zero_le _) hs hd hp' h₁ hb
    rw [read_after_loop] at h₂ hs₂
    exact (read_check_iff A s z s (N-1) j D hcap hW hDs hDd hDp).mp ⟨v,y,h₂,hs₂⟩
  · intro h
    obtain ⟨w,p,h₁,hb⟩ := LayerLoop.loop_complete A s z s 0 i B hcap hW (Nat.zero_le _) hs hd hp'
    obtain ⟨j,D,rfl,hDs,hDd,hDp⟩ := LayerLoop.loop_sound A s z s 0 i B hcap hW (Nat.zero_le _) hs hd hp' h₁ hb
    obtain ⟨v,y,h₂,ht⟩ := (read_check_iff A s z s (N-1) j D hcap hW hDs hDd hDp).mpr h
    have he := read_after_loop j b D.tape
    obtain ⟨hr,htrace⟩ := h₁.sequential LayerLoop.returning readCheck AcceptReturn.exit readCheckExit
      (fun _ => readCheck.initial) inp 0 (he.symm ▸ h₂) hb (he.symm ▸ ht)
    exact ⟨w++0::v,_,hr,htrace⟩

/-- A genuine first return, rather than an internal raw acceptance,
is the only path to the accept instruction of the linked recognizer. -/
def acceptAtReturn {q c : ℕ} (P : Source q c) (e : Fin q → Bool) : Source (q+1) c :=
  link (returnOnly P) { initial := 0, action := fun _ _ _ _ => .accept } e (fun _ => 0)

theorem compiled_accept_at_return {q c n k : ℕ} (P : Source q (c+1)) (e : Fin q → Bool)
    (inp : Fin n → Bool) (p : Config q n) (hn : p≠none) :
    (∃ w, Within (compile (acceptAtReturn P e)) inp (2*k+1) (encode (mapConfig leftPC p)) w ∧
      read (unboundedStep (compile (acceptAtReturn P e)) inp) (encode (mapConfig leftPC p)) w=none) ↔
    ∃ w y, FirstExit P inp e p w y ∧ BoundedTrace P inp k p w := by
  let halt : Source 1 (c+1) := { initial := 0, action := fun _ _ _ _ => .accept }
  change (∃ w, Within (compile (link (returnOnly P) halt e (fun _ => 0))) inp
      (2*k+1) (encode (mapConfig leftPC p)) w ∧
      read (unboundedStep (compile (link (returnOnly P) halt e (fun _ => 0))) inp)
        (encode (mapConfig leftPC p)) w=none) ↔ _
  rw [bounded_compile_from_iff,link_virtual_bounded_accepts_cases]
  constructor
  · rintro (⟨w,h,_⟩ | ⟨y,w,_,v,h,hs,_,_⟩)
    · exact (noAccept_read (returnOnly P) (return_only_no_accept P) inp p w hn h.replay).elim
    · have h' := (return_only_first_exit_iff P inp e _ _ _).mp ⟨h,hs⟩
      exact ⟨w,y,h'.1,h'.2⟩
  · rintro ⟨w,y,h,hs⟩
    have h' := (return_only_first_exit_iff P inp e _ _ _).mpr ⟨h,hs⟩
    have hh : head (resumeConfig (fun (_ : Fin q) => (0 : Fin 1)) y)≤k := by
      rw [resumeConfig,head_mapConfig,←h'.1.before.replay]
      exact CommandLoop.last_head h'.2
    have hstep : step halt inp (resumeConfig (fun (_ : Fin q) => (0 : Fin 1)) y) 0=none := by
      have hx := h.at_end
      rcases y with (_ | (_ | ⟨u,i,j,t⟩)) <;> simp [atExit] at hx
      rfl
    refine .inr ⟨y,w,0,[0],h'.1,h'.2,.cons hh ?_,hstep⟩
    rw [hstep]
    exact .nil (Nat.zero_le _)

def preparedComplementProgram : Source (preparedComplementSize+1) 2 :=
  acceptAtReturn preparedComplement preparedComplementExit

/-- The end-to-end compiled binary complement recognizer on the
explicit graph, with the initial census bank supplied by its caller. -/
theorem compiled_prepared_complement_iff {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=s.val) (hd : value (column depthSlot B.rows)=0)
    (hp : value (column priorSlot B.rows)=1) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    let M := compile preparedComplementProgram
    let start := encode (mapConfig leftPC (preparedComplementStart i b B.tape))
    (∃ w, Within M inp (2*(2*(b+1+C*W)+1)+1) start w ∧
      read (unboundedStep M inp) start w=none) ↔
    ¬ Relation.ReflTransGen (fun p q => A p q=true) s z :=
  (compiled_accept_at_return (k:=2*(b+1+C*W)+1) preparedComplement preparedComplementExit
      (Wide.graphInput (Wide.graphArc A) s z) (preparedComplementStart i b B.tape) (by simp
        [preparedComplementStart,LayerLoop.loopStart,LayerLoop.start,mapConfig])).trans
    (prepared_complement_iff A s z i B hcap hW hs hd hp)

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
