import P11.TwoTrackWalkPhases

/-! The physical countdown machine simulates exactly a finite indexed
walk from a prepared graph bank. There are two quantified directions:
all accepting physical traces, and a physical witness for every
indexed walk. No padding with fictitious edges is used: the input
word explicitly encodes the diagonal along with the original edges. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open CommandLoop
open Counter (marker value)
open Wide (Row Rows column)

theorem compare_site_exact {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) :
    SiteAccepts inp k 2 i b t ↔ value (column rowSlot ws)=value (column target ws) := by
  obtain ⟨u,_,_,he⟩ := arith_site_iff inp 2 compareTarget cmpBlock i b t ws hl hw hm hk
  rw [he]
  constructor
  · rintro ⟨a,h⟩
    exact (compare_target_iff ws).mp ((cmp_handoff inp i b u _ a).mp h)
  · intro h
    exact ⟨0,(cmp_handoff inp i b u _ 0).mpr ((compare_target_iff ws).mpr h)⟩

theorem decrement_site_exact {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) :
    ∃ u, Rows u (b+1) (decrement.effect ws).2 ∧ (∀ c, c≤b ∨ b+C*ws.length<c → u c=t c) ∧
      (SiteAccepts inp k 0 i b t ↔ SiteAccepts inp k (if (decrement.effect ws).1 then 2 else 1) i b u) := by
  obtain ⟨u,hu,hf,he⟩ := arith_site_iff inp 0 decrement decBlock i b t ws hl hw hm hk
  refine ⟨u,hu,hf,he.trans ?_⟩
  constructor
  · rintro ⟨a,h⟩
    exact (dec_handoff inp i b u _ a).mp h
  · intro h
    exact ⟨0,(dec_handoff inp i b u _ 0).mpr h⟩

private theorem after_decrement_width (ws : List (Row C)) :
    (decrement.effect ws).2.length=ws.length := Wide.eval_length ..

private theorem exact_zero {N : ℕ} (A : Fin N → Fin N → Bool) (row goal : Fin N) :
    ExactWalk A goal 0 row ↔ row=goal := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .done

/-- The budget and the target are read from live work registers. They
are not part of the machine's finite control. -/
theorem countdown_exact_walk_within {N : ℕ} (A : Fin N → Fin N → Bool) (s t goal : Fin N) (b bound : ℕ)
    (remaining : ℕ) (row : Fin N) (i : Fin (Wide.graphSize s t+2))
    (tape : ℕ → Symbol) (ws : List (Row C))
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤bound) (hcap : Wide.graphSize s t<2^ws.length)
    (hz : value (column zero ws)=0) (hN : value (column dim ws)=N)
    (hrow : value (column rowSlot ws)=row.val) (hgoal : value (column target ws)=goal.val)
    (hfuel : value (column fuel ws)=remaining) :
    SiteAccepts (Wide.graphInput (Wide.graphArc A) s t) bound 0 i b tape ↔ ExactWalk A goal remaining row := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  induction remaining generalizing row i tape ws with
  | zero =>
    obtain ⟨u,hrows,hframe,he⟩ := decrement_site_exact inp i b tape ws hl hw hm hk
    have hf := (decrement_zero_iff ws hz).mpr hfuel
    simp only [hf,if_pos rfl] at he
    let vs := (decrement.effect ws).2
    have hl' := (hframe b (.inl le_rfl)).trans hl
    have hwidth : vs.length=ws.length := after_decrement_width ws
    have hright : u (b+1+C*vs.length)=marker := by rw [hwidth,hframe _ (.inr (by omega)),hm]
    have hh := compare_site_exact (k:=bound) inp i b u vs hl' hrows hright (by rwa [hwidth])
    rw [decrement_frame ws rowSlot (by decide),decrement_frame ws target (by decide),hrow,hgoal] at hh
    exact he.trans (hh.trans ((Fin.val_inj).trans (exact_zero A row goal).symm))
  | succ m ih =>
    obtain ⟨u,hrows,hframe,he⟩ := decrement_site_exact inp i b tape ws hl hw hm hk
    have hf : (decrement.effect ws).1=false := by
      cases h : (decrement.effect ws).1
      · rfl
      · have ho := (decrement_zero_iff ws hz).mp h
        omega
    simp only [hf,Bool.false_eq_true,if_false] at he
    let vs := (decrement.effect ws).2
    have hl' := (hframe b (.inl le_rfl)).trans hl
    have hwidth : vs.length=ws.length := after_decrement_width ws
    have hright : u (b+1+C*vs.length)=marker := by rw [hwidth,hframe _ (.inr (by omega)),hm]
    have hcap' : Wide.graphSize s t<2^vs.length := by rwa [hwidth]
    have hb' : b+1+C*vs.length≤bound := by rwa [hwidth]
    have hz' : value (column zero vs)=0 :=
      (congrArg value (decrement_frame ws zero (by decide))).trans hz
    have hN' : value (column dim vs)=N :=
      (congrArg value (decrement_frame ws dim (by decide))).trans hN
    have hr' : value (column rowSlot vs)=row.val :=
      (congrArg value (decrement_frame ws rowSlot (by decide))).trans hrow
    have hg' : value (column target vs)=goal.val :=
      (congrArg value (decrement_frame ws target (by decide))).trans hgoal
    have hf' : value (column fuel vs)=m := by
      have h := decrement_value ws hz hf
      change value (column fuel vs)+1=value (column fuel ws) at h
      omega
    have recur (j : Fin N) (v : ℕ → Symbol) (rv : List (Row C))
        (hrows' : Rows v (b+1) rv) (hlength : rv.length=vs.length)
        (hn : value (column rowSlot rv)=j.val)
        (hkeep : ∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p rv=column p vs)
        (houtside : ∀ p, p≤b ∨ b+C*vs.length<p → v p=u p) :
        SiteAccepts inp bound 0 (Wide.graphDataAt s t row j) b v ↔ ExactWalk A goal m j := by
      apply ih j _ v rv (by rw [houtside _ (.inl le_rfl)]; exact hl') hrows'
      · rw [hlength,houtside _ (.inr (by omega))]; exact hright
      · rwa [hlength]
      · rwa [hlength]
      · rw [hkeep zero (by decide) (by decide) (by decide) (by decide),hz']
      · rw [hkeep dim (by decide) (by decide) (by decide) (by decide),hN']
      · exact hn
      · rw [hkeep target (by decide) (by decide) (by decide) (by decide),hg']
      · rw [hkeep fuel (by decide) (by decide) (by decide) (by decide),hf']
    apply he.trans
    rw [adv_site_iff]
    constructor
    · rintro ⟨y,w,a,h,hs,hresume⟩
      obtain ⟨j,v,rv,f,hbit,rfl,hrows',hlen,hn,hkeep,houtside⟩ :=
        advance_exact_within (Wide.graphArc A) s t row i b u vs hz' hr' hN' hcap' hl' hrows hright hb' h hs
      have hwalk := (recur j v rv hrows' hlen hn hkeep houtside).mp
        ((adv_handoff inp (Wide.graphDataAt s t row j) b v f a).mp hresume)
      exact .step ((Wide.graphArc_iff A row j).mp hbit) hwalk
    · intro h
      cases h with
      | @step _ _ j harc hwalk =>
        obtain ⟨v,rv,w,f,h,hs,hrows',hlen,hn,hkeep,houtside⟩ :=
          advance_from_arc (Wide.graphArc A) s t row j i b u vs hz' hr' hN' hcap' hl' hrows hright
            ((Wide.graphArc_iff A row j).mpr harc)
        exact ⟨_,w,0,h,hs.mono hb',(adv_handoff inp (Wide.graphDataAt s t row j) b v f 0).mpr
          ((recur j v rv hrows' hlen hn hkeep houtside).mpr hwalk)⟩

theorem countdown_exact_walk {N : ℕ} (A : Fin N → Fin N → Bool) (s t goal : Fin N) (b bound : ℕ)
    (remaining : ℕ) (row : Fin N) (i : Fin (Wide.graphSize s t+2))
    (tape : ℕ → Symbol) (ws : List (Row C))
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length=bound) (hcap : Wide.graphSize s t<2^ws.length)
    (hz : value (column zero ws)=0) (hN : value (column dim ws)=N)
    (hrow : value (column rowSlot ws)=row.val) (hgoal : value (column target ws)=goal.val)
    (hfuel : value (column fuel ws)=remaining) :
    SiteAccepts (Wide.graphInput (Wide.graphArc A) s t) bound 0 i b tape ↔ ExactWalk A goal remaining row :=
  countdown_exact_walk_within A s t goal b bound remaining row i tape ws hl hw hm hk.le hcap hz hN
    hrow hgoal hfuel

/-- Complete acceptance equivalence for the actual fixed binary
controller and a prepared explicit graph bank. This is not the
survey or the inductive-counting verifier. -/
theorem compiled_walk_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s t row goal : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b remaining : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hcap : Wide.graphSize s t<2^ws.length) (hz : value (column zero ws)=0)
    (hN : value (column dim ws)=N) (hrow : value (column rowSlot ws)=row.val)
    (hgoal : value (column target ws)=goal.val) (hfuel : value (column fuel ws)=remaining) :
    let inp := Wide.graphInput (Wide.graphArc A) s t
    let M := compile (program walkDriver)
    let start := encode (mapConfig (pc (0 : Fin 3)) (walkStart i b tape))
    (∃ w, Within M inp (2*(b+1+C*ws.length)+1) start w ∧ read (unboundedStep M inp) start w=none) ↔
      Walk (Wide.graphDelta A) goal remaining row := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  exact (compiled_driver_iff (k:=b+1+C*ws.length) walkDriver inp 0 (walkStart i b tape)).trans
    ((countdown_exact_walk A s t goal b _ remaining row i tape ws hl hw hm rfl hcap hz hN
      hrow hgoal hfuel).trans (exact_walk_iff A goal row remaining))

end P11.Complexity.WorkTape.TwoTrack.Outgoing
