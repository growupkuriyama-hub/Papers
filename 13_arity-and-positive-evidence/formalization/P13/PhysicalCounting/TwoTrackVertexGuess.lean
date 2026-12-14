import P13.PhysicalCounting.TwoTrackVertexRange
import P13.PhysicalCounting.TwoTrackGuessCall

/-! A successful nondeterministic call returns exactly a legal
vertex. Out-of-range guesses really reject; they are not removed
by a promise about the caller's choice sequence. -/
namespace P11.Complexity.WorkTape.TwoTrack.Guess

open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

private def stepRight : Source 2 1 where
  initial := 0
  action p _ x _ := if p=0 then .next 1 x .stay .right else .next 1 x .stay .stay

private def entered (pc : Fin 2) : Bool := pc.val==1

private def withEntry {q : ℕ} (N : Source q 2) (pc : Fin q) : Source (2+q) 2 :=
  link (singleChoice stepRight 2) N entered (fun _ => pc)

private theorem with_entry_iff {q n k : ℕ} (N : Source q 2) (pc : Fin q) (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (u : ℕ → Symbol) (hk : b+1≤k) :
    MayAccept (withEntry N pc) input k (some (some (leftPC (0 : Fin 2),i,b,u))) ↔
      MayAccept N input k (some (some (pc,i,b+1,u))) := by
  have he : step stepRight input (some (some ((0 : Fin 2),i,b,u))) 0 =
      some (some ((1 : Fin 2),i,b+1,u)) := by simp [step,stepRight,moveNat,move,Counter.put_same]
  have h : FirstExit stepRight input entered (some (some ((0 : Fin 2),i,b,u))) [0]
      (some (some ((1 : Fin 2),i,b+1,u))) :=
    .more rfl (by rw [he]; exact .done rfl)
  have hs : BoundedTrace stepRight input k (some (some ((0 : Fin 2),i,b,u))) [0] := by
    apply BoundedTrace.cons (show b≤k from by omega)
    rw [he]
    exact .nil hk
  have hc := compiled_deterministic_call_iff stepRight N entered (fun _ => pc) input 0 h hs
  dsimp only at hc
  rw [bounded_compile_from_iff] at hc
  exact hc

private def rejecter : Source 1 2 where
  initial := 0
  action _ _ _ _ := .reject

private def guarded {q : ℕ} (N : Source q 2) : Source (1+q) 2 :=
  link rejecter N (fun _ => false) (fun _ => N.initial)

def guardedPC {q : ℕ} (good : Fin q) (ok : Bool) : Fin (1+q) :=
  if ok then rightPC good else leftPC (0 : Fin 1)

private theorem guard_iff {q n k : ℕ} (N : Source q 2) (good : Fin q) (ok : Bool)
    (input : Fin n → Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    MayAccept (guarded N) input k (some (some (guardedPC good ok,i,j,t))) ↔
      ok=true ∧ MayAccept N input k (some (some (good,i,j,t))) := by
  cases ok with
  | false =>
    constructor
    · rintro ⟨w,_,hw⟩
      cases w with
      | nil => cases hw
      | cons a w =>
        rw [read_cons] at hw
        have he : step (guarded N) input (some (some (guardedPC good false,i,j,t))) a=some none := by
          change step (link rejecter N (fun _ => false) (fun _ => N.initial)) input
            (mapConfig leftPC (some (some ((0 : Fin 1),i,j,t)))) a=_
          rw [link_first_step _ _ _ _ _ _ _ rfl]
          rfl
        rw [he] at hw
        have h (v : List (Fin 2)) : read (step (guarded N) input) (some none) v=some none := by
          induction v with
          | nil => rfl
          | cons a v ih => exact ih
        rw [h] at hw
        cases hw
    · rintro ⟨hf,_⟩; cases hf
  | true =>
    change (∃ w, BoundedTrace (guarded N) input k (mapConfig rightPC (some (some (good,i,j,t)))) w ∧
      read (step (guarded N) input) (mapConfig rightPC (some (some (good,i,j,t)))) w=none) ↔ _
    simp only [guarded,link_second_trace_iff,link_second_replay,mapConfig_none,true_and,MayAccept]

private def rangeGate {C q : ℕ} (sizeCol candidate scratch : Fin C)
    (N : Source q 2) (good : Fin q) : Source (4*Wide.size C+(1+q)) 2 :=
  link (singleChoice (Wide.drive (Wide.vertexDriver sizeCol candidate scratch)) 2)
    (guarded N) (Wide.nodeExit Wide.vertexStop) (guardedPC good ∘ Wide.vertexFlag (C:=C))

private theorem gate_iff {C q n k : ℕ} (sizeCol candidate scratch : Fin C) (hne : sizeCol≠scratch)
    (N : Source q 2) (good : Fin q) (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) (hk : b+1+C*ws.length≤k) :
    ∃ u, Rows u (b+1) (Wide.vertexRows sizeCol candidate scratch ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) ∧
      (MayAccept (rangeGate sizeCol candidate scratch N good) input k
          (some (some ((rangeGate sizeCol candidate scratch N good).initial,i,b+1,t))) ↔
        value (column candidate ws)<value (column sizeCol ws) ∧
          MayAccept N input k (some (some (good,i,b+1,u)))) := by
  obtain ⟨u,hu,ho,h⟩ := Wide.compiled_vertex_range_call_iff sizeCol candidate scratch hne
    (guarded N) (guardedPC good) input i b t ws hl hw hm hk
  rw [bounded_compile_from_iff] at h
  refine ⟨u,hu,ho,?_⟩
  exact h.trans ((guard_iff N good _ input i _ _).trans (by simp))

def filteredCaller {C q : ℕ} (sizeCol candidate scratch : Fin C) (N : Source q 2) (good : Fin q) :
    Source (2+(4*Wide.size C+(1+q))) 2 :=
  withEntry (rangeGate sizeCol candidate scratch N good) (rangeGate sizeCol candidate scratch N good).initial

def vertexGuess {C q : ℕ} (sizeCol candidate scratch : Fin C) (N : Source q 2) (good : Fin q) :
    Source ((C+2)+(2+(4*Wide.size C+(1+q)))) 2 :=
  let R := filteredCaller sizeCol candidate scratch N good
  link (program candidate) R (exit (C:=C)) (fun _ => R.initial)

-- The built-in choice set includes a deterministic choice, so no nonemptiness
-- hypothesis about arbitrary labels is needed for the caller.
theorem compiled_vertex_guess_iff {C q n k : ℕ} (sizeCol candidate scratch : Fin C)
    (hcs : sizeCol≠scratch) (hcg : sizeCol≠candidate)
    (N : Source q 2) (good : Fin q) (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) (hk : b+1+C*ws.length≤k) :
    let M := compile (vertexGuess sizeCol candidate scratch N good)
    let p := encode (mapConfig leftPC (active (ready candidate) i (b+1) t))
    (∃ w, Within M input (2*k+1) p w ∧ read (unboundedStep M input) p w=none) ↔
    ∃ (a : ℕ → Fin 2) (u : ℕ → Symbol),
      let vs := fill candidate a 0 ws
      value (column candidate vs)<value (column sizeCol ws) ∧
      Rows u (b+1) (Wide.vertexRows sizeCol candidate scratch vs) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) ∧
      MayAccept N input k (some (some (good,i,b+1,u))) := by
  let G := rangeGate sizeCol candidate scratch N good
  let R := filteredCaller sizeCol candidate scratch N good
  dsimp only [vertexGuess]
  have hc := compiled_guess_call_iff candidate R R.initial input i b t ws hl hw hm hk
  dsimp only at hc
  rw [hc]
  constructor
  · rintro ⟨a,u,hu,ho,ha⟩
    let vs := fill candidate a 0 ws
    have hlen : vs.length=ws.length := fill_length ..
    have hl' := (ho b (.inl le_rfl)).trans hl
    have hm' : u (b+1+C*vs.length)=marker := by rw [hlen,ho _ (.inr (by omega)),hm]
    obtain ⟨v,hv,hout,hr⟩ := gate_iff (k:=k) sizeCol candidate scratch hcs N good input i b u vs hl' hu hm'
      (by rw [hlen]; exact hk)
    have hp := (with_entry_iff G G.initial input i b u (by omega)).mp ha
    obtain ⟨hf,hp⟩ := hr.mp hp
    rw [show column sizeCol vs=column sizeCol ws from preserves_column candidate sizeCol hcg a 0 ws] at hf
    rw [hlen] at hout
    exact ⟨a,v,hf,hv,fun p hp => (hout p hp).trans (ho p hp),hp⟩
  · rintro ⟨a,u,hv,hu,ho,ha⟩
    obtain ⟨t',_,_,hw',he⟩ := first_exit_for_stream candidate input i b t ws hl hw hm a
    let vs := fill candidate a 0 ws
    have hlen : vs.length=ws.length := fill_length ..
    have hl' := (he b (.inl le_rfl)).trans hl
    have hm' : t' (b+1+C*vs.length)=marker := by rw [hlen,he _ (.inr (by omega)),hm]
    obtain ⟨v,hv',hout,hr⟩ := gate_iff (k:=k) sizeCol candidate scratch hcs N good input i b t' vs hl' hw' hm'
      (by rw [hlen]; exact hk)
    have he' : u=v := by
      apply bank_unique hu hv' (r:=t)
      · simpa only [Wide.vertexRows_length,fill_length] using ho
      · rw [hlen] at hout
        intro p hp
        have hp' : p≤b ∨ b+C*ws.length<p := by simpa only [Wide.vertexRows_length,fill_length] using hp
        exact (hout p hp').trans (he p hp')
    subst v
    have hx : column sizeCol vs=column sizeCol ws := preserves_column candidate sizeCol hcg a 0 ws
    have hv' : value (column candidate vs)<value (column sizeCol vs) := by rw [hx]; exact hv
    exact ⟨a,t',hw',he,(with_entry_iff G G.initial input i b t' (by omega)).mpr (hr.mpr ⟨hv',ha⟩)⟩


private theorem value_unique (xs ys : List Bool) (hl : xs.length=ys.length)
    (hv : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hl' : xs.length=ys.length := by simpa using hl
      cases x <;> cases y <;> simp only [value,if_false,if_true,Bool.false_eq_true,Nat.zero_add] at hv
      · rw [ih ys hl' (by omega)]
      · omega
      · omega
      · rw [ih ys hl' (by omega)]

private theorem fill_unique {C : ℕ} (dst : Fin C) (a d : ℕ → Fin 2) (s : ℕ) (ws : List (Row C))
    (h : column dst (fill dst a s ws)=column dst (fill dst d s ws)) :
    fill dst a s ws=fill dst d s ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [fill,column,List.map_cons,List.cons.injEq,Wide.writeCol,if_pos rfl,if_true] at h
    change Wide.writeCol dst (bit (a (s+dst.val))) w :: fill dst a (s+C) ws =
      Wide.writeCol dst (bit (d (s+dst.val))) w :: fill dst d (s+C) ws
    rw [h.1,ih (s+C) h.2]

theorem canonical_guess {C : ℕ} (dst : Fin C) (a : ℕ → Fin 2) (ws : List (Row C)) :
    fill dst a 0 ws=fill dst (chooseValue dst (value (column dst (fill dst a 0 ws)))) 0 ws := by
  let v := value (column dst (fill dst a 0 ws))
  have hv : v<2^ws.length := by
    simpa only [v,column,List.length_map,fill_length] using Counter.value_lt (column dst (fill dst a 0 ws))
  apply fill_unique
  apply value_unique
  · simp [column]
  · exact (filled_value dst ws v hv).symm

/-- At the interface to the counting controller the output is a
genuine member of Fin N, including the empty case N=0. Choice streams
do not appear in the postcondition. Only the candidate and scratch
columns can differ at the caller's entry. -/
theorem compiled_vertex_index_iff {C q n k : ℕ} (sizeCol candidate scratch : Fin C)
    (hcs : sizeCol≠scratch) (hcg : sizeCol≠candidate) (hgs : candidate≠scratch)
    (N : Source q 2) (good : Fin q) (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) (hk : b+1+C*ws.length≤k) :
    let M := compile (vertexGuess sizeCol candidate scratch N good)
    let p := encode (mapConfig leftPC (active (ready candidate) i (b+1) t))
    (∃ w, Within M input (2*k+1) p w ∧ read (unboundedStep M input) p w=none) ↔
    ∃ (j : Fin (value (column sizeCol ws))) (u : ℕ → Symbol),
      let vs := Wide.vertexRows sizeCol candidate scratch (fill candidate (chooseValue candidate j.val) 0 ws)
      Rows u (b+1) vs ∧ value (column candidate vs)=j.val ∧
      (∀ col, col≠candidate → col≠scratch → column col vs=column col ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) ∧
      MayAccept N input k (some (some (good,i,b+1,u))) := by
  dsimp only
  have he := compiled_vertex_guess_iff sizeCol candidate scratch hcs hcg N good input i b t ws hl hw hm hk
  dsimp only at he
  rw [he]
  have hN : value (column sizeCol ws)<2^ws.length := by
    simpa only [column,List.length_map] using Counter.value_lt (column sizeCol ws)
  constructor
  · rintro ⟨a,u,hv,hu,ho,ha⟩
    let j : Fin (value (column sizeCol ws)) := ⟨value (column candidate (fill candidate a 0 ws)),hv⟩
    have he₁ : fill candidate a 0 ws=fill candidate (chooseValue candidate j.val) 0 ws :=
      canonical_guess candidate a ws
    rw [he₁] at hu
    refine ⟨j,u,hu,?_,?_,ho,ha⟩
    · rw [Wide.vertexRows_other _ _ _ _ hgs,filled_value _ _ _ (j.isLt.trans hN)]
    · intro col hc hs
      rw [Wide.vertexRows_other _ _ _ _ hs,preserves_column _ _ hc]
  · rintro ⟨j,u,hu,_,_,ho,ha⟩
    exact ⟨chooseValue candidate j.val,u,
      by rw [filled_value _ _ _ (j.isLt.trans hN)]; exact j.isLt,hu,ho,ha⟩

end P11.Complexity.WorkTape.TwoTrack.Guess
