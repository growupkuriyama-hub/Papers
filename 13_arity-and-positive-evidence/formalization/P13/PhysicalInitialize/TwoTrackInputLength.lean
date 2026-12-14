import P13.PhysicalInitialize.TwoTrackLengthMachine

/-! The length loader starts with a genuinely blank physical tape.
Only the statement and proof use the input length as a parameter:
the machine reads end markers and grows its counter as necessary. -/
namespace P11.Complexity.WorkTape.TwoTrack.Length

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

private def startTape : ℕ → Symbol := put (put (fun _ => blank) 0 marker) 1 marker

private theorem boot {n : ℕ} (input : Fin n → Bool) (k : ℕ) (hk : 1≤k) :
    Replay input k 2 (initial program) (live 2 (1 : Fin (n+2)) 0 startTape) := by
  let t₀ : ℕ → Symbol := fun _ => blank
  let t₁ := put t₀ 0 marker
  have hs : step program input (initial program) 0=live 1 0 1 t₁ := by
    change step program input (live 0 0 0 t₀) 0=_
    apply next_step input (di:=.stay) (dj:=.right) ?_ rfl rfl
    simp [action,readInput,t₀]
  have ht : step program input (live 1 0 1 t₁) 0=live 2 (1 : Fin (n+2)) 0 startTape := by
    apply next_step input (di:=.right) (dj:=.left)
    · have h₁ : t₁ 1=blank := by simp [t₁,t₀,put]
      rw [h₁]; rfl
    · have h : 1<n+2 := by omega
      simp [move,h]
    · rfl
  exact Replay.push (by change 0≤k; omega) hs
    (Replay.push hk ht (Replay.finish (by change 0≤k; omega)))

private theorem take_bit {n : ℕ} (input : Fin n → Bool) (i i' : Fin (n+2)) (t : ℕ → Symbol)
    (h : t 0=marker) (h₀ : i.val≠0) (hn : i.val≤n) (hm : move .right i=some i') :
    step program input (live 2 i 0 t) 0=live 3 i' 1 t := by
  have ha : action 2 (readInput input i) (t 0)=.next 3 (t 0) .right .right := by
    simp only [h,readInput,h₀,hn,dif_neg,dif_pos]
    cases input ⟨i.val-1,by omega⟩ <;> rfl
  rw [next_step input ha hm rfl,Counter.put_same]

private theorem end_input {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (t : ℕ → Symbol)
    (h : t 0=marker) (hi : i.val=n+1) :
    step program input (live 2 i 0 t) 0=live 6 i 0 t := by
  have ha : action 2 (readInput input i) (t 0)=.next 6 (t 0) .stay .stay := by
    have h₀ : i.val≠0 := by omega
    have h₁ : ¬i.val≤n := by omega
    simp only [readInput,h,h₀,h₁,dif_neg]
    rfl
  rw [next_step input ha rfl rfl,Counter.put_same]

private theorem measure_aux {n : ℕ} (input : Fin n → Bool) (W r : ℕ) (hW : n<2^W)
    (i : Fin (n+2)) (t : ℕ → Symbol) (w : List Bool)
    (hi : i.val+r=n+1) (hv : value w+1=i.val) (hcan : Canonical w)
    (hl : t 0=marker) (hframe : EndFrame t 1 w) :
    ∃ f u v, f≤r*(2*W+4)+1 ∧
      Replay input (W+1) f (live 2 i 0 t) (live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u) ∧
      EndFrame u 1 v ∧ u 0=marker ∧ value v=n ∧ Canonical v ∧ v.length≤W := by
  induction r generalizing i t w with
  | zero =>
    have he : i=(⟨n+1,by omega⟩ : Fin (n+2)) := Fin.ext (by change i.val=n+1; omega)
    refine ⟨1,t,w,by simp,?_,hframe,hl,by omega,hcan,canonical_width_le hcan (by omega)⟩
    rw [←he]
    exact Replay.push (show 0≤W+1 by omega) (end_input input i t hl (by omega))
      (Replay.finish (show 0≤W+1 by omega))
  | succ r ih =>
    let i' : Fin (n+2) := ⟨i.val+1,by omega⟩
    have hm : move .right i=some i' := by
      simp [move,i',show i.val+1<n+2 by omega]
    have hbit := take_bit input i i' t hl (by omega) (by omega) hm
    have hcn := bump_canonical hcan
    have hb : value (bump w)=value w+1 := bump_value w
    have hw := canonical_width_le hcan (show value w<2^W by omega)
    have hb' := canonical_width_le hcn (show value (bump w)<2^W by omega)
    obtain ⟨f,u,hf,hg,hn,ho⟩ := grow_replay input i' (W+1) 0 t w hframe hl (by omega)
    obtain ⟨g,v,z,hg',hr,hframe',hl',hv',hc',hz⟩ :=
      ih i' u (bump w) (by dsimp [i']; omega) (by dsimp [i']; omega)
        hcn ((ho 0 le_rfl).trans hl) hn
    refine ⟨(f+g)+1,v,z,?_,Replay.push (show 0≤W+1 by omega) hbit (hg.join hr),
      hframe',hl',hv',hc',hz⟩
    rw [Nat.succ_mul]
    omega

/-- The source work-tape trace, exposed so larger machines can use
the initializer without decoding a compiled binary trace. -/
theorem source_input_length {n : ℕ} (input : Fin n → Bool) (W : ℕ) (hW : n<2^W) :
    ∃ (f : ℕ) (u : ℕ → Symbol) (w : List Bool), f≤n*(2*W+4)+3 ∧
      Replay input (W+1) f (initial program)
        (live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u) ∧
      u 0=marker ∧ EndFrame u 1 w ∧ value w=n ∧ Canonical w ∧ w.length≤W := by
  have hi : (1 : Fin (n+2)).val=1 := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt (show 1<n+2 by omega)]
  have ht : EndFrame startTape 1 [] := by
    refine ⟨.nil _,by simp [startTape,put],?_⟩
    intro p hp
    simp only [List.length_nil,Nat.add_zero] at hp
    simp [startTape,put,show p≠1 by omega,show p≠0 by omega]
  obtain ⟨f,u,w,hf,hr,hframe,hl,hv,hcan,hw⟩ :=
    measure_aux input W n hW 1 startTape [] (by rw [hi]; omega)
      (by rw [hi]; rfl) (.inl rfl) (by simp [startTape,put]) ht
  have h := (boot input (W+1) (by omega)).join hr
  exact ⟨2+f,u,w,by omega,h,hl,hframe,hv,hcan,hw⟩

/-- Starting in the physical all-zero initial configuration, the
binary machine produces n in one delimited register. For any W
with n<2^W, every visited physical cell has index at most 2W+3.
This includes both delimiters and all partial compiler phases. -/
theorem compiled_input_length {n : ℕ} (input : Fin n → Bool) (W : ℕ) (hW : n<2^W) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w : List Bool),
      as.length≤4*(n*(2*W+4)+3) ∧
      Within (compile program) input (2*(W+1)+1) (unboundedStart (compile program)) as ∧
      read (unboundedStep (compile program) input) (unboundedStart (compile program)) as =
        encode (live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u) ∧
      u 0=marker ∧ EndFrame u 1 w ∧ value w=n ∧ Canonical w ∧ w.length≤W := by
  obtain ⟨f,u,w,hf,h,hl,hframe,hv,hcan,hw⟩ := source_input_length input W hW
  refine ⟨expand (List.replicate f 0),u,w,?_,?_,?_,hl,hframe,hv,hcan,hw⟩
  · rw [Counter.expand_length,List.length_replicate]
    omega
  · simpa only [encode_initial] using h.space.expand
  · rw [←encode_initial,read_expand,h.exec]

/-- A uniform logarithmic bound, with exact output width. Input data
values do not affect the result. -/
theorem compiled_length_logarithmic {n : ℕ} (input : Fin n → Bool) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w : List Bool),
      as.length≤4*(n*(2*width n+4)+3) ∧
      Within (compile program) input (2*width n+3) (unboundedStart (compile program)) as ∧
      read (unboundedStep (compile program) input) (unboundedStart (compile program)) as =
        encode (live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u) ∧
      u 0=marker ∧ EndFrame u 1 w ∧ value w=n ∧ w.length=width n := by
  obtain ⟨as,u,w,ht,hs,he,hl,hframe,hv,hcan,_⟩ := compiled_input_length input (width n) (fits_width n)
  have hw := canonical_exact_width hcan
  rw [hv] at hw
  exact ⟨as,u,w,ht,by simpa only [show 2*(width n+1)+1=2*width n+3 by omega] using hs,
    he,hl,hframe,hv,hw⟩

end P11.Complexity.WorkTape.TwoTrack.Length
