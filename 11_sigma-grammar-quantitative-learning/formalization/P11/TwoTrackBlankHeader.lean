import P11.TwoTrackHeaderPosition
import P11.TwoTrackLengthLink
import P11.TwoTrackRowExit

/-! End-to-end setup of work parameters from blank physical tape.
The first scan discovers the actual input length, allocates the
bank, rewinds the input, and decodes the designated header columns. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker payload value)
open RowStride (sizeN widenN spreadN maxIndex)

def blankRows (r : ℕ) (w : List Bool) : List (Row (2^r)) :=
  w.map (fun x p => if p.val=0 then x else false)

@[simp] theorem blankRows_length (r : ℕ) (w : List Bool) : (blankRows r w).length=w.length :=
  List.length_map ..

theorem spread_rows {r j : ℕ} {t : ℕ → Symbol} {w : List Bool} (h : Counter.Bits t j w) :
    Rows (spreadN t r) (2^r*j) (blankRows r w) := by
  induction h with
  | nil j => exact .nil _
  | @cons j x w h _ ih =>
    refine .cons ?_ ?_
    · intro p
      rw [RowStride.observe t r j p.val p.isLt,h]
      change _=payload (if p.val=0 then x else false)
      split <;> rfl
    · rw [←Nat.mul_succ]
      exact ih

theorem blank_column {r : ℕ} (p : Fin (2^r)) (w : List Bool) :
    value (column p (blankRows r w))=if p.val=0 then value w else 0 := by
  induction w with
  | nil => simp [blankRows,column,value]
  | cons x w ih =>
    change value ((if p.val=0 then x else false)::column p (blankRows r w))=_
    by_cases h : p.val=0 <;> simp [h,value,ih]

def fieldLength {C : ℕ} : List (Fin C×ℕ) → ℕ
  | [] => 0
  | x::xs => x.2+1+fieldLength xs

theorem FieldSequence.length_eq {C n : ℕ} {input : Fin n → Bool}
    {i stop : Fin (n+2)} {fs : List (Fin C×ℕ)} (h : FieldSequence input i fs stop) :
    i.val+fieldLength fs=stop.val := by
  induction h with
  | nil => simp [fieldLength]
  | cons ha _ ih =>
    have hp := ha.1
    simp only [fieldLength]; omega

theorem headerSum_le {C : ℕ} (p : Fin C) (fs : List (Fin C×ℕ)) : headerSum p fs≤fieldLength fs := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    by_cases h : p=f.1
    · subst p
      simp only [headerSum,fieldLength,if_pos rfl,if_true]
      omega
    · simp only [headerSum,fieldLength,if_neg h]
      omega

private theorem headerSum_zero {C : ℕ} (p : Fin C) (fs : List (Fin C×ℕ)) (h : ∀ f ∈ fs, f.1≠p) :
    headerSum p fs=0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp [headerSum,Ne.symm (h f (.head _)),ih (fun f hp => h f (.tail _ hp))]

def positionedHeader {C : ℕ} (zero : Fin C) (cols : List (Fin C)) : Source (2+(C+2)+headerSize cols) 1 :=
  link (positionHeader C) (headerProgram zero cols) positionExit (fun _ => (headerProgram zero cols).initial)

def bootHeader (r : ℕ) (zero : Fin (2^r)) (cols : List (Fin (2^r))) :
    Source (sizeN r 7+(2+(2^r+2)+headerSize cols)) 1 :=
  link (widenN (Length.promote 1) r) (positionedHeader zero cols)
    (RowStride.exitN Length.done r) (fun _ => (positionedHeader zero cols).initial)

def bootHeaderExit (r : ℕ) (cols : List (Fin (2^r))) :
    Fin (sizeN r 7+(2+(2^r+2)+headerSize cols)) → Bool :=
  finalExit (finalExit (headerExit cols))

private theorem bank_resume {q c n : ℕ} (m : Source q c) (r : ℕ) (i : Fin (n+2)) (t : ℕ → Symbol) :
    resumeConfig (fun _ => m.initial) (RowStride.encodeN (Length.live 6 i 0 t) r)=
      some (some (m.initial,i,0,spreadN t r)) := by
  have h : ∃ s, RowStride.encodeN (Length.live 6 i 0 t) r=some (some (s,i,0,spreadN t r)) := by
    induction r with
    | zero => exact ⟨(6 : Fin 7),rfl⟩
    | succ r ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨(RowStride.codec (sizeN r 7)).symm (RowStride.entry s),?_⟩
      rw [RowStride.encodeN,hs]
      rfl
  obtain ⟨s,hs⟩ := h
  rw [hs]
  rfl

/-- From the true blank start, retain the input length in column zero
and populate the header columns. Capacity is derived from the input
length and the disjoint fields; it is not an extra tape hypothesis. -/
theorem boot_header_first_exit {n : ℕ} (r : ℕ) (zero : Fin (2^r))
    (hz0 : zero.val≠0) (input : Fin n → Bool)
    {fs : List (Fin (2^r)×ℕ)} {stop : Fin (n+2)}
    (h : FieldSequence input (1 : Fin (n+2)) fs stop)
    (hzero : ∀ f ∈ fs, zero≠f.1) (hn : ∀ f ∈ fs, f.1.val≠0) :
    let C := 2^r
    let W := Length.width n
    let k := maxIndex (W+1) r
    let cols := fs.map Prod.fst
    let M := bootHeader r zero cols
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤4^r*(n*(2*W+4)+3)+n+C+6+headerSteps W fs ∧
      FirstExit M input (bootHeaderExit r cols) (initial M) as
        (mapConfig rightPC (mapConfig rightPC (headerResult cols stop C u))) ∧
      BoundedTrace M input k (initial M) as ∧
      Rows u C w' ∧ w'.length=W ∧
      u (C-1)=marker ∧ u (C+C*W)=marker ∧
      (∀ p, value (column p w')=(if p.val=0 then n else 0)+headerSum p fs) := by
  let C := 2^r
  let W := Length.width n
  let k := maxIndex (W+1) r
  let cols := fs.map Prod.fst
  have hC : 0<C := Nat.pow_pos (by decide)
  have hk : C+C*W≤k := by
    have h₁ := RowStride.maxIndex_cells (W+1) r
    change k+1=C*(W+1+1) at h₁
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h₁
    omega
  obtain ⟨as,t,w,ha,he,hs,hl,hframe,hv,hw⟩ := Length.promote_first_exit input (0 : Fin 1)
  change w.length=W at hw
  change as.length≤n*(2*W+4)+3 at ha
  let u := spreadN t r
  let ws := blankRows r w
  let b := C-1
  have hb : b+1=C := by dsimp [b]; omega
  have hrows : Rows u (b+1) ws := by rw [hb]; simpa [C] using (spread_rows (r:=r) hframe.bits)
  have hlen : ws.length=W := (blankRows_length r w).trans hw
  have hleft : u b=marker := by
    have he := RowStride.observe t r 0 b (by dsimp [b]; omega)
    simp only [Nat.mul_zero,Nat.zero_add,hl] at he
    change spreadN t r b=marker
    rw [he]
    split <;> rfl
  have hright : u (b+1+C*ws.length)=marker := by
    rw [hb,hlen]
    have he := RowStride.observe t r (1+w.length) 0 hC
    simp only [Nat.add_zero,if_true,hframe.delimiter] at he
    change spreadN t r (C*(1+w.length))=marker at he
    change spreadN t r (C+C*W)=marker
    rw [←hw,show C+C*w.length=C*(1+w.length) by rw [Nat.mul_add,Nat.mul_one]]
    exact he
  have hcolumns (p : Fin C) : value (column p ws)=if p.val=0 then n else 0 := by
    rw [blank_column,hv]
  have hz' : value (column zero ws)=0 := by rw [hcolumns,if_neg hz0]
  have hc : fieldLength fs≤n := by
    have hq := h.length_eq
    have hp : (1 : Fin (n+2)).val=1 := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 1<n+2)]
    rw [hp] at hq
    have hstop := stop.isLt
    omega
  have hcap (p : Fin C) : value (column p ws)+headerSum p fs<2^ws.length := by
    rw [hcolumns,hlen]
    by_cases hp : p.val=0
    · have hs₀ : headerSum p fs=0 := headerSum_zero p fs
        (fun f hf he => hn f hf (by rw [he,hp]))
      rw [if_pos hp,hs₀,Nat.add_zero]
      exact Length.fits_width n
    · rw [if_neg hp,Nat.zero_add]
      exact ((headerSum_le p fs).trans hc).trans_lt (Length.fits_width n)
  obtain ⟨bs,t',w',hbs,hs',he',hrows',hlen',hv',hf'⟩ :=
    header_first_exit zero input h b u ws hz' hzero hcap hleft hrows hright
  rw [hlen] at hbs hs' hlen'
  change (∀ x, x≤b ∨ b+C*ws.length<x → t' x=u x) at hf'
  have hs'' := hs'.mono (show b+1+C*W≤k by rwa [hb])
  have he₁ := RowStride.first_exit_widenN he r
  have hs₁ := RowStride.bounded_expandN hs r
  rw [RowStride.encodeN_initial] at he₁ hs₁
  obtain ⟨ps,hps,hp₁,hp₂⟩ := position_first_exit (C:=C) (k:=k) input ⟨n+1,by omega⟩ u hC (by omega)
  change ps.length=n+1+C+3 at hps
  let N := headerProgram zero cols
  let mid := positionedHeader zero cols
  let resume₂ := fun (_ : Fin (2+(C+2))) => N.initial
  have hres₂ : resumeConfig resume₂ (positionEnd (C:=C) (n:=n) u)=headerStart zero cols 1 (b+1) u := by
    rw [hb]
    rfl
  obtain ⟨hm₁,hm₂⟩ := hp₁.sequential (positionHeader C) N positionExit (headerExit cols)
    resume₂ input (0 : Fin 1) (hres₂.symm ▸ he') hp₂ (hres₂.symm ▸ hs'')
  let resume₁ := fun (_ : Fin (sizeN r 7)) => mid.initial
  have hres₁ : resumeConfig resume₁ (RowStride.encodeN (Length.live (n:=n) 6 ⟨n+1,by omega⟩ 0 t) r)=
      mapConfig leftPC (positionStart (C:=C) ⟨n+1,by omega⟩ u) :=
    bank_resume mid r ⟨n+1,by omega⟩ t
  obtain ⟨hfinal,hbounded⟩ := he₁.sequential (widenN (Length.promote 1) r) mid
    (RowStride.exitN Length.done r) (finalExit (headerExit cols)) resume₁ input (0 : Fin 1)
    (hres₁.symm ▸ hm₁) hs₁ (hres₁.symm ▸ hm₂)
  rw [hb] at hfinal hrows'
  refine ⟨RowStride.expandN as r++0::(ps++0::bs),t',w',?_,hfinal,hbounded,hrows',hlen',?_,?_,?_⟩
  · rw [List.length_append,List.length_cons,List.length_append,List.length_cons,RowStride.expandN_length,hps]
    have hh := Nat.mul_le_mul_left (4^r) ha
    change 4^r*as.length+(n+1+C+3+(bs.length+1)+1)≤
      4^r*(n*(2*W+4)+3)+n+C+6+headerSteps W fs
    omega
  · exact (hf' (C-1) (.inl le_rfl)).trans hleft
  · have hmark := hright
    rw [hlen,hb] at hmark
    exact (hf' _ (.inr (by rw [hlen]; change b+C*W<C+C*W; omega))).trans hmark
  · intro p; rw [hv' p,hcolumns p]

/-- The full parameter-loading prefix runs from the actual initially
blank binary work tape with a uniform logarithmic workspace bound. -/
theorem compiled_blank_header {n : ℕ} (r : ℕ) (zero : Fin (2^r))
    (hz0 : zero.val≠0) (input : Fin n → Bool)
    {fs : List (Fin (2^r)×ℕ)} {stop : Fin (n+2)}
    (h : FieldSequence input (1 : Fin (n+2)) fs stop)
    (hzero : ∀ f ∈ fs, zero≠f.1) (hn : ∀ f ∈ fs, f.1.val≠0) :
    let C := 2^r
    let W := Length.width n
    let cols := fs.map Prod.fst
    let M := bootHeader r zero cols
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤4*(4^r*(n*(2*W+4)+3)+n+C+6+headerSteps W fs) ∧
      Within (compile M) input (2*maxIndex (W+1) r+1) (unboundedStart (compile M)) as ∧
      read (unboundedStep (compile M) input) (unboundedStart (compile M)) as =
        encode (mapConfig rightPC (mapConfig rightPC (headerResult cols stop C u))) ∧
      Rows u C w' ∧ w'.length=W ∧
      u (C-1)=marker ∧ u (C+C*W)=marker ∧
      (∀ p, value (column p w')=(if p.val=0 then n else 0)+headerSum p fs) := by
  obtain ⟨as,u,w',ht,he,hs,hu,hlen,hl,hm,hv⟩ := boot_header_first_exit r zero hz0 input h hzero hn
  refine ⟨expand as,u,w',?_,?_,?_,hu,hlen,hl,hm,hv⟩
  · rw [Counter.expand_length]; exact Nat.mul_le_mul_left _ ht
  · simpa only [encode_initial] using hs.expand
  · rw [←encode_initial,read_expand,he.before.replay]

end P11.Complexity.WorkTape.TwoTrack.Wide
