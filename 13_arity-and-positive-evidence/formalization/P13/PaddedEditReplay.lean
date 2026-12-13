import P11.LocalPeriodSamePhase

/-! Simultaneous literal substitution and padding. All cursors and
added guards refer to the same original source word, before any of
the replacement lengths can change them. -/
namespace P13.OneHole
open P11.FixedTyping.LocalPeriod

variable {A : Type*}

structure OriginEdit (A : Type*) where
  start : ℕ
  stop : ℕ
  replacement : Bool→List A

def renderEdits (source : List A) (pick : ℕ→Bool) :
    List (OriginEdit A) → ℕ → ℕ → List A
  | [], cursor, _ => source.drop cursor
  | e::es, cursor, i =>
    slice source cursor (e.start-cursor) ++ e.replacement (pick i) ++
      renderEdits source pick es e.stop (i+1)

def OriginEdit.pad (source : List A) (lo hi : ℕ) (e : OriginEdit A) : OriginEdit A :=
  ⟨lo,hi,fun pick => slice source lo (e.start-lo)++e.replacement pick++
    slice source e.stop (hi-e.stop)⟩

structure Padding (A : Type*) where
  raw : OriginEdit A
  lo : ℕ
  hi : ℕ
  left_le : lo≤raw.start
  ordered : raw.start≤raw.stop
  right_le : raw.stop≤hi

theorem slice_chain (source : List A) {i j k : ℕ} (hij : i≤j) (hjk : j≤k) :
    slice source i (j-i)++slice source j (k-j)=slice source i (k-i) := by
  unfold slice
  have h : j-i+(k-j)=k-i := by omega
  rw [←h,List.take_add,List.drop_drop,Nat.add_sub_of_le hij]

theorem drop_decompose (source : List A) {i j : ℕ} (hij : i≤j) :
    source.drop i=slice source i (j-i)++source.drop j := by
  unfold slice
  have h := (List.take_append_drop (j-i) (source.drop i)).symm
  rwa [List.drop_drop,Nat.add_sub_of_le hij] at h

/-- Reading from the old cursor or the padded cursor gives exactly
the same replacements and intervening letters. The extra prefix is
unchanged. Each padded slot incorporates the two original guards;
nothing is recomputed in the changed word. -/
theorem render_padded (source : List A) (pick : ℕ→Bool) (es : List (Padding A))
    (rawCursor paddedCursor index : ℕ) (hc : rawCursor≤paddedCursor)
    (hPair : es.Pairwise (fun x y => x.hi≤y.lo))
    (hStart : ∀ e∈es, paddedCursor≤e.lo) :
    renderEdits source pick (es.map Padding.raw) rawCursor index =
      slice source rawCursor (paddedCursor-rawCursor)++
      renderEdits source pick (es.map (fun e => e.raw.pad source e.lo e.hi)) paddedCursor index := by
  induction es generalizing rawCursor paddedCursor index with
  | nil => exact drop_decompose source hc
  | cons a es ih =>
    obtain ⟨hd,hTail⟩ := List.pairwise_cons.mp hPair
    have hA : paddedCursor≤a.lo := hStart a List.mem_cons_self
    have hRawLo := hA.trans a.left_le
    have hg₁ := slice_chain source hc hA
    have hg₂ := slice_chain source (hc.trans hA) a.left_le
    have hRest := ih a.raw.stop a.hi (index+1) a.right_le hTail hd
    simp only [List.map_cons,renderEdits,OriginEdit.pad,hRest,List.append_assoc]
    rw [←List.append_assoc (slice source rawCursor _) (slice source paddedCursor _),hg₁]
    rw [←List.append_assoc (slice source rawCursor _) (slice source a.lo _),hg₂]

/-- At the start there is no extra prefix. -/
theorem render_padded_root (source : List A) (pick : ℕ→Bool) (es : List (Padding A))
    (hPair : es.Pairwise (fun x y => x.hi≤y.lo)) :
    renderEdits source pick (es.map Padding.raw) 0 0 =
      renderEdits source pick (es.map (fun e => e.raw.pad source e.lo e.hi)) 0 0 := by
  simpa only [Nat.sub_zero,slice,List.take_zero,List.nil_append] using
    render_padded source pick es 0 0 0 le_rfl hPair (fun _ _ => Nat.zero_le _)

end P13.OneHole
