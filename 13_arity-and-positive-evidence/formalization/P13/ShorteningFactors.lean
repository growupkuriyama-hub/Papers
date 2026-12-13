import P13.WidthSlot

/-! Turn any ordered disjoint family of designated factors into
the full row of adjacent cut intervals, absorbing genuine
unchanged gaps into the block to their left. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T]

namespace ShortBlock
def pad {l m r : ℕ} (w : ShortBlock p l m) (h : m≤r) (hr : r≤p.yield.length) :
    ShortBlock p l r where
  pos := w.pos.trans_le h
  fit := hr
  edit := w.edit.append (ParseChange.unchanged p m r) w.pos.le h
  shorter := by
    rw [ParseChange.factor_append,List.length_append,ParseChange.unchanged_len p hr]
    have hs := w.shorter
    have hp := w.pos
    omega

theorem padded_before {l m r : ℕ} (w : ShortBlock p l m) (h : m≤r) (hr : r≤p.yield.length) :
    (w.pad h hr).old.factor=w.old.factor++(ParseChange.unchanged p m r).factor := by
  exact ParseChange.factor_append w.old (ParseChange.unchanged p m r) w.pos.le h

theorem safe_pad {l m r : ℕ} (w : ShortBlock p l m) (h : m≤r) (hr : r≤p.yield.length)
    (t : PosWord A →ₙ* T) (C : Tests T)
    (hSafe : ∃ e∈safeIdeal C, (w.colours t).1=(e : WithOne T)) :
    ∃ e∈safeIdeal C, ((w.pad h hr).colours t).1=(e : WithOne T) := by
  obtain ⟨e,he,ht⟩ := hSafe
  change extendTyping t (FreeMonoid.ofList w.old.factor)=(e : WithOne T) at ht
  change ∃ e'∈safeIdeal C, extendTyping t (FreeMonoid.ofList (w.pad h hr).old.factor)=(e' : WithOne T)
  rw [padded_before,FreeMonoid.ofList_append,map_mul,ht]
  generalize extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p m r).factor)=x
  induction x using WithOne.recOneCoe with
  | one => exact ⟨e,he,mul_one _⟩
  | coe z => exact ⟨e*z,safe_right he,(WithOne.coe_mul _ _).symm⟩

end ShortBlock

structure DesignatedFactor (p : Parse G X) where
  lo : ℕ
  hi : ℕ
  block : ShortBlock p lo hi

theorem tape_of_designated (t : PosWord A →ₙ* T) (C : Tests T)
    (ds : List (DesignatedFactor p)) (hNE : ds≠[])
    (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    {L R : ℕ} (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R) (hFit : R≤p.yield.length)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T)) :
    ∃ q : ShorteningTape p ds.length,
      (∀ i≤ds.length, L≤q.cut i ∧ q.cut i≤R) ∧
      ∀ i (hi : i<ds.length), ∃ e∈safeIdeal C, ((q.block i hi).colours t).1=(e : WithOne T) := by
  classical
  let last := ds.getLast hNE
  have hLast : last∈ds := List.getLast_mem _
  let off (i : ℕ) := if h : i<ds.length then ds[i].lo else last.hi
  have span (i : ℕ) : L≤off i ∧ off i≤R := by
    by_cases hi : i<ds.length
    · simp only [off,dif_pos hi]
      have h := hSpan _ (List.getElem_mem hi)
      exact ⟨h.1,ds[i].block.pos.le.trans h.2⟩
    · simp only [off,dif_neg hi]
      exact ⟨(hSpan last hLast).1.trans last.block.pos.le,(hSpan last hLast).2⟩
  have hNext (i : ℕ) (hi : i<ds.length) : ds[i].hi≤off (i+1) := by
    by_cases hn : i+1<ds.length
    · simp only [off,dif_pos hn]
      exact List.pairwise_iff_getElem.mp hOrder i (i+1) hi hn (Nat.lt_succ_self _)
    · simp only [off,dif_neg hn]
      have he : i=ds.length-1 := by omega
      have hEq : ds[i]=last := by
        subst i
        exact (List.getLast_eq_getElem hNE).symm
      rw [hEq]
  let b (i : ℕ) (hi : i<ds.length) := ds[i].block.pad (hNext i hi) ((span (i+1)).2.trans hFit)
  have hOff (i : ℕ) (hi : i<ds.length) : ds[i].lo=off i := by simp only [off,dif_pos hi]
  let q : ShorteningTape p ds.length := ⟨off,fun i hi => hOff i hi ▸ b i hi⟩
  refine ⟨q,fun i _ => span i,?_⟩
  intro i hi
  have hcast {l l' r : ℕ} (he : l=l') (w : ShortBlock p l r) :
      ((he ▸ w : ShortBlock p l' r).colours t).1=(w.colours t).1 := by cases he; rfl
  have hu := ds[i].block.safe_pad (hNext i hi) ((span (i+1)).2.trans hFit) t C
    (hSafe _ (List.getElem_mem hi))
  simpa only [q,hcast] using hu

end P13.OneHole
