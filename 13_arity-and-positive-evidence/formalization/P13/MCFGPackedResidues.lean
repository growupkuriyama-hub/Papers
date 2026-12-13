import P13.MCFGStretchCount
import P13.MCFGPeriodicClip

/-! Every unchanged stretch extracted from an aligned reset that
originally lay in a run admits a genuine aligned clipping. This
constructs the packed words and proves their common total length
bound. Realization by a global transfer trace is separate. -/
namespace P13.MCFG

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A : Type*}

def IsFactor (u w : Word A) : Prop := ∃ p q : Word A, w=p*u*q

theorem IsFactor.trans {u v w : Word A} (h : IsFactor u v) (g : IsFactor v w) :
    IsFactor u w := by
  obtain ⟨p,q,hv⟩ := h
  obtain ⟨l,r,hw⟩ := g
  exact ⟨l*p,q*r,by rw [hw,hv]; simp only [mul_assoc]⟩

namespace Chunk

private def NoEmptyOld (cs : List (Chunk A)) : Prop :=
  ∀ w, Chunk.original w∈cs → w≠[]

private theorem prepend_no_empty (a : A) {cs : List (Chunk A)} (h : NoEmptyOld cs) :
    NoEmptyOld (prepend a cs) := by
  intro w hw
  cases cs with
  | nil =>
    simp only [prepend,List.mem_singleton,Chunk.original.injEq] at hw
    rw [hw]
    simp
  | cons c cs =>
    cases c with
    | original u =>
      simp only [prepend,List.mem_cons,Chunk.original.injEq] at hw
      rcases hw with rfl | hw
      · simp
      · exact h w (List.mem_cons_of_mem _ hw)
    | replacement k u v =>
      simp only [prepend,List.mem_cons,Chunk.original.injEq,reduceCtorEq,false_or] at hw
      rcases hw with rfl | hw
      · simp
      · exact h w (List.mem_cons_of_mem _ hw)

private theorem group_no_empty (xs : List (Span A)) : NoEmptyOld (group xs) := by
  induction xs with
  | nil => simp [NoEmptyOld,group]
  | cons z zs ih =>
    cases z with
    | literal a => exact prepend_no_empty a ih
    | replaced k u v =>
      intro w hw
      simp only [group,List.mem_cons,reduceCtorEq,false_or] at hw
      exact ih w hw

theorem member_factor {cs : List (Chunk A)} {x : Chunk A} (hx : x∈cs) (revised : Bool) :
    IsFactor (x.word revised) (render revised cs) := by
  induction cs with
  | nil => simp at hx
  | cons c cs ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨1,render revised cs,by simp [render]⟩
    · obtain ⟨l,r,h⟩ := ih ht
      refine ⟨c.word revised*l,r,?_⟩
      change c.word revised*render revised cs=c.word revised*l*x.word revised*r
      rw [h]
      simp only [mul_assoc]

open Record

/-- The clipping begins at the actual offset of an unchanged chunk
inside its source power. Its full copies have original block indices
inside the run. -/
theorem group_clip (xs : List (Span A)) (a : PosWord A) (n : ℕ)
    (h : IsFactor (Span.render false xs) (a.val^n)) {w : List A}
    (hw : Chunk.original w∈group xs) :
    ∃ i, ∃ c : Clip a n i w.length,
      ((a.val^n).toList.drop i).take w.length = w ∧
      i+w.length≤a.val.toList.length*n ∧ c.kept≠[] := by
  have hf : IsFactor (FreeMonoid.ofList w) (a.val^n) :=
    (member_factor hw false).trans (by simpa only [render_group] using h)
  obtain ⟨l,r,he⟩ := hf
  let i := l.length
  have hList : (a.val^n).toList=l.toList++(w++r.toList) := by
    rw [he]
    simp only [FreeMonoid.toList_mul,FreeMonoid.toList_ofList,List.append_assoc]
  have hSlice : ((a.val^n).toList.drop i).take w.length=w := by
    rw [hList,List.drop_left' (show l.toList.length=i from rfl),List.take_left]
  have hLen := congrArg List.length hList
  have hPow : (a.val^n).toList.length=a.val.toList.length*n := len_pow _ _
  rw [hPow,List.length_append,List.length_append] at hLen
  obtain ⟨c⟩ := clip_exists a n i w.length
  exact ⟨i,c,hSlice,by change l.toList.length+w.length≤_; omega,
    c.kept_nonempty (hSlice.symm ▸ group_no_empty xs w hw)⟩

private theorem pack_of_available (D : ℕ) (cs : List (Chunk A))
    (clip : ∀ w, .original w∈cs → ∃ r : PosWord A, r.val.length≤3*D) :
    ∃ rs, Pack D cs rs := by
  induction cs with
  | nil => exact ⟨[],.nil⟩
  | cons c cs ih =>
    obtain ⟨rs,hr⟩ := ih (fun w hw => clip w (List.mem_cons_of_mem _ hw))
    cases c with
    | original w =>
      obtain ⟨r,hle⟩ := clip w List.mem_cons_self
      exact ⟨r.val::rs,.old hle hr⟩
    | replacement k u v => exact ⟨v.val::rs,.keep hr⟩

theorem pack_group_in_power (xs : List (Span A)) (a : PosWord A) (n D : ℕ)
    (h : IsFactor (Span.render false xs) (a.val^n)) (hD : a.val.length≤D) :
    ∃ rs, Pack D (group xs) rs := by
  apply pack_of_available
  intro w hw
  obtain ⟨i,c,hSlice,hLen,hn⟩ := group_clip xs a n h hw
  refine ⟨⟨FreeMonoid.ofList c.kept,fun h => hn (FreeMonoid.ofList.injective h)⟩,?_⟩
  exact c.kept_length.trans (Nat.mul_le_mul_left _ hD)

end Chunk

namespace Overlay.Aligned

variable {N : Type*} {G : Grammar A N} {X : N} {t : Tree G X} {o : Overlay G X}

/-- Construct length-bounded residue lists directly from the actual
alignment, provided each original component lies inside its run.
No assumption yet equates the packed concatenation to the result
of a language-preserving redistribution of all donor copies. -/
theorem exists_packed_residues (h : Aligned G t o) (P : ShortPlan G) (path : List ℕ)
    (D : ℕ) (block : Tuple A (G.fan X)) (exponent : Fin (G.fan X) → ℕ)
    (source : ∀ i, IsFactor (t.eval i).val ((block i).val^(exponent i)))
    (hD : ∀ i, (block i).val.length≤D) {M : ℕ} (hm : o.mass P≤M) :
    ∃ rs : Fin (G.fan X) → List (Word A),
      (∀ i, Chunk.Pack D (Chunk.group (h.compile P path i)) (rs i)) ∧
      (∑ i, (rs i).prod.length)≤M+3*D*(M+G.fan X) := by
  have hExists (i : Fin (G.fan X)) :=
    Chunk.pack_group_in_power (h.compile P path i) (block i) (exponent i) D
      (by rw [h.render_original]; exact source i) (hD i)
  choose rs hr using hExists
  exact ⟨rs,hr,h.packed_residue_bound P path D rs hr hm⟩

end Overlay.Aligned
end P13.MCFG
