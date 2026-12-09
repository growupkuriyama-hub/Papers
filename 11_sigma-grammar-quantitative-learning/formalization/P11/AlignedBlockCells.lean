import P11.AlignedBlockSlice

/-! Exact nonempty-output cells for the aligned-block transducer.
For long input, the four possible mode pairs reduce to a literal
head, a literal tail, a trailing buffer, and one length residue. -/

namespace P11.FixedTyping.AlignedBlocks

open LetterTransducer

variable {A : Type*} {D : ℕ} {pre tail : List A}

inductive Entry : Phase A → List A → List A → Prop
  | prefixPart (α : List A) : α ≠ [] → Entry (.prefix α) α []
  | inBody (b : List A) : Entry (.body b) [] b

inductive Exit (tail : List A) : Phase A → List A → List A → Prop
  | inBody (c : List A) : Exit tail (.body c) [] c
  | suffixPart (β r : List A) : β ≠ [] → β++r=tail → Exit tail (.suffix r) β []

theorem to_prefix_silent {s : Phase A} {r w : List A} {out : List (Block A D)}
    (h : Runs pre tail D s w out (.prefix r)) : out=[] := by
  have aux {p q : Phase A} {w : List A} {out : List (Block A D)}
      (h : Runs pre tail D p w out q) :
      (∃ r, q=.prefix r) → (∃ r, p=.prefix r) ∧ out=[] := by
    induction h with
    | nil => exact fun hr => ⟨hr,rfl⟩
    | cons hs _ ih =>
      intro hq
      obtain ⟨⟨r,he⟩,hxs⟩ := ih hq
      change Step D tail _ _ _ _ at hs
      rw [he] at hs
      cases hs with
      | prefixMore => exact ⟨⟨_,rfl⟩,hxs⟩
  exact (aux h ⟨r,rfl⟩).2

theorem actual_cell_shape {s t : State D pre tail} {w : List A} {out : List (Block A D)}
    (h : (transducer D pre tail).Run s w out t) (hn : out≠[]) :
    ∃ α b β c u, Entry s.val α b ∧ Exit tail t.val β c ∧
      w=α++u++β ∧ b++u=expand out++c := by
  have h' := forget_run h
  obtain ⟨s,hs⟩ := s
  obtain ⟨t,ht⟩ := t
  change Runs pre tail D s w out t at h'
  change ∃ α b β c u, Entry s α b ∧ Exit tail t β c ∧ w=α++u++β ∧ b++u=expand out++c
  have body (b v : List A) (hr : Runs pre tail D (.body b) v out t) :
      ∃ β c u, Exit tail t β c ∧ v=u++β ∧ b++u=expand out++c := by
    cases t with
    | «prefix» r => exact (hn (to_prefix_silent hr)).elim
    | body c => exact ⟨[],c,v,.inBody c,by simp,body_run_eq hr⟩
    | suffix r =>
      obtain ⟨u,β,hv,hb,hβ,hq⟩ := body_to_suffix hr
      exact ⟨β,[],u,.suffixPart β r hβ hq,hv,by simpa using hb⟩
  cases s with
  | «prefix» α =>
    have hn' (r : List A) : t ≠ .prefix r := by
      intro he
      rw [he] at h'
      exact hn (to_prefix_silent h')
    obtain ⟨v,hv,hr⟩ := prefix_run_outside h' hn'
    obtain ⟨β,c,u,he,hvu,hb⟩ := body [] v hr
    exact ⟨α,[],β,c,u,.prefixPart α hs.1,he,by simp [hv,hvu,List.append_assoc],hb⟩
  | body b =>
    obtain ⟨β,c,u,he,hw,hb⟩ := body b w h'
    exact ⟨[],b,β,c,u,.inBody b,he,by simpa using hw,hb⟩
  | suffix r => exact (hn (suffix_run h').1).elim

theorem run_of_shape {s t : State D pre tail} {α b β c u : List A}
    {out : List (Block A D)} (hD : 0<D)
    (he : Entry s.val α b) (hx : Exit tail t.val β c)
    (hu : b++u=expand out++c) :
    (transducer D pre tail).Run s (α++u++β) out t := by
  rcases s with ⟨src,hsrc⟩
  rcases t with ⟨dst,hdst⟩
  change Entry src α b at he
  change Exit tail dst β c at hx
  have hb : b.length<D := by
    cases he with
    | prefixPart => exact hD
    | inBody => exact hsrc
  have hbody : Runs pre tail D (.body b) (u++β) out dst := by
    cases hx with
    | inBody =>
      simpa using make_body_run hD u b c out hb hdst hu
    | suffixPart β r hβ ht =>
      simp only [List.append_nil] at hu
      exact make_body_to_suffix hD hb hu hβ ht
  have hr : Runs pre tail D src (α++u++β) out dst := by
    cases he with
    | inBody => exact hbody
    | prefixPart α hα =>
      simpa only [List.nil_append,List.append_assoc] using
        (make_prefix_run α hα).append hbody
  obtain ⟨_,h⟩ := restore_run hD hr hsrc
  exact h

theorem exists_blocks_of_dvd {w : List A} (h : D∣w.length) :
    ∃ out : List (Block A D), expand out=w := by
  obtain ⟨n,he⟩ := h
  induction n generalizing w with
  | zero =>
    have hw : w=[] := List.length_eq_zero_iff.mp (by simpa using he)
    exact ⟨[],hw.symm⟩
  | succ n ih =>
    have hl : D≤w.length := by rw [he,Nat.mul_succ]; omega
    have ht : (w.take D).length=D := by simp [Nat.min_eq_left hl]
    have hd : (w.drop D).length=D*n := by
      simp only [List.length_drop,he,Nat.mul_succ,Nat.add_sub_cancel]
    obtain ⟨out,ho⟩ := ih hd
    exact ⟨⟨w.take D,ht⟩::out,by simp only [expand_cons,ho,List.take_append_drop]⟩

private theorem suffix_core {b u c : List A} (hc : c <:+ b++u) (h : c.length ≤ u.length) :
    c <:+ u := by
  obtain ⟨v,he⟩ := hc
  have hl := congrArg List.length he
  simp only [List.length_append] at hl
  have hb : b.length≤v.length := by omega
  refine ⟨v.drop b.length,?_⟩
  have hd := congrArg (List.drop b.length) he
  rwa [List.drop_append_of_le_length hb,List.drop_left] at hd

private theorem fringe_bounds {s t : State D pre tail} {α b β c : List A}
    (he : Entry s.val α b) (hx : Exit tail t.val β c) (hD : 0<D) :
    α.length≤pre.length ∧ β.length≤tail.length ∧ c.length<D := by
  rcases s with ⟨src,hsrc⟩
  rcases t with ⟨dst,hdst⟩
  change Entry src α b at he
  change Exit tail dst β c at hx
  have hα : α.length ≤ pre.length := by
    cases he with
    | inBody => exact Nat.zero_le _
    | prefixPart =>
      have h : _ ≠ [] ∧ _ <:+ pre := hsrc
      exact h.2.length_le
  refine ⟨hα,?_⟩
  cases hx with
  | inBody => exact ⟨Nat.zero_le _,hdst⟩
  | suffixPart β r _ h =>
    refine ⟨?_,hD⟩
    rw [← h,List.length_append]
    exact Nat.le_add_right _ _

/-- Exact long-input acceptance in any cell of the finite transducer.
This is an equivalence for nonempty output **without** imposing a raw
semigroup type on the input or an output type on the emitted blocks. -/
theorem long_cell_iff {E : ℕ} {s t : State D pre tail} {w : List A} (hD : 0<D)
    (hDE : D≤E) (hp : pre.length<E) (ht : tail.length<E) (hw : 4*E<w.length) :
    (∃ out ≠ ([] : List (Block A D)), (transducer D pre tail).Run s w out t) ↔
      ∃ α b β c u, Entry s.val α b ∧ Exit tail t.val β c ∧
        w=α++u++β ∧ c <:+ u ∧ D ∣ b.length+u.length-c.length := by
  constructor
  · rintro ⟨out,hn,hr⟩
    obtain ⟨α,b,β,c,u,he,hx,hu,hbody⟩ := actual_cell_shape hr hn
    obtain ⟨hα,hβ,hc⟩ := fringe_bounds he hx hD
    have hl := congrArg List.length hu
    have hlen := congrArg List.length hbody
    simp only [List.length_append,expand_length] at hl hlen
    refine ⟨α,b,β,c,u,he,hx,hu,suffix_core ⟨expand out,hbody.symm⟩ (by omega),?_⟩
    exact ⟨out.length,by rw [hlen,Nat.add_sub_cancel,Nat.mul_comm]⟩
  · rintro ⟨α,b,β,c,u,he,hx,rfl,⟨v,rfl⟩,hmod⟩
    obtain ⟨hα,hβ,hc⟩ := fringe_bounds he hx hD
    have hh : D ∣ (b++v).length := by simpa [List.length_append,← Nat.add_assoc] using hmod
    obtain ⟨out,hout⟩ := exists_blocks_of_dvd hh
    have hne : out ≠ [] := by
      intro he
      rw [he,expand_nil] at hout
      have hl := congrArg List.length hout
      simp only [List.length_append,List.length_nil] at hw hl
      omega
    exact ⟨out,hne,run_of_shape hD he hx (by simp [hout,List.append_assoc])⟩

end P11.FixedTyping.AlignedBlocks
