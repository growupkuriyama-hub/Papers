import P13.MCFGSpans

/-! Numeric positions from the shared span sequence. There is one
ordered family of half-open intervals in the original word and one
in the materialized word. Interleaving child components causes no
ambiguity: an interval belongs to its span, not to a whole child. -/
namespace P13.MCFG.Span

variable {A : Type*}

def positions (revised : Bool) : ℕ → List (Span A) → List (ℕ×Span A)
  | _, [] => []
  | base, x::xs => (base,x)::positions revised (base+(x.word revised).length) xs

theorem positions_keep_order (revised : Bool) (base : ℕ) (xs : List (Span A)) :
    (positions revised base xs).map Prod.snd=xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons a as ih => simp only [positions,List.map_cons,ih]

theorem positions_split {revised : Bool} {base k : ℕ} {xs : List (Span A)} {s : Span A}
    (h : (k,s)∈positions revised base xs) :
    ∃ pre post, xs=pre++s::post ∧ k=base+(render revised pre).length := by
  induction xs generalizing base with
  | nil => simp [positions] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with hh | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp hh
      exact ⟨[],xs,rfl,by simp [render]⟩
    · obtain ⟨pre,post,he,hk⟩ := ih hm
      refine ⟨x::pre,post,by rw [List.cons_append,he],?_⟩
      change k=base+(x.word revised*render revised pre).length
      rw [FreeMonoid.length_mul,←Nat.add_assoc]
      exact hk

theorem positions_nonoverlap (revised : Bool) (base : ℕ) (xs : List (Span A)) :
    (positions revised base xs).Pairwise
      (fun x y => x.1+(x.2.word revised).length≤y.1) := by
  induction xs generalizing base with
  | nil => exact .nil
  | cons x xs ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih _⟩
    rintro ⟨k,s⟩ hs
    obtain ⟨pre,post,_,he⟩ := positions_split hs
    change base+(x.word revised).length≤k
    rw [he]
    exact Nat.le_add_right _ _

theorem positions_interval {revised : Bool} {xs : List (Span A)} {k : ℕ} {s : Span A}
    (h : (k,s)∈positions revised 0 xs) :
    0<(s.word revised).length ∧
    k+(s.word revised).length≤(render revised xs).length ∧
    ((render revised xs).toList.drop k).take (s.word revised).length=(s.word revised).toList := by
  obtain ⟨pre,post,he,hk⟩ := positions_split h
  simp only [Nat.zero_add] at hk
  rw [he,render_append,hk]
  refine ⟨word_positive revised s,?_,?_⟩
  · change (render revised pre).length+(s.word revised).length ≤
      (render revised pre*(s.word revised*render revised post)).length
    simp only [FreeMonoid.length_mul]
    omega
  · change (((render revised pre)*(s.word revised*render revised post)).toList.drop
      (render revised pre).length).take (s.word revised).length=(s.word revised).toList
    simp only [FreeMonoid.toList_mul]
    rw [List.drop_left' (show (render revised pre).toList.length=(render revised pre).length from rfl),
      List.take_left' (show (s.word revised).toList.length=(s.word revised).length from rfl)]

end P13.MCFG.Span

namespace P13.MCFG.Overlay.Aligned

open P11.FixedTyping

universe u v
variable {A : Type u} {N : Type v} {G : Grammar A N} {X : N}
variable {t : Tree G X} {o : Overlay G X}

theorem original_intervals (h : Aligned G t o) (P : ShortPlan G)
    (path : List ℕ) (i : Fin (G.fan X)) {k : ℕ} {s : Span A}
    (hs : (k,s)∈Span.positions false 0 (h.compile P path i)) :
    0<(s.word false).length ∧ k+(s.word false).length≤(t.eval i).val.length ∧
      ((t.eval i).val.toList.drop k).take (s.word false).length=(s.word false).toList := by
  simpa only [h.render_original] using Span.positions_interval hs

theorem revised_intervals (h : Aligned G t o) (P : ShortPlan G)
    (path : List ℕ) (i : Fin (G.fan X)) {k : ℕ} {s : Span A}
    (hs : (k,s)∈Span.positions true 0 (h.compile P path i)) :
    0<(s.word true).length ∧ k+(s.word true).length≤((o.material P).eval i).val.length ∧
      (((o.material P).eval i).val.toList.drop k).take (s.word true).length=(s.word true).toList := by
  simpa only [h.render_material] using Span.positions_interval hs

end P13.MCFG.Overlay.Aligned
