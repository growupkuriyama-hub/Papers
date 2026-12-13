import P13.SafeWidthBound

/-! First part of Lemma 5.8: select the shortest prefix that is
both longer than the ordinary cover budget and has its value in
the safe ideal. The cuts are on the original source yield. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T]

def SafeInterval (t : PosWord A →ₙ* T) (C : Tests T) (p : Parse G X) (l r : ℕ) : Prop :=
  ∃ e ∈ safeIdeal C, extendTyping t
    (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)=(e : WithOne T)

structure SafePrefix (t : PosWord A →ₙ* T) (C : Tests T) (p : Parse G X)
    (H l r : ℕ) where
  atCut : ℕ
  long : l+H<atCut
  fit : atCut≤r
  safe : SafeInterval t C p l atCut
  first : ∀ k<atCut, l+H<k → ¬SafeInterval t C p l k

theorem SafePrefix.exists_of_some (t : PosWord A →ₙ* T) (C : Tests T) (p : Parse G X)
    {H l r : ℕ} (h : ∃ k≤r, l+H<k ∧ SafeInterval t C p l k) :
    Nonempty (SafePrefix t C p H l r) := by
  classical
  obtain ⟨hFit,hLen,hSafe⟩ := Nat.find_spec h
  refine ⟨⟨Nat.find h,hLen,hFit,hSafe,?_⟩⟩
  intro k hlt hlong hsafe
  have hh : k≤r := hlt.le.trans hFit
  exact (Nat.not_le_of_gt hlt) (Nat.find_min' h ⟨hh,hlong,hsafe⟩)

inductive SafePrefixChain (t : PosWord A →ₙ* T) (C : Tests T) (p : Parse G X)
    (H : ℕ) : ℕ → ℕ → Type _ where
  | rem {l r : ℕ} (fit : l≤r) (stopped : ¬∃ k≤r, l+H<k ∧ SafeInterval t C p l k) :
      SafePrefixChain t C p H l r
  | next {l r : ℕ} (first : SafePrefix t C p H l r)
      (tail : SafePrefixChain t C p H first.atCut r) : SafePrefixChain t C p H l r

theorem safe_prefix_chain (t : PosWord A →ₙ* T) (C : Tests T) (p : Parse G X)
    {H l r : ℕ} (h : l≤r) : Nonempty (SafePrefixChain t C p H l r) := by
  classical
  generalize hlen : r-l=m
  induction m using Nat.strong_induction_on generalizing l with
  | h m ih =>
    by_cases hAny : ∃ k≤r, l+H<k ∧ SafeInterval t C p l k
    · obtain ⟨w⟩ := SafePrefix.exists_of_some t C p hAny
      have hsmall : r-w.atCut<m := by have hx := w.long; have hy := w.fit; omega
      obtain ⟨tail⟩ := ih _ hsmall w.fit rfl
      exact ⟨.next w tail⟩
    · exact ⟨.rem h hAny⟩

namespace SafePrefixChain

variable {t : PosWord A →ₙ* T} {C : Tests T} {H : ℕ}

def count {l r : ℕ} : SafePrefixChain t C p H l r→ℕ
  | .rem _ _ => 0
  | .next _ tail => tail.count+1

theorem designated {τ l r : ℕ} (v : SafePrefixChain t C p ((2*p.height+1)*τ) l r)
    (short : ShortChoice G τ) (hr : r≤p.yield.length) :
    ∃ ds : List (DesignatedFactor p), ds.length=v.count ∧
      ds.Pairwise (fun a b => a.hi≤b.lo) ∧ (∀ w∈ds, l≤w.lo ∧ w.hi≤r) ∧
      ∀ w∈ds, ∃ e∈safeIdeal C, (w.block.colours t).1=(e : WithOne T) := by
  induction v with
  | rem h hStop => simp only [count]; exact ⟨[],rfl,List.Pairwise.nil,by simp,by simp⟩
  | @next l r w tail ih =>
    have hl := w.long
    have hf := w.fit
    have hlr : (2*p.height+1)*τ<w.atCut-l := by omega
    obtain ⟨b⟩ := ShortBlock.nonempty_of_long_interval p short (hf.trans hr) hlr
    obtain ⟨ds,hLen,hOrd,hIn,hSafe⟩ := ih hr
    let s : DesignatedFactor p := ⟨l,w.atCut,b⟩
    refine ⟨s::ds,by simp only [count,List.length_cons,hLen],
      List.pairwise_cons.mpr ⟨fun a ha => (hIn a ha).1,hOrd⟩,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with he | hh
      · subst a; exact ⟨le_rfl,hf⟩
      · exact ⟨(show l≤w.atCut by omega).trans (hIn a hh).1,(hIn a hh).2⟩
    · intro a ha
      rcases List.mem_cons.mp ha with he | hh
      · subst a; exact w.safe
      · exact hSafe a hh


/-- Only constantly many greedy cuts can occur in a slot with
no test-preserving ordinary shortening. -/
theorem count_bound [Fintype T] {τ l r : ℕ}
    (v : SafePrefixChain t C p ((2*p.height+1)*τ) l r)
    (short : ShortChoice G τ) (hr : r≤p.yield.length)
    (P : Set T) (hP : P∈C)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p l r,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      r-l≤d.factor.length) :
    v.count<homogeneousBudget ((Fintype.card T+1)^2) (2*(Fintype.card T).factorial+2) := by
  obtain ⟨ds,hlen,horder,hSpan,hSafe⟩ := v.designated short hr
  exact hlen ▸ safe_width_bound t C P hP hr hOld hMinimal ds horder hSpan hSafe

end SafePrefixChain
end P13.OneHole
