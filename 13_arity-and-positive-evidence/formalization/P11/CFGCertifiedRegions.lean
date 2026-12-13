import P11.CFGCertifiedTiles
import P11.LocalPeriodAlignedInterior

/-! Local replacement pieces may be prepared separately from the
same original parse. Each unchanged piece has its exact source
spelling; an ordinarily shortened piece has a local bound even if
many other intervals are prepared in the same source. -/

namespace P11.FixedTyping.BinaryCFG.CutFrontier

variable {N A : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}

structure Region (p : Parse G X) (lo hi : ℕ) where
  slots : List (Located G)
  tiles : Tiles lo hi slots
  witnessed : ∀ x∈slots, Witnessed p 0 x

namespace Region

def word {lo hi : ℕ} (r : Region p lo hi) (b : Bool) : List A := spelling r.slots b

theorem width {lo hi : ℕ} (r : Region p lo hi) : lo+(r.word false).length=hi :=
  r.tiles.old_width

def empty (p : Parse G X) (i : ℕ) : Region p i i :=
  ⟨[],rfl,by simp⟩

def concat {l m r : ℕ} (a : Region p l m) (b : Region p m r) : Region p l r where
  slots := a.slots ++ b.slots
  tiles := a.tiles.append b.tiles
  witnessed x hx := (List.mem_append.mp hx).elim (a.witnessed x) (b.witnessed x)

@[simp] theorem concat_word {l m r : ℕ} (a : Region p l m) (b : Region p m r)
    (pick : Bool) : (a.concat b).word pick=a.word pick++b.word pick :=
  List.flatMap_append

/-- Any literal interval of the original word has an independently
shortenable exact tiling, with at most two boundary paths. -/
theorem exists_short {T l r : ℕ} (short : ShortChoice G T) (p : Parse G X)
    (hlr : l≤r) (hr : r≤p.yield.length) :
    ∃ a : Region p l r,
      a.word false=LocalPeriod.slice p.yield l (r-l) ∧
      (a.word true).length≤(2*p.height+1)*T := by
  have hr' : r≤0+p.yield.length := by simpa only [Nat.zero_add] using hr
  obtain ⟨ls,ms,rs,hSplit,hL,hM,hR⟩ := between_cuts short p (Nat.zero_le l) hlr hr'
  let a : Region p l r := ⟨ms,hM,fun x hx => locations_witnessed short {l,r} p 0 x (by
    rw [hSplit]
    exact List.mem_append_left _ (List.mem_append_right _ hx))⟩
  have hOld : p.yield=spelling ls false++spelling ms false++spelling rs false := by
    rw [← replay_old short ({l,r} : Finset ℕ) p 0,replay_yield,hSplit]
    simp only [spelling,List.flatMap_append]
  have hLL := hL.old_width
  have hMM := hM.old_width
  simp only [Nat.zero_add] at hLL
  have hWidth : r-l=(spelling ms false).length := by omega
  refine ⟨a,?_,?_⟩
  · change spelling ms false = _
    rw [hWidth,←hLL,hOld,LocalPeriod.slice,List.append_assoc,List.drop_left,List.take_left]
  · have hf : ((locations short {l,r} p 0).filter (within l r))=ms := by
      rw [hSplit]
      exact filter_exact_middle hL hM hR
    have hskip : ∀ c∈({l,r} : Finset ℕ), c≤l ∨ r≤c := by
      intro c hc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> omega
    simpa only [hf,a,word] using bound_selected_piece short {l,r} p (base:=0) hlr
      (by simp) (by simp) hskip

/-- A specified occurrence, not merely its type, serves as the
alternative of its full raw interval. -/
def atSite {Y : N} (v : BatchSite p Y) (alt : Parse G Y) :
    Region p v.context.prefixWord.length (v.context.prefixWord.length+v.before.yield.length) where
  slots := [v.location alt 0]
  tiles := by exact ⟨by simp [BatchSite.location],rfl⟩
  witnessed x hx := by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨v.context,v.original,rfl⟩

theorem atSite_word {Y : N} (v : BatchSite p Y) (alt : Parse G Y)
    (b : Bool) : (atSite v alt).word b = if b then alt.yield else v.before.yield := by
  cases b <;> simp [atSite,word,spelling,BatchSite.location,Slot.word,Swap.choose]

end Region

/-- A run of separately certified regions whose choices have
already been specified. Adjacent regions may use different modes. -/
inductive Recipe (p : Parse G X) : ℕ → ℕ → Type _ where
  | empty (i : ℕ) : Recipe p i i
  | add {l m r : ℕ} : Region p l m → Bool → Recipe p m r → Recipe p l r

namespace Recipe

def groups : {l r : ℕ} → Recipe p l r → List (List (Located G))
  | _, _, .empty _ => []
  | _, _, .add r _ rs => r.slots::rs.groups

def word : {l r : ℕ} → Recipe p l r → List A
  | _, _, .empty _ => []
  | _, _, .add r sel rs => r.word sel ++ rs.word

def run : {l m r : ℕ} → Recipe p l m → Recipe p m r → Recipe p l r
  | _, _, _, .empty _, b => b
  | _, _, _, .add r sel rs, b => .add r sel (rs.run b)

@[simp] theorem word_run {l m r : ℕ} (a : Recipe p l m) (b : Recipe p m r) :
    (a.run b).word=a.word++b.word := by
  induction a with
  | empty => rfl
  | add x pick xr ih => simp only [run,word,ih,List.append_assoc]

def chooseAt : {l r : ℕ} → Recipe p l r → ℕ → Bool
  | _, _, .empty _, _ => false
  | _, _, @Recipe.add _ _ _ _ _ _ k _ _ b rest, i =>
    if i < k then b else rest.chooseAt i

theorem tiles {l r : ℕ} (a : Recipe p l r) : Tiles l r a.groups.flatten := by
  induction a with
  | empty => rfl
  | add r b rs ih => exact r.tiles.append ih

theorem witness {l r : ℕ} (a : Recipe p l r) :
    ∀ x ∈ a.groups.flatten, Witnessed p 0 x := by
  induction a with
  | empty => simp [groups]
  | add r b rs ih =>
    intro x hx
    exact (List.mem_append.mp hx).elim (r.witnessed x) (ih x)

theorem renders {l r : ℕ} (a : Recipe p l r) :
    a.groups.flatten.flatMap (fun x => x.2.word (a.chooseAt x.1))=a.word := by
  induction a with
  | empty => rfl
  | @add l m r u pick us ih =>
    simp only [groups,List.flatten_cons,List.flatMap_append,word]
    congr 1
    · apply spelling_eq_of_selection
      intro x hx
      have h₁ := (u.tiles.mem hx).2
      have hp := x.width_pos
      exact if_pos (by omega)
    · rw [←ih]
      apply List.flatMap_congr
      intro x hx
      have h₁ := (us.tiles.mem hx).1
      exact congrArg _ (if_neg (by omega : ¬ x.1<m))

theorem accepted (a : Recipe p 0 p.yield.length) (hX : X ∈ G.initial) :
    FreeMonoid.ofList a.word ∈ G.lang := by
  have h : Tiles 0 (0+p.yield.length) a.groups.flatten := by simpa only [Nat.zero_add] using a.tiles
  obtain ⟨q,hq⟩ := replay_witnessed_tiles p 0 h a.witness a.chooseAt
  rw [a.renders] at hq
  rw [←hq]
  exact q.mem_lang hX

end Recipe
end P11.FixedTyping.BinaryCFG.CutFrontier
