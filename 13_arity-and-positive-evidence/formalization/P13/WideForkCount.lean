import P11.CFGIntervalLots

/-! The first count in the site lemma. A binary node at or above a
yield threshold contributes one. Unit nodes contribute nothing, so
arbitrarily long unit chains do not inflate the number of sites. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A}

def wideForkCount (J : ℕ) : {X : N} → Parse G X → ℕ
  | _, .leaf _ => 0
  | _, .unit _ p => wideForkCount J p
  | _, .fork _ p q => wideForkCount J p + wideForkCount J q +
      if J≤p.yield.length+q.yield.length then 1 else 0

theorem short_pieces_of_fork_count {X : N} (p : Parse G X) {J : ℕ} (hJ : 1<J) :
    p.yield.length < (wideForkCount J p+1)*J := by
  induction p with
  | leaf h => simpa only [Parse.yield,List.length_singleton,wideForkCount,Nat.zero_add,Nat.one_mul] using hJ
  | unit h p ih => exact ih
  | fork h p q ih ih' =>
    rw [Parse.yield,List.length_append,wideForkCount]
    by_cases hw : J≤p.yield.length+q.yield.length
    · rw [if_pos hw,show wideForkCount J p+wideForkCount J q+1+1=
          (wideForkCount J p+1)+(wideForkCount J q+1) by omega,Nat.add_mul]
      exact Nat.add_lt_add ih ih'
    · simp only [if_neg hw,Nat.add_zero]
      have h := Nat.mul_le_mul_right J (Nat.succ_le_succ (Nat.zero_le (wideForkCount J p+wideForkCount J q)))
      simp only [Nat.one_mul] at h
      exact lt_of_lt_of_le (Nat.lt_of_not_ge hw) h

/-- A nonempty forest of maximal whole subtrees has its total
literal length bounded by its root count plus the binary nodes
above threshold. This isolates the counting arithmetic from
how the subtrees were obtained. -/
theorem forest_width_lt {J : ℕ} (ts : List ((X : N) × Parse G X))
    (hJ : 1<J) (hne : ts≠[]) :
    (ts.map fun t => t.2.yield.length).sum <
      ((ts.map fun t => wideForkCount J t.2).sum+ts.length)*J := by
  induction ts with
  | nil => exact (hne rfl).elim
  | cons p ts ih =>
    have hp := short_pieces_of_fork_count p.2 hJ
    cases ts with
    | nil => simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
        Nat.add_zero,Nat.zero_add] using hp
    | cons q rest =>
      have hQ := ih (List.cons_ne_nil _ _)
      have h := Nat.add_lt_add hp hQ
      simp only [List.map_cons,List.sum_cons,List.length_cons] at h ⊢
      rw [←Nat.add_mul] at h
      convert h using 1
      congr 1
      omega


/-- A counted node is a real branch of the original parse, not a
shortest derivation chosen independently of that parse. -/
def Parse.isFork {X : N} (p : Parse G X) : Prop :=
  match p with
  | .fork _ _ _ => True
  | _ => False

structure WideFork {X : N} (p : Parse G X) (J : ℕ) where
  label : N
  focus : Parse G label
  ctx : ParseContext G label X
  original : ctx.plug focus=p
  branch : Parse.isFork focus
  wide : J≤focus.yield.length

namespace WideFork
variable {X : N} {p : Parse G X} {J : ℕ}

def start (w : WideFork p J) := w.ctx.prefixWord.length
def width (w : WideFork p J) := w.focus.yield.length
def stop (w : WideFork p J) := w.start+w.width

theorem stop_le (w : WideFork p J) : w.stop≤p.yield.length := by
  have he := congrArg (fun v : Parse G X => v.yield) w.original
  change (w.ctx.plug w.focus).yield=p.yield at he
  rw [w.ctx.plug_yield] at he
  have hl := congrArg List.length he
  simp only [List.length_append] at hl
  unfold stop start width
  omega

def liftUnit {Y : N} (h : G.single Y X) (w : WideFork p J) :
    WideFork (Parse.unit h p) J :=
  ⟨w.label,w.focus,.unit h w.ctx,by rw [ParseContext.plug,w.original],w.branch,w.wide⟩

def liftLeft {Y Q : N} (h : G.pair Y X Q) (q : Parse G Q) (w : WideFork p J) :
    WideFork (Parse.fork h p q) J :=
  ⟨w.label,w.focus,.left h w.ctx q,by rw [ParseContext.plug,w.original],w.branch,w.wide⟩

def liftRight {Y Q : N} (h : G.pair Y Q X) (q : Parse G Q) (w : WideFork p J) :
    WideFork (Parse.fork h q p) J :=
  ⟨w.label,w.focus,.right h q w.ctx,by rw [ParseContext.plug,w.original],w.branch,w.wide⟩

end WideFork

def wideForks (J : ℕ) : {X : N} → (p : Parse G X) → List (WideFork p J)
  | _, .leaf _ => []
  | _, .unit h p => (wideForks J p).map (WideFork.liftUnit h)
  | _, .fork h p q =>
    let below := (wideForks J p).map (WideFork.liftLeft h q) ++
      (wideForks J q).map (WideFork.liftRight h p)
    if hw : J≤p.yield.length+q.yield.length then
      ⟨_,.fork h p q,.hole,rfl,by trivial,by simpa only [Parse.yield,List.length_append] using hw⟩::below
    else below

theorem wideForks_count {X : N} (p : Parse G X) (J : ℕ) :
    (wideForks J p).length=wideForkCount J p := by
  induction p with
  | leaf => rfl
  | unit _ p ih => simpa only [wideForks,List.length_map,wideForkCount] using ih
  | fork h p q ih₁ ih₂ =>
    by_cases hw : J≤p.yield.length+q.yield.length
    · simp only [wideForks,wideForkCount,dif_pos hw,if_pos hw,List.length_cons,
        List.length_append,List.length_map,ih₁,ih₂]
    · simp only [wideForks,wideForkCount,dif_neg hw,if_neg hw,
        List.length_append,List.length_map,ih₁,ih₂,Nat.add_zero]


def WideFork.beforeOrAbove {X : N} {p : Parse G X} {J : ℕ} (u v : WideFork p J) : Prop :=
  u.stop≤v.start ∨ u.start≤v.start ∧ v.stop≤u.stop ∧ v.width<u.width

/-- The enumeration is in tree preorder. Two entries are either
disjoint and ordered, or the earlier one is a strictly wider
ancestor. The positivity of the unused sibling gives strictness. -/
theorem wideForks_pairwise {X : N} (p : Parse G X) (J : ℕ) :
    (wideForks J p).Pairwise WideFork.beforeOrAbove := by
  induction p with
  | leaf => exact .nil
  | unit h p ih =>
    apply List.pairwise_map.mpr (ih.imp ?_)
    intro a b hab
    exact hab
  | @fork X Y Z h p q ih₁ ih₂ =>
    let below := (wideForks J p).map (WideFork.liftLeft h q) ++
      (wideForks J q).map (WideFork.liftRight h p)
    have hp : 0<p.yield.length := List.length_pos_iff.mpr p.yield_ne_nil
    have hq : 0<q.yield.length := List.length_pos_iff.mpr q.yield_ne_nil
    have hBoth : below.Pairwise WideFork.beforeOrAbove := by
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr (ih₁.imp ?_),List.pairwise_map.mpr (ih₂.imp ?_),?_⟩
      · intro a b hab
        exact hab
      · intro a b hab
        unfold WideFork.beforeOrAbove WideFork.stop WideFork.start WideFork.width at *
        simp only [WideFork.liftRight,ParseContext.prefixWord,List.length_append]
        omega
      · rintro _ ha _ hb
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
        have hEnd := a.stop_le
        apply Or.inl
        change a.stop≤(p.yield++b.ctx.prefixWord).length
        rw [List.length_append]
        omega
    by_cases hw : J≤p.yield.length+q.yield.length
    · rw [wideForks,dif_pos hw]
      apply List.pairwise_cons.mpr
      refine ⟨?_,hBoth⟩
      intro b hb
      rcases List.mem_append.mp hb with hl | hr
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
        have hEnd := v.stop_le
        apply Or.inr
        simp only [WideFork.stop,WideFork.start,WideFork.width,WideFork.liftLeft,
          ParseContext.prefixWord,List.length_nil,Parse.yield,List.length_append] at *
        omega
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
        have hEnd := v.stop_le
        apply Or.inr
        simp only [WideFork.stop,WideFork.start,WideFork.width,WideFork.liftRight,
          ParseContext.prefixWord,List.length_nil,Parse.yield,List.length_append] at *
        omega
    · rw [wideForks,dif_neg hw]
      exact hBoth

/-- Any equal-width selection from the preorder is disjoint and
already in word order. -/
theorem equal_width_selection_disjoint {X : N} {p : Parse G X} {J : ℕ}
    {xs : List (WideFork p J)} (sub : xs.Sublist (wideForks J p))
    (width : ℕ) (hw : ∀ x∈xs, x.width=width) :
    xs.Pairwise (fun a b => a.stop≤b.start) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have h := List.pairwise_iff_getElem.mp (List.Pairwise.sublist sub (wideForks_pairwise p J)) i j hi hj hij
  have h1 := hw _ (List.getElem_mem hi)
  have h2 := hw _ (List.getElem_mem hj)
  rcases h with h | ⟨_,_,h⟩
  · exact h
  · omega


/-- The maximal whole subtrees in an actual interval supply the
wide-node count used in the site-selection argument. Each root
has its original reaching context, and the number of roots is
at most two per level plus one. -/
theorem interval_wide_fork_count {X : N} (p : Parse G X) {T J l r : ℕ}
    (short : ShortChoice G T) (hJ : 1<J) (hlr : l<r) (hr : r≤p.yield.length) :
    ∃ tiles : List (Located G), CutFrontier.Tiles l r tiles ∧
      (∀ x∈tiles, ∃ C : ParseContext G x.2.1 X,
        C.plug x.2.2.before=p ∧ x.1=C.prefixWord.length) ∧
      r-l < ((tiles.map fun x => wideForkCount J x.2.2.before).sum+2*p.height+1)*J := by
  open CutFrontier in
  obtain ⟨as,bs,cs,hAll,_,hTile,_⟩ :=
    between_cuts short p (base:=0) (Nat.zero_le l) hlr.le (by omega)
  let ts : List ((Y : N) × Parse G Y) := bs.map fun x => ⟨x.2.1,x.2.2.before⟩
  have hWidth := CutFrontier.Tiles.old_width hTile
  have hb : bs≠[] := by
    intro he
    rw [he] at hWidth
    change l+0=r at hWidth
    omega
  have ht : ts≠[] := by
    intro he
    exact hb (List.map_eq_nil_iff.mp he)
  have hsum := forest_width_lt ts hJ ht
  have hSp (ys : List (Located G)) :
      (CutFrontier.spelling ys false).length=(ys.map fun x => x.2.2.before.yield.length).sum := by
    induction ys with
    | nil => rfl
    | cons x xs ih =>
      simp only [CutFrontier.spelling,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact congrArg (fun v => x.2.2.before.yield.length+v) ih
  simp only [ts,List.map_map,Function.comp_def,List.length_map,←hSp] at hsum
  have hI : (CutFrontier.interior {l,r} 0 p.yield.length).card≤2 :=
    (Finset.card_filter_le _ _).trans (by
      simpa only [Finset.card_singleton] using Finset.card_insert_le l ({r} : Finset ℕ))
  have hRoots := (CutFrontier.count short {l,r} p 0).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right p.height hI) 1)
  rw [hAll] at hRoots
  simp only [List.length_append] at hRoots
  refine ⟨bs,hTile,?_,?_⟩
  · intro x hx
    have he : x∈CutFrontier.locations short {l,r} p 0 := by
      rw [hAll]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    obtain ⟨C,hC,hAdj⟩ := CutFrontier.location_focus short _ p 0 he
    exact ⟨C,hC,by simpa only [Nat.zero_add] using hAdj⟩
  · have hBS : bs.length≤2*p.height+1 := by omega
    have hle := Nat.mul_le_mul_right J
      (Nat.add_le_add_left hBS ((bs.map fun x => wideForkCount J x.2.2.before).sum))
    have hl : r-l=(CutFrontier.spelling bs false).length := by omega
    rw [hl,Nat.add_assoc]
    exact hsum.trans_le hle

end P13.OneHole
