import P11.LocalPeriodFramedSites
import P11.CFGDenseSentinels
import Mathlib.Data.List.FinRange

/-! Group actual long-lot occurrences by nonterminal, original
type and phase. The group retains order and disjoint rounded spans. -/

namespace P11.FixedTyping.LocalPeriod

theorem dense_filter {B C : Type*} [Fintype C] [DecidableEq C]
    (key : B → C) (xs : List B) (h : xs≠[]) :
    ∃ c : C, let ys := xs.filter (fun b => decide (key b=c))
      ys≠[] ∧ xs.length≤ys.length*Fintype.card C := by
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil xs h
  letI : Nonempty C := ⟨key x⟩
  have hp : 0<(xs.map key).length := by
    rw [List.length_map]
    exact List.length_pos_of_ne_nil h
  obtain ⟨c,hc,hd⟩ := BinaryCFG.some_label_dense (xs.map key) hp
  have he : (xs.map key).count c=(xs.filter (fun b => decide (key b=c))).length := by
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    apply congrArg List.length
    apply congrArg (fun f : B → Bool => xs.filter f)
    funext b
    change (key b == c) = decide (key b=c)
    by_cases hEq : key b=c
    · simp [hEq]
    · have hB : (key b == c)=false := by
        cases hh : (key b==c)
        · rfl
        · exact (hEq (beq_iff_eq.mp hh)).elim
      simp [hB,hEq]
  rw [he] at hc hd
  exact ⟨c,List.ne_nil_of_length_pos hc,by rwa [List.length_map] at hd⟩

open BinaryCFG

variable {N A M : Type*} [Monoid M] {G : BinaryCFG N A} {X : N}
variable {p : Parse G X} {a : List A} {copies base : ℕ}

structure Packet (p : Parse G X) (a : List A) (copies base : ℕ) where
  label : N
  frame : FramedSite p label a copies base

namespace Packet

def key (s : FreeMonoid A →* M) (ha : 0<a.length) (v : Packet p a copies base) :
    N × M × Fin a.length :=
  (v.label,s (FreeMonoid.ofList v.frame.site.before.yield),
    ⟨v.frame.offset%a.length,Nat.mod_lt _ ha⟩)

def relabel (v : Packet p a copies base) {Y : N} (h : v.label=Y) :
    FramedSite p Y a copies base := h ▸ v.frame

theorem relabel_lo (v : Packet p a copies base) {Y : N} (h : v.label=Y) :
    (v.relabel h).lo=v.frame.lo := by cases h; rfl

theorem relabel_hi (v : Packet p a copies base) {Y : N} (h : v.label=Y) :
    (v.relabel h).hi=v.frame.hi := by cases h; rfl

theorem relabel_type (v : Packet p a copies base) {Y : N} (h : v.label=Y)
    (s : FreeMonoid A →* M) :
    s (FreeMonoid.ofList (v.relabel h).site.before.yield)=s (FreeMonoid.ofList v.frame.site.before.yield) := by
  cases h
  rfl

theorem relabel_width (v : Packet p a copies base) {Y : N} (h : v.label=Y) :
    (v.relabel h).width=v.frame.width := by cases h; rfl

theorem relabel_offset (v : Packet p a copies base) {Y : N} (h : v.label=Y) :
    (v.relabel h).offset=v.frame.offset := by cases h; rfl

/-- A positive fraction of the actual disjoint long-lot occurrences
share every grouping coordinate. Every proposed replacement at this
label induces one common aligned word, not merely a common type. -/
theorem dense_shared_frames [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (s : FreeMonoid A →* M) (ha : 0<a.length) (hp : p.typedShortest s)
    (xs : List (Packet p a copies base)) (hn : xs≠[])
    (hdis : xs.Pairwise (fun v w => v.frame.hi≤w.frame.lo)) :
    ∃ (Y : N) (g : List (FramedSite p Y a copies base)),
      g≠[] ∧ xs.length≤g.length*(Fintype.card N*Fintype.card M*a.length) ∧
      g.Pairwise (fun v w => v.hi≤w.lo) ∧
      (∀ v ∈ g, ∃ w ∈ xs, v.width=w.frame.width) ∧
      (∀ v ∈ g, ∀ w ∈ g, v.width=w.width ∧ v.offset%a.length=w.offset%a.length) ∧
      ∀ v ∈ g, ∀ w ∈ g, ∀ q : Parse G Y, v.replacement q=w.replacement q := by
  obtain ⟨k,hne,hcard⟩ := dense_filter (key s ha) xs hn
  let chosen := xs.filter (fun b => decide (key s ha b=k))
  have hkey (u : {x // x∈chosen}) : key s ha u.val=k := by
    have hh := (List.mem_filter.mp u.property).2
    exact of_decide_eq_true hh
  let labelEq (v : {x // x∈chosen}) : v.val.label=k.1 := congrArg Prod.fst (hkey v)
  let asFrame (v : {x // x∈chosen}) : FramedSite p k.1 a copies base := v.val.relabel (labelEq v)
  let g := chosen.attach.map asFrame
  have hglen : g.length=chosen.length := by simp [g]
  have hgn : g≠[] := fun hh => hne (List.length_eq_zero_iff.mp (hglen.symm.trans (by simp [hh])))
  refine ⟨k.1,g,hgn,?_,?_,?_,?_,?_⟩
  · rw [hglen]
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc] using hcard
  · have hg : g.map (fun v => (v.lo,v.hi)) = chosen.map (fun v => (v.frame.lo,v.frame.hi)) := by
      simp only [g,List.map_map]
      have he : (fun v : {x // x∈chosen} => ((asFrame v).lo,(asFrame v).hi)) =
          fun v => (v.val.frame.lo,v.val.frame.hi) := by
        funext v
        simp only [asFrame,relabel_lo,relabel_hi]
      rw [Function.comp_def, he]
      simp
    have hc : chosen.Pairwise (fun v w => v.frame.hi≤w.frame.lo) := hdis.filter _
    change List.Pairwise (fun v w => v.hi≤w.lo) g
    have hh : (g.map (fun v => (v.lo,v.hi))).Pairwise (fun (v : ℕ×ℕ) w => v.2≤w.1) := by
      rw [hg,List.pairwise_map]
      exact hc
    rwa [List.pairwise_map] at hh
  · intro v hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    refine ⟨v'.val,(List.mem_filter.mp v'.property).1,?_⟩
    exact relabel_width _ _
  · intro v hv w hw
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w',_,rfl⟩ := List.mem_map.mp hw
    constructor
    · apply BatchSite.width_eq_of_typed_key _ hp
      simp only [asFrame,relabel_type]
      exact (congrArg (fun t : N×M×Fin a.length => t.2.1) (hkey v')).trans
        (congrArg (fun t : N×M×Fin a.length => t.2.1) (hkey w')).symm
    · simp only [asFrame,relabel_offset]
      exact (congrArg (fun t : N×M×Fin a.length => t.2.2.val) (hkey v')).trans
        (congrArg (fun t : N×M×Fin a.length => t.2.2.val) (hkey w')).symm
  · intro v hv w hw q
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w',_,rfl⟩ := List.mem_map.mp hw
    apply FramedSite.replacement_eq _ _ s hp
    · simp only [asFrame,relabel_type]
      exact (congrArg (fun t : N×M×Fin a.length => t.2.1) (hkey v')).trans
        (congrArg (fun t : N×M×Fin a.length => t.2.1) (hkey w')).symm
    · simp only [asFrame,relabel_offset]
      exact (congrArg (fun t : N×M×Fin a.length => t.2.2.val) (hkey v')).trans
        (congrArg (fun t : N×M×Fin a.length => t.2.2.val) (hkey w')).symm

end Packet

/-- Split an initial power into the requested number of disjoint
aligned lots and pack one actual framed occurrence per lot. -/
theorem aligned_lot_packets {T J n lot : ℕ} (short : ShortChoice G T)
    (p : Parse G X) (a pre post : List A) (copies : ℕ)
    (hp : p.yield=pre++powerWord a copies++post) (ha : 0<a.length)
    (hfit : n*lot≤copies) (hJ : 0<J) (hsize : (2*p.height+1)*J<lot*a.length) :
    ∃ xs : List (Packet p a copies pre.length),
      xs.length=n ∧ xs.Pairwise (fun v w => v.frame.hi≤w.frame.lo) ∧
      ∀ v ∈ xs, J<v.frame.width ∧ v.frame.width≤2*J := by
  classical
  let span := lot*a.length
  have hpacket (i : Fin n) : ∃ z : Packet p a copies pre.length,
      pre.length+i.val*span≤z.frame.lo ∧ z.frame.hi≤pre.length+(i.val+1)*span ∧
      J<z.frame.width ∧ z.frame.width≤2*J := by
    have h₁ : (i.val*span)%a.length=0 := by
      rw [show i.val*span=(i.val*lot)*a.length by simp [span,Nat.mul_assoc],Nat.mul_mod_left]
    have h₂ : ((i.val+1)*span)%a.length=0 := by
      rw [show (i.val+1)*span=((i.val+1)*lot)*a.length by simp [span,Nat.mul_assoc],Nat.mul_mod_left]
    have hU : (i.val+1)*span≤(powerWord a copies).length := by
      have hcopy := (Nat.mul_le_mul_right lot i.isLt).trans hfit
      rw [powerWord_length,show (i.val+1)*span=((i.val+1)*lot)*a.length by simp [span,Nat.mul_assoc]]
      exact Nat.mul_le_mul_right _ hcopy
    have hW : (2*p.height+1)*J < (i.val+1)*span-i.val*span := by
      rw [show (i.val+1)*span=i.val*span+span by rw [Nat.add_mul,Nat.one_mul]]
      omega
    obtain ⟨Y,z,hlo,hhi,hlo',hhi'⟩ := exists_framed_in_lot short p a pre post copies hp ha
        h₁ h₂ hU hJ hW
    exact ⟨⟨Y,z⟩,hlo,hhi,hlo',hhi'⟩
  choose z hz using hpacket
  refine ⟨(List.finRange n).map z,by simp,?_,?_⟩
  · rw [List.pairwise_map]
    apply (List.pairwise_lt_finRange n).imp
    intro i j hij
    have he := Nat.mul_le_mul_right span (Nat.succ_le_of_lt hij)
    exact (hz i).2.1.trans ((Nat.add_le_add_left he pre.length).trans (hz j).1)
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact (hz i).2.2

/-- Ordered disjoint lots give a dense homogeneous family of sites.
Every alternative supplied at the common label uses the same literal
framed spelling, at every site in the family. -/
theorem aligned_lot_group [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {T J n lot : ℕ} (short : ShortChoice G T) (s : FreeMonoid A →* M)
    (p : Parse G X) (a pre post : List A) (copies : ℕ)
    (hp : p.yield=pre++powerWord a copies++post) (hmin : p.typedShortest s)
    (ha : 0<a.length) (hn : 0<n) (hfit : n*lot≤copies)
    (hJ : 0<J) (hsize : (2*p.height+1)*J<lot*a.length) :
    ∃ (Y : N) (g : List (FramedSite p Y a copies pre.length)),
      g≠[] ∧ n≤g.length*(Fintype.card N*Fintype.card M*a.length) ∧
      g.Pairwise (fun v w => v.hi≤w.lo) ∧
      (∀ v ∈ g, J<v.width ∧ v.width≤2*J) ∧
      (∀ v ∈ g, ∀ w ∈ g, v.width=w.width ∧ v.offset%a.length=w.offset%a.length) ∧
      ∀ v ∈ g, ∀ w ∈ g, ∀ q : Parse G Y, v.replacement q=w.replacement q := by
  obtain ⟨xs,hx,hd,hw⟩ := aligned_lot_packets short p a pre post copies hp ha hfit hJ hsize
  have hne' : xs≠[] := fun h => by simp [h] at hx; omega
  obtain ⟨Y,g,hne,hcard,hpair,hws,hkey,hrep⟩ := Packet.dense_shared_frames s ha hmin xs hne' hd
  refine ⟨Y,g,hne,hx ▸ hcard,hpair,?_,hkey,hrep⟩
  intro v hv
  obtain ⟨w,hm,he⟩ := hws v hv
  rw [he]
  exact hw w hm

end P11.FixedTyping.LocalPeriod
