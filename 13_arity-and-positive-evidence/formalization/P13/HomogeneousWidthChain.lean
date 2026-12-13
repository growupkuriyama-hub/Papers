import P13.ShorteningTape
import P13.OrderedRamsey

/-! Convert homogeneous pairs of ordered cut indices into the
literal adjacent aligned short-change chain used by Lemma 5.7. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T]

namespace ShorteningTape
variable {n : ℕ} (q : ShorteningTape p n)

theorem walk_before_safe (t : PosWord A →ₙ* T) (C : Tests T)
    (hSafe : ∀ i (hi : i<n), ∃ e∈safeIdeal C, ((q.block i hi).colours t).1=(e : WithOne T))
    {i j : ℕ} (h : i<j) (hj : j≤n) :
    ∃ e∈safeIdeal C, (q.walk t i (j-i)).1=(e : WithOne T) := by
  have hi : i<n := h.trans_le hj
  obtain ⟨e,he,heq⟩ := hSafe i hi
  have hCut := q.walk_splits t (i:=i) (j:=i+1) (k:=j) (Nat.le_succ _) h
  rw [Nat.add_sub_cancel_left,q.colour_one t i hi] at hCut
  rw [hCut]
  simp only [Prod.mul_def,heq]
  generalize (q.walk t (i+1) (j-(i+1))).1=z
  induction z using WithOne.recOneCoe with
  | one => exact ⟨e,he,mul_one _⟩
  | coe z => exact ⟨e*z,safe_right he,WithOne.coe_mul _ _ |>.symm⟩

theorem extract_chain (t : PosWord A →ₙ* T) (e f : T)
    (i : ℕ) (is : List ℕ) (hi : i≤n)
    (hs : ∀ j∈is, j≤n)
    (hord : (i::is).Pairwise (·<·))
    (hColour : (i::is).Pairwise (fun i j => q.walk t i (j-i)=((e : WithOne T),(f : WithOne T)))) :
    ∃ v : ShortChain p (q.cut i) (q.cut (is.getLastD i)) is.length, v.homogeneous t e f := by
  induction is generalizing i with
  | nil => exact ⟨.nil _,True.intro⟩
  | cons j is ih =>
    obtain ⟨hij,ho⟩ := List.pairwise_cons.mp hord
    obtain ⟨hc,hc'⟩ := List.pairwise_cons.mp hColour
    have hj := hs j List.mem_cons_self
    obtain ⟨b,hb⟩ := q.block_for_interval t (hij _ List.mem_cons_self) hj
    obtain ⟨tail,ht⟩ := ih j hj (fun k hk => hs k (List.mem_cons_of_mem _ hk)) ho hc'
    have hColour' := hb.trans (hc _ List.mem_cons_self)
    have hEnd : (j::is).getLastD i=is.getLastD j := by cases is <;> rfl
    rw [hEnd]
    exact ⟨.cons b tail,congrArg Prod.fst hColour',congrArg Prod.snd hColour',ht⟩

end ShorteningTape
end P13.OneHole
