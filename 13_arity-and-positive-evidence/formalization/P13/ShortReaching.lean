import P11.CFGMarkCompile

/-! The simple reaching-path part of the one-hole context cost.
Choose the shortest path in edges, remove any repeated nonterminal,
then independently replace the frozen siblings by short yields. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {Y : N}

namespace Reaching

def depth : {X : N} → ParseContext G Y X → ℕ
  | _,.hole => 0
  | _,.unit _ c => depth c+1
  | _,.left _ c _ => depth c+1
  | _,.right _ _ c => depth c+1

def labels : {X : N} → ParseContext G Y X → List N
  | _,.hole => [Y]
  | X,.unit _ c => X::labels c
  | X,.left _ c _ => X::labels c
  | X,.right _ _ c => X::labels c

theorem labels_length {X : N} (C : ParseContext G Y X) :
    (labels C).length=depth C+1 := by
  induction C <;> simp [labels,depth, *]

theorem suffix {X Z : N} (C : ParseContext G Y X) (h : Z∈labels C) :
    ∃ D : ParseContext G Y Z, depth D≤depth C := by
  induction C with
  | hole => rcases List.mem_singleton.mp h with rfl; exact ⟨.hole,le_rfl⟩
  | unit hR c ih =>
    rcases List.mem_cons.mp h with rfl | hz
    · exact ⟨.unit hR c,le_rfl⟩
    · obtain ⟨D,hd⟩ := ih hz
      exact ⟨D,hd.trans (Nat.le_add_right _ _)⟩
  | left hR c q ih =>
    rcases List.mem_cons.mp h with rfl | hz
    · exact ⟨.left hR c q,le_rfl⟩
    · obtain ⟨D,hd⟩ := ih hz
      exact ⟨D,hd.trans (Nat.le_add_right _ _)⟩
  | right hR q c ih =>
    rcases List.mem_cons.mp h with rfl | hz
    · exact ⟨.right hR q c,le_rfl⟩
    · obtain ⟨D,hd⟩ := ih hz
      exact ⟨D,hd.trans (Nat.le_add_right _ _)⟩

theorem repeated_shorter {X : N} (C : ParseContext G Y X) (h : ¬(labels C).Nodup) :
    ∃ D : ParseContext G Y X, depth D<depth C := by
  classical
  induction C with
  | hole => exact (h (List.nodup_singleton _)).elim
  | @unit X Z hR c ih =>
    by_cases hx : X∈labels c
    · obtain ⟨D,hd⟩ := suffix c hx
      exact ⟨D,Nat.lt_succ_of_le hd⟩
    · obtain ⟨D,hd⟩ := ih (fun hN => h (List.nodup_cons.mpr ⟨hx,hN⟩))
      exact ⟨.unit hR D,Nat.succ_lt_succ hd⟩
  | @left X Z V hR c q ih =>
    by_cases hx : X∈labels c
    · obtain ⟨D,hd⟩ := suffix c hx
      exact ⟨D,Nat.lt_succ_of_le hd⟩
    · obtain ⟨D,hd⟩ := ih (fun hN => h (List.nodup_cons.mpr ⟨hx,hN⟩))
      exact ⟨.left hR D q,Nat.succ_lt_succ hd⟩
  | @right X Z V hR q c ih =>
    by_cases hx : X∈labels c
    · obtain ⟨D,hd⟩ := suffix c hx
      exact ⟨D,Nat.lt_succ_of_le hd⟩
    · obtain ⟨D,hd⟩ := ih (fun hN => h (List.nodup_cons.mpr ⟨hx,hN⟩))
      exact ⟨.right hR q D,Nat.succ_lt_succ hd⟩

def shortSiblings (pick : ShortChoice G T) : {X : N} → ParseContext G Y X → ParseContext G Y X
  | _,.hole => .hole
  | _,.unit h c => .unit h (shortSiblings pick c)
  | _,.left h c q => .left h (shortSiblings pick c) (pick q).val
  | _,.right h q c => .right h (pick q).val (shortSiblings pick c)

theorem shortSiblings_cost {X : N} (C : ParseContext G Y X) (pick : ShortChoice G T) :
    (shortSiblings pick C).prefixWord.length+(shortSiblings pick C).suffixWord.length≤depth C*T := by
  induction C with
  | hole => simp [shortSiblings,depth,ParseContext.prefixWord,ParseContext.suffixWord]
  | unit _ c ih =>
    exact ih.trans (by simp only [depth,Nat.add_mul,Nat.one_mul]; omega)
  | left _ c q ih =>
    have hq := (pick q).property
    simp only [shortSiblings,ParseContext.prefixWord,ParseContext.suffixWord,
      List.length_append,depth,Nat.add_mul,Nat.one_mul]
    omega
  | right _ q c ih =>
    have hq := (pick q).property
    simp only [shortSiblings,ParseContext.prefixWord,ParseContext.suffixWord,
      List.length_append,depth,Nat.add_mul,Nat.one_mul]
    omega

theorem simple_short_context [Fintype N] {X : N} (C : ParseContext G Y X) (pick : ShortChoice G T) :
    ∃ D : ParseContext G Y X,
      D.prefixWord.length+D.suffixWord.length≤Fintype.card N*T := by
  classical
  let hasDepth (n : ℕ) := ∃ D : ParseContext G Y X, depth D=n
  have ex : ∃ n, hasDepth n := ⟨depth C,C,rfl⟩
  obtain ⟨D,hd⟩ := Nat.find_spec ex
  have hN : (labels D).Nodup := by
    by_contra h
    obtain ⟨D',hD'⟩ := repeated_shorter D h
    have hmin := Nat.find_min' ex ⟨D',rfl⟩
    omega
  have hn := (Finset.card_le_univ (labels D).toFinset)
  rw [List.toFinset_card_of_nodup hN,labels_length] at hn
  exact ⟨shortSiblings pick D,(shortSiblings_cost D pick).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hn))⟩

end Reaching
end P13.OneHole
