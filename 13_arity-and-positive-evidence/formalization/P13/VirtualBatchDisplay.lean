import P13.DiagonalBatchContext
import P13.ExchangeDisplayWitness

/-! A virtual site has a protected old-copy prefix. The literal
sequence of actual batches and covers represents the virtual
display with just the initial prefix left out of that display. -/
namespace P13.OneHole

open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}

structure VirtualDisplay (p : Parse G X) (a z : Word A) (n : ℕ) where
  left : ℕ→ℕ
  right : ℕ→ℕ
  front : ℕ→ℕ
  site : ∀ i, i≤n → DistChange p (left i) (right i)
  gap : ∀ i, i<n → ParseChange p (right i) (left (i+1))
  site_word : ∀ i (hi : i≤n), (site i hi).word=a^(front i)*z
  gap_word : ℕ→Word A
  gap_eq : ∀ i (hi : i<n), gap_word i=FreeMonoid.ofList (gap i hi).factor*a^(front (i+1))
  site_order : ∀ i≤n, left i≤right i
  gap_order : ∀ i<n, right i≤left (i+1)

namespace VirtualDisplay
variable {a z : Word A} {n : ℕ} (P : VirtualDisplay p a z n)

def subgaps (i k : ℕ) : List (Word A) := (List.range' i k).map P.gap_word

theorem left_le_right {i k : ℕ} (h : i+k≤n) : P.left i≤P.right (i+k) := by
  induction k with
  | zero => exact P.site_order i h
  | succ k ih =>
    exact (ih (by omega)).trans ((P.gap_order (i+k) (by omega)).trans (P.site_order (i+k+1) h))

theorem segment (i k : ℕ) (hik : i+k≤n) :
    ∃ d : DistChange p (P.left i) (P.right (i+k)),
      d.word=a^(P.front i)*displayed z (P.subgaps i k) := by
  induction k generalizing i with
  | zero =>
    have hi : i≤n := by omega
    refine ⟨P.site i hi,?_⟩
    simpa only [displayed,subgaps,List.range'_zero,List.map_nil,List.prod_nil,one_mul] using P.site_word i hi
  | succ k ih =>
    have hi : i<n := by omega
    have hk : i+1+k≤n := by omega
    obtain ⟨tail,ht⟩ := ih (i+1) hk
    let front := (P.site i hi.le).append (DistChange.literal (P.gap i hi))
      (P.site_order i hi.le) (P.gap_order i hi)
    let all := front.append tail ((P.site_order i hi.le).trans (P.gap_order i hi)) (P.left_le_right hk)
    have he : all.word=a^(P.front i)*displayed z (P.subgaps i (k+1)) := by
      rw [DistChange.append_word,DistChange.append_word,P.site_word,ht]
      simp only [DistChange.literal,displayed,subgaps,List.range'_succ,List.map_cons,List.prod_cons,
        P.gap_eq i hi,mul_assoc]
    have cast_word {l r r' : ℕ} (h : r=r') (d : DistChange p l r) :
        (h ▸ d : DistChange p l r').word=d.word := by cases h; rfl
    have hEnd : P.right (i+1+k)=P.right (i+(k+1)) := congrArg P.right (by omega)
    exact ⟨hEnd ▸ all,(cast_word hEnd all).trans he⟩

end VirtualDisplay
end P13.OneHole
