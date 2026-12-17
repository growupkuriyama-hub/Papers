import P11.TwoTrackBlankHeader
import P11.TwoTrackMatrixLookup

/-! A concrete input word for a square Boolean adjacency matrix.
Three unary fields encode vertex count, source and target. They
are followed by row-major adjacency bits. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph

def graphPrefix {N : ℕ} (s t : Fin N) : ℕ := N+s.val+t.val+3
def graphSize {N : ℕ} (s t : Fin N) : ℕ := graphPrefix s t+N*N

def graphInput {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) (p : Fin (graphSize s t)) : Bool :=
  if p.val<N then true
  else if p.val=N then false
  else if p.val<N+1+s.val then true
  else if p.val=N+1+s.val then false
  else if p.val<N+2+s.val+t.val then true
  else if p.val=N+2+s.val+t.val then false
  else
    let i : Fin (N*N) := ⟨p.val-graphPrefix s t,by
      have hp := p.isLt
      unfold graphSize at hp
      have hN : 0<N := Nat.zero_lt_of_lt s.isLt
      have hprod : 0<N*N := Nat.mul_pos hN hN
      omega⟩
    flatMatrix A i

def graphDataStart {N : ℕ} (s t : Fin N) : Fin (graphSize s t+2) :=
  ⟨graphPrefix s t+1,by unfold graphSize; omega⟩

theorem read_at_bit {n : ℕ} (input : Fin n → Bool) (j : Fin n) :
    readInput input ⟨j.val+1,by have := j.isLt; omega⟩=.bit (input j) := by
  have hj := j.isLt
  have h₁ : j.val+1≤n := by omega
  have h₀ : j.val+1≠0 := by omega
  simp [readInput,h₁,h₀]

private theorem graph_n_field {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    UnaryField (graphInput A s t) (1 : Fin (graphSize s t+2))
      ⟨N+2,by unfold graphSize graphPrefix; omega⟩ N := by
  have h₁ : (1 : Fin (graphSize s t+2)).val=1 := by
    simp [Fin.val_natCast,Nat.mod_eq_of_lt (show 1<graphSize s t+2 by omega)]
  refine ⟨by change N+2=(1 : Fin (graphSize s t+2)).val+N+1; rw [h₁]; omega,?_,?_⟩
  · intro r hr
    let j : Fin (graphSize s t) := ⟨r,by unfold graphSize graphPrefix; omega⟩
    refine ⟨⟨j.val+1,by have := j.isLt; omega⟩,by rw [h₁]; dsimp [j]; omega,?_⟩
    rw [read_at_bit]
    simp [graphInput,j,hr]
  · let j : Fin (graphSize s t) := ⟨N,by unfold graphSize graphPrefix; omega⟩
    refine ⟨⟨j.val+1,by have := j.isLt; omega⟩,by rw [h₁]; dsimp [j]; omega,?_⟩
    rw [read_at_bit]
    simp [graphInput,j]

private theorem graph_s_field {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    UnaryField (graphInput A s t) ⟨N+2,by unfold graphSize graphPrefix; omega⟩
      ⟨N+s.val+3,by unfold graphSize graphPrefix; omega⟩ s.val := by
  refine ⟨by change N+s.val+3=N+2+s.val+1; omega,?_,?_⟩
  · intro r hr
    let j : Fin (graphSize s t) := ⟨N+1+r,by unfold graphSize graphPrefix; omega⟩
    refine ⟨⟨j.val+1,by have := j.isLt; omega⟩,by dsimp [j]; omega,?_⟩
    rw [read_at_bit]
    have h₁ : ¬j.val<N := by dsimp [j]; omega
    have h₂ : j.val≠N := by dsimp [j]; omega
    have h₃ : j.val<N+1+s.val := by dsimp [j]; omega
    simp only [graphInput,if_neg h₁,if_neg h₂,if_pos h₃]
  · let j : Fin (graphSize s t) := ⟨N+1+s.val,by unfold graphSize graphPrefix; omega⟩
    refine ⟨⟨j.val+1,by have := j.isLt; omega⟩,by dsimp [j]; omega,?_⟩
    rw [read_at_bit]
    have h₁ : ¬j.val<N := by dsimp [j]; omega
    have h₂ : j.val≠N := by dsimp [j]; omega
    simp only [graphInput,if_neg h₁,if_neg h₂,show ¬j.val<N+1+s.val by dsimp [j]; omega,
      if_pos (show j.val=N+1+s.val from rfl),if_false]

private theorem graph_t_field {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    UnaryField (graphInput A s t) ⟨N+s.val+3,by unfold graphSize graphPrefix; omega⟩
      (graphDataStart s t) t.val := by
  refine ⟨by change N+s.val+t.val+3+1=N+s.val+3+t.val+1; omega,?_,?_⟩
  · intro r hr
    let j : Fin (graphSize s t) := ⟨N+2+s.val+r,by unfold graphSize graphPrefix; omega⟩
    refine ⟨⟨j.val+1,by have := j.isLt; omega⟩,by dsimp [j]; omega,?_⟩
    rw [read_at_bit]
    have h₁ : ¬j.val<N := by dsimp [j]; omega
    have h₂ : j.val≠N := by dsimp [j]; omega
    have h₃ : ¬j.val<N+1+s.val := by dsimp [j]; omega
    have h₄ : j.val≠N+1+s.val := by dsimp [j]; omega
    have h₅ : j.val<N+2+s.val+t.val := by dsimp [j]; omega
    simp only [graphInput,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,if_pos h₅]
  · let j : Fin (graphSize s t) := ⟨N+2+s.val+t.val,by unfold graphSize graphPrefix; omega⟩
    refine ⟨⟨j.val+1,by have := j.isLt; omega⟩,by dsimp [j]; omega,?_⟩
    rw [read_at_bit]
    have h₁ : ¬j.val<N := by dsimp [j]; omega
    have h₂ : j.val≠N := by dsimp [j]; omega
    have h₃ : ¬j.val<N+1+s.val := by dsimp [j]; omega
    have h₄ : j.val≠N+1+s.val := by dsimp [j]; omega
    simp only [graphInput,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,
      if_neg (show ¬j.val<N+2+s.val+t.val by dsimp [j]; omega),
      if_pos (show j.val=N+2+s.val+t.val from rfl)]

def graphFields {C N : ℕ} (width source target : Fin C) (s t : Fin N) : List (Fin C×ℕ) :=
  [(width,N),(source,s.val),(target,t.val)]

theorem graph_fields {C N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N)
    (width source target : Fin C) :
    FieldSequence (graphInput A s t) 1 (graphFields width source target s t) (graphDataStart s t) :=
  .cons (graph_n_field A s t) (.cons (graph_s_field A s t)
    (.cons (graph_t_field A s t) (.nil _)))

def graphOffset {N : ℕ} (row col : Fin N) : ℕ := (finProdFinEquiv (row,col)).val

theorem graphOffset_value {N : ℕ} (row col : Fin N) :
    graphOffset row col=N*row.val+col.val := by
  change col.val+N*row.val=N*row.val+col.val
  omega

def graphDataAt {N : ℕ} (s t row col : Fin N) : Fin (graphSize s t+2) :=
  ⟨graphPrefix s t+graphOffset row col+1,by
    have h := (finProdFinEquiv (row,col)).isLt
    unfold graphSize graphOffset
    omega⟩

theorem graph_read_data {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N) :
    readInput (graphInput A s t) (graphDataAt s t row col)=.bit (A row col) := by
  let p : Fin (graphSize s t) := ⟨graphPrefix s t+graphOffset row col,by
    have h := (finProdFinEquiv (row,col)).isLt
    unfold graphSize graphOffset
    omega⟩
  change readInput (graphInput A s t) ⟨p.val+1,by have := p.isLt; omega⟩=_
  rw [read_at_bit]
  have h₁ : ¬p.val<N := by dsimp [p,graphPrefix]; omega
  have h₂ : p.val≠N := by dsimp [p,graphPrefix]; omega
  have h₃ : ¬p.val<N+1+s.val := by dsimp [p,graphPrefix]; omega
  have h₄ : p.val≠N+1+s.val := by dsimp [p,graphPrefix]; omega
  have h₅ : ¬p.val<N+2+s.val+t.val := by dsimp [p,graphPrefix]; omega
  have h₆ : p.val≠N+2+s.val+t.val := by dsimp [p,graphPrefix]; omega
  simp only [graphInput,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,if_neg h₅,if_neg h₆]
  have ha : (⟨p.val-graphPrefix s t,by have hp := p.isLt; unfold graphSize at hp; have hN := Nat.zero_lt_of_lt s.isLt; have := Nat.mul_pos hN hN; omega⟩ :
      Fin (N*N))=finProdFinEquiv (row,col) := by
    apply Fin.ext
    dsimp [p,graphOffset]
    omega
  rw [ha]
  simp [flatMatrix]

end P11.Complexity.WorkTape.TwoTrack.Wide
