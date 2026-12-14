import P13.DiagnosticSupport.TransitionConfigurationDAG

/-! Ordinal encoding and streamed edge output for the NFA-style
certificate graph. Mixed-radix quotient/remainder operations decode a
fixed tuple; reading one edge never enumerates a path or stores a row. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Config

open Relation

private def pairCodec {a b : ℕ} {X Y : Type*}
    (x : Fin a ≃ X) (y : Fin b ≃ Y) : Fin (a*b) ≃ X × Y :=
  finProdFinEquiv.symm.trans (x.prodCongr y)

private def plusCodec {a : ℕ} {X : Type*} (x : Fin a ≃ X) : Fin (a+1) ≃ Option X :=
  (finSuccEquiv a).trans x.optionCongr

def ticketWidth (n m : ℕ) := (n*n)*(n*(m*m))
def vertexWidth (n m b : ℕ) := 3*(ticketWidth n m*((n*n)*(b+1)))+1+1

private def ticketCodec (n m : ℕ) : Fin (ticketWidth n m) ≃ Ticket (Fin n) (Fin m) :=
  pairCodec (pairCodec (.refl _) (.refl _)) (pairCodec (.refl _) (pairCodec (.refl _) (.refl _)))

/-- Fully computable coding; no choice of a finite enumeration is used. -/
def vertexCodec (n m b : ℕ) : Fin (vertexWidth n m b) ≃ Vertex (Fin n) (Fin m) b :=
  plusCodec (plusCodec (pairCodec (.refl _) (pairCodec (ticketCodec n m)
    (pairCodec (pairCodec (.refl _) (.refl _)) (.refl _)))))

def firstIndex (n m b : ℕ) : Fin (vertexWidth n m b) := (vertexCodec n m b).symm start
def lastIndex (n m b : ℕ) : Fin (vertexWidth n m b) := (vertexCodec n m b).symm accept

/-- Reverse ordinal scan of a read-only predicate. Each recursive tail
call has just one index and uses no list of labels. -/
def seek {m : ℕ} (test : Fin m → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => if h : i<m then if test ⟨i,h⟩ then true else seek test i else seek test i

theorem seek_spec {m : ℕ} (p : Fin m → Bool) (i : ℕ) :
    seek p i = true ↔ ∃ a : Fin m, a.val < i ∧ p a = true := by
  induction i with
  | zero => simp [seek]
  | succ i ih =>
    by_cases hi : i<m
    · rw [seek,dif_pos hi]
      by_cases hp : p ⟨i,hi⟩ = true
      · rw [if_pos hp]
        exact ⟨fun _ => ⟨⟨i,hi⟩,Nat.lt_succ_self _,hp⟩,fun _ => rfl⟩
      · rw [if_neg hp,ih]
        constructor
        · rintro ⟨a,ha,hp⟩
          exact ⟨a,ha.trans (Nat.lt_succ_self _),hp⟩
        · rintro ⟨a,ha,h⟩
          have uneq : a.val≠i := fun he => hp ((Fin.ext he : a=⟨i,hi⟩) ▸ h)
          exact ⟨a,by omega,h⟩
    · rw [seek,dif_neg hi,ih]
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨a,ha.trans (Nat.lt_succ_self _),h⟩
      · rintro ⟨a,ha,h⟩
        exact ⟨a,by have := a.isLt; omega,h⟩

theorem seek_eq_any {m : ℕ} (p : Fin m → Bool) (L : List (Fin m)) (hL : ∀ a, a ∈ L) :
    seek p m = L.any p := by
  apply Bool.eq_iff_iff.mpr
  rw [seek_spec,List.any_eq_true]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,hL a,h⟩,fun ⟨a,_,h⟩ => ⟨a,a.isLt,h⟩⟩

def enabledIndexed {n m b : ℕ} (d : Fin n → Fin m → Fin n) :
    Vertex (Fin n) (Fin m) b → Vertex (Fin n) (Fin m) b → Bool
  | some none, some (some (j,s,y,g)) =>
    decide (s.Valid ∧ j=0 ∧ y=pairStep d s.pair s.a ∧ g=full b)
  | some (some (i,t,x,_)), none =>
    decide (i=2 ∧ x=t.diag)
  | some (some (i,t,x,f)), some (some (j,s,y,g)) =>
    decide (s=t) &&
      ((decide (j=i ∧ g.val+1=f.val) && seek (fun a => decide (pairStep d x a = y)) m) ||
        (decide (i=0 ∧ j=1 ∧ x=t.pair ∧ y=pairStep d t.pair t.b ∧ g=full b) ||
         decide (i=1 ∧ j=2 ∧ x=t.pair ∧ y=t.pair ∧ g=full b)))
  | _, _ => false

theorem enabledIndexed_eq {n m b : ℕ} (d : Fin n → Fin m → Fin n)
    (L : List (Fin m)) (hL : ∀ a, a ∈ L) (p q : Vertex (Fin n) (Fin m) b) :
    enabledIndexed d p q = enabled d L p q := by
  rcases p with _ | (_ | ⟨i,t,x,f⟩) <;> rcases q with _ | (_ | ⟨j,s,y,g⟩) <;>
    simp only [enabledIndexed,enabled,seek_eq_any _ L hL]

/-- The Boolean cell emitted at an ordinal row/column index. -/
def ordinalEdge {n m b : ℕ} (d : Fin n → Fin m → Fin n) :
    Fin (vertexWidth n m b) → Fin (vertexWidth n m b) → Bool :=
  fun i j => enabledIndexed d (vertexCodec n m b i) (vertexCodec n m b j)

def emitOrdinal {n m b : ℕ} (d : Fin n → Fin m → Fin n)
    (cell : Fin (vertexWidth n m b * vertexWidth n m b)) : Bool :=
  let rowCol : Fin (vertexWidth n m b) × Fin (vertexWidth n m b) := finProdFinEquiv.symm cell
  ordinalEdge d rowCol.1 rowCol.2

theorem emitOrdinal_cell {n m b : ℕ} (d : Fin n → Fin m → Fin n)
    (i j : Fin (vertexWidth n m b)) :
    emitOrdinal d (finProdFinEquiv (i,j)) = ordinalEdge d i j := by simp [emitOrdinal]

private theorem path_pull {X Y : Type*} (e : X ≃ Y) (r : Y → Y → Prop) (x y : X) :
    ReflTransGen (fun a b => r (e a) (e b)) x y ↔ ReflTransGen r (e x) (e y) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail he
  · intro h
    have h' (z : Y) (hz : ReflTransGen r (e x) z) :
        ReflTransGen (fun a b => r (e a) (e b)) x (e.symm z) := by
      induction hz with
      | refl => rw [e.symm_apply_apply]
      | tail _ he ih => exact ih.tail (by simpa only [Equiv.apply_symm_apply] using he)
    simpa only [Equiv.symm_apply_apply] using h' _ h

/-- The opposite reduction is an explicitly indexed acyclic Boolean
matrix, with positive condition exactly nonreachability. -/
theorem ordinal_reduces {n m : ℕ} (d : Fin n → Fin m → Fin n)
    (hn : 0 < n) (K : MinimalIdeal (Generated d)) :
    (∀ i : Fin (vertexWidth n m (n^2-1)),
      ¬ TransGen (fun j k => ordinalEdge d j k = true) i i) ∧
    (FibreCondition K (Generated.typing d) ↔
      ¬ ReflTransGen (fun i j : Fin (vertexWidth n m (n^2-1)) => ordinalEdge d i j = true)
        (firstIndex n m (n^2-1)) (lastIndex n m (n^2-1))) := by
  let L := List.finRange m
  have hL : ∀ a : Fin m, a ∈ L := List.mem_finRange
  let v := vertexCodec n m (n^2-1)
  have he (i j : Fin (vertexWidth n m (n^2-1))) :
      ordinalEdge d i j = enabled d L (v i) (v j) := enabledIndexed_eq d L hL _ _
  refine ⟨?_,?_⟩
  · intro i h
    have path {p q} (h' : TransGen (fun j k : Fin (vertexWidth n m (n^2-1)) =>
        ordinalEdge d j k = true) p q) :
        TransGen (fun a b : Vertex (Fin n) (Fin m) (n^2-1) => enabled d L a b=true) (v p) (v q) := by
      induction h' with
      | single e => exact .single ((he _ _).symm ▸ e)
      | tail _ e ih => exact ih.tail ((he _ _).symm ▸ e)
    exact enabled_acyclic d L hL _ (v i) (path h)
  · have hp := path_pull v (fun a b => enabled d L a b=true)
      (firstIndex n m (n^2-1)) (lastIndex n m (n^2-1))
    have h₁ : v (firstIndex n m (n^2-1)) = start := v.apply_symm_apply _
    have h₂ : v (lastIndex n m (n^2-1)) = accept := v.apply_symm_apply _
    rw [h₁,h₂] at hp
    exact (condition_iff_dag_nonreach d L hL hn K).trans
      (not_congr ((by simpa only [he] using hp :
        ReflTransGen (fun i j => ordinalEdge d i j=true) _ _ ↔ _)).symm)

theorem vertexWidth_bound (n m : ℕ) :
    vertexWidth n m (n^2-1) ≤ 5*(n+m+2)^9 := by
  have he := Fintype.card_congr (vertexCodec n m (n^2-1))
  rw [Fintype.card_fin] at he
  rw [he]
  have h := vertex_bound n m
  have hp : 1 ≤ (n+m+2)^9 := Nat.one_le_pow _ _ (by omega)
  omega

/-- Cursor, two indices, two saved decoded configurations, two temporary
mixed-radix indices, letter cursor, two table values and finite control.
The register count is independent of the number of output cells. -/
abbrev ConfigEmitter (n m b : ℕ) :=
  let w := vertexWidth n m b
  Fin (w*w) × (Fin 6 → Fin w) × Fin (m+1) × (Fin 2 → Fin (n+1)) × Fin 16

theorem config_emit_bits (n m b : ℕ) (hm : n+m+2 ≤ 2^b) :
    Fintype.card (ConfigEmitter n m (n^2-1)) ≤ 2^(75*b+23) := by
  have hw := vertexWidth_bound n m
  simp only [ConfigEmitter,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  let x := n+m+2
  let w := vertexWidth n m (n^2-1)
  change w*w*(w^6*((m+1)*((n+1)^2*16))) ≤ _
  have reorder (y u v : ℕ) :
      y*y*(y^6*(u*(v^2*16))) = 16*y^8*u*v^2 := by ring
  have comb (y : ℕ) : 16*(5*y^9)^8*y*y^2 = 6250000*y^75 := by
    rw [mul_pow, ← pow_mul]
    ring
  have hm' : m+1 ≤ x := by dsimp [x]; omega
  have hn' : n+1 ≤ x := by dsimp [x]; omega
  calc
    _ = 16*w^8*(m+1)*(n+1)^2 := reorder _ _ _
    _ ≤ 16*(5*x^9)^8*x*x^2 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 8)) hm')
      (Nat.pow_le_pow_left hn' 2)
    _ = 6250000*x^75 := comb _
    _ ≤ 8388608*(2^b)^75 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hm _)
    _ = _ := by rw [← pow_mul, mul_comm b 75, pow_add]; ring

end P11.FixedTyping.LabelledGraph.Stream.Config
