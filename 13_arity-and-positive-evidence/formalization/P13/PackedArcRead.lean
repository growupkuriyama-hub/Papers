import P13.IndexedDiagnosticReduction

/-! Eliminate arbitrary access to the original read-only input from a
packed source-edge request. The nondeterministic source choices all
use the same observed symbol. Seeking that symbol moves the physical
input head by one per step with a bounded ordinal cursor. The
register updates here are not yet compiled to binary work-tape steps. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph

def inputAddress {q n k : ℕ} : Packed q n k → Fin (n+2)
  | some (some (_,i,_,_)) => i
  | _ => 0

def localStep {q c n k : ℕ} (M : Program q c) (observation : InputSymbol) :
    Packed q n k → Fin c → Packed q n k
  | none,_ => none
  | some none,_ => some none
  | some (some (control,i,j,tape)),a =>
    match M.action control observation (tape.val.testBit j.val) a with
    | .accept => none
    | .reject => some none
    | .next control' data di dj =>
      match move di i, move dj j with
      | some i',some j' => some (some (control',i',j',packedWrite tape j data))
      | _,_ => some none

theorem localStep_exact {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool)
    (p : Packed q n k) (a : Fin c) :
    localStep M (readInput x (inputAddress p)) p a=packedStep M x p a := by
  rcases p with _|(_|⟨_,_,_,_⟩) <;> rfl

def localArc {q c n k : ℕ} (M : Program q c) (u : InputSymbol)
    (p z : Fin (size q n k)) : Bool :=
  Stream.Config.seek (fun a => decide ((packedCodec q n k).symm
    (localStep M u (packedCodec q n k p) a)=z)) c

theorem localArc_exact {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool)
    (p z : Fin (size q n k)) :
    localArc M (readInput x (inputAddress (packedCodec q n k p))) p z=packedArcBit M x p z := by
  unfold localArc packedArcBit
  congr 1
  funext a
  rw [localStep_exact,packedOrdinalStep]

def delta {n : ℕ} (target current : Fin (n+2)) : Direction :=
  if current<target then .right else if target<current then .left else .stay

def cursor {n : ℕ} (target current : Fin (n+2)) : Fin (n+2) :=
  (move (delta target current) current).getD current

def dist {n : ℕ} (target current : Fin (n+2)) : ℕ :=
  (current.val-target.val)+(target.val-current.val)

theorem cursor_moves {n : ℕ} (t x : Fin (n+2)) :
    move (delta t x) x=some (cursor t x) := by
  by_cases h : x<t
  · have hb : x.val+1<n+2 := by have := t.isLt; omega
    simp [cursor,delta,h,move,hb]
  · by_cases h' : t<x
    · have hb : x.val≠0 := by omega
      simp [cursor,delta,h,h',move,hb]
    · simp [cursor,delta,h,h',move]

theorem cursor_fixed {n : ℕ} (t : Fin (n+2)) : cursor t t=t := by
  simp [cursor,delta,move]

theorem dist_zero {n : ℕ} (t x : Fin (n+2)) : dist t x=0 ↔ x=t := by
  unfold dist
  constructor
  · intro h
    apply Fin.ext
    omega
  · rintro rfl
    simp

theorem cursor_decrease {n : ℕ} (t x : Fin (n+2)) (hne : x≠t) :
    dist t (cursor t x)+1=dist t x := by
  have hsv : x.val≠t.val := fun h => hne (Fin.ext h)
  by_cases h : x<t
  · have ht := t.isLt
    have he : x.val+1<n+2 := by omega
    simp only [cursor,delta,h,if_true,move,dif_pos he,Option.getD_some,dist]
    omega
  · have h' : t<x := by omega
    have hx : x.val≠0 := by omega
    simp only [cursor,delta,h,h',if_false,if_true,move,hx,move,Option.getD_some,dist]
    omega

/-- The iteration trace does not store the traversed prefix. Both
the original head and sought address are ordinal registers. -/
def advance {n : ℕ} (t : Fin (n+2)) : ℕ→Fin (n+2)→Fin (n+2)
  | 0,x => x
  | fuel+1,x => advance t fuel (cursor t x)

theorem advance_end {n : ℕ} (t x : Fin (n+2)) (fuel : ℕ)
    (enough : dist t x≤fuel) : advance t fuel x=t := by
  induction fuel generalizing x with
  | zero => exact (dist_zero _ _).mp (Nat.le_zero.mp enough)
  | succ k ih =>
    by_cases h : x=t
    · subst x
      simpa [advance,cursor_fixed] using ih t (by simp [dist])
    · exact ih _ (by have := cursor_decrease t x h; omega)

theorem seek_cost {n : ℕ} (t x : Fin (n+2)) : dist t x≤n+1 := by
  have ht := t.isLt
  have hx := x.isLt
  unfold dist
  omega

def sequentialArc {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool) (head : Fin (n+2))
    (p z : Fin (size q n k)) : Bool :=
  let requested := inputAddress (packedCodec q n k p)
  localArc M (readInput x (advance requested (dist requested head) head)) p z

theorem sequentialArc_exact {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool) (head : Fin (n+2))
    (p z : Fin (size q n k)) : sequentialArc M x head p z=packedArcBit M x p z := by
  rw [sequentialArc,advance_end _ _ _ le_rfl,localArc_exact]

/-- Space for held endpoints, a scratch successor, a choice counter,
the input cursor, requested address and seek fuel, and a finite observation tag. -/
abbrev ArcBank (q c n k : ℕ) :=
  (Fin 3→Fin (size q n k)) × (Fin 3→Fin (n+2)) × Fin (c+1) × Fin 8

theorem arcBank_bits (q c n k b : ℕ) (hq : size q n k≤2^b)
    (hn : n+2≤2^b) (hc : c+1≤2^b) : Fintype.card (ArcBank q c n k)≤2^(7*b+3) := by
  simp only [ArcBank,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ ((2:ℕ)^b)^3 * (((2:ℕ)^b)^3 * ((2:ℕ)^b * 8)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hq 3) (Nat.mul_le_mul
        (Nat.pow_le_pow_left hn 3) (Nat.mul_le_mul_right 8 hc))
    _ = _ := by
      rw [←pow_mul,show (8:ℕ)=2^3 by decide,←pow_add,←pow_add,←pow_add]
      congr 1
      omega

def sequentialOrdinal {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool) (head : Fin (n+2))
    (p : Fin (size q n k)) (a : Fin c) : Fin (size q n k) :=
  let d := packedCodec q n k p
  let requested := inputAddress d
  (packedCodec q n k).symm (localStep M (readInput x (advance requested (dist requested head) head)) d a)

theorem sequentialOrdinal_exact {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool) (head : Fin (n+2))
    (p : Fin (size q n k)) (a : Fin c) : sequentialOrdinal M x head p a=packedOrdinalStep M x p a := by
  rw [sequentialOrdinal,advance_end _ _ _ le_rfl,localStep_exact]
  rfl

open Stream.Machine
open P11.Complexity.IndexedMachine

def sequentialControl {q c n : ℕ} (M : Program q c) (cap : ℕ→ℕ) (x : Fin n→Bool) (head : Fin (n+2)) :
    let v := size q n (cap n)
    Code (Layout v (Fin v)) (Choice (Fin c)) Unit :=
  let k := cap n
  let v := size q n k
  let s := first q c n k M
  let z := last q n k
  layoutCode (sequentialOrdinal M x head) (ordinalVertex s) s z (v-1) v
    (sequentialArc M x head) (Nat.sub_le v 1)

theorem sequentialControl_exact {q c n : ℕ} (M : Program q c) (cap : ℕ→ℕ) (x : Fin n→Bool)
    (head : Fin (n+2)) : sequentialControl M cap x head=fullControl M cap x := by
  unfold sequentialControl fullControl
  dsimp only
  have h₁ : sequentialOrdinal (k:=cap n) M x head=packedOrdinalStep M x :=
    funext (fun p => funext (sequentialOrdinal_exact M x head p))
  have h₂ : sequentialArc (k:=cap n) M x head=packedArcBit M x :=
    funext (fun p => funext (sequentialArc_exact M x head p))
  rw [h₁,h₂]

theorem sequentialTable_exact {q c n : ℕ} (M : Program q c) (cap : ℕ→ℕ)
    (hs : AcceptingSpace M cap) (x : Fin n→Bool) (head : Fin (n+2)) :
    TableCondition (tableFor (sequentialControl M cap x head) (fullStart (n:=n) M cap)) ↔
      Reach (unboundedStep M x) (unboundedStart M) none := by
  rw [sequentialControl_exact]
  exact positiveTable_exact M cap hs x

end P13.Diagnostics.Indexed.PhysicalAdapter
