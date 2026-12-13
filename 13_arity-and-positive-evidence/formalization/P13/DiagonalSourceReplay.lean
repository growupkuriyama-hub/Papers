import P13.DiagonalMinGap
import P13.DiagonalBatchLength

/-! Link checked source frames to the literal and semantic batch
interfaces. Every distance used by collecting comes from a real
pair in the lot, including the attained least distance. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] {G : BinaryCFG N A} {X Z : N} {p : Parse G X}

namespace DiagonalSites
variable {a : PosWord A} {pre post : List A} {R U : ℕ} (g : DiagonalSites p a pre R U)

def atPos (k : ℕ) : ℕ := if h : k<g.frames.length then g.q ⟨k,h⟩ else 0

def atFrame (h : g.frames≠[]) (i : ℕ) : GuardedFrame p g.label a.val.toList R pre.length :=
  if hi : i<g.frames.length then g.frames[i]'hi else g.frames.head h

theorem padding {i : Fin g.frames.length} (s : PosWord A →ₙ* S)
    (idem : s a*s a=s a) : s a*s g.z=s g.z ∧ s g.z*s a=s g.z := by
  let middle := FreeMonoid.ofList ((g.frames[i.val].frame).replacement g.alt)
  have hZ : g.z.val=a.val*middle*a.val := by
    apply FreeMonoid.toList.injective
    rw [←g.hWord i]
    rfl
  have hTy : (s g.z : WithOne S)=(s a : WithOne S)*extendTyping s middle*(s a : WithOne S) := by
    rw [←extendTyping_pos s g.z,hZ,map_mul,map_mul,extendTyping_pos]
  have he : (s a : WithOne S)*(s a : WithOne S)=(s a : WithOne S) := by rw [←WithOne.coe_mul,idem]
  constructor <;> apply WithOne.coe_inj.mp
  · rw [WithOne.coe_mul,hTy,←mul_assoc (s a : WithOne S),←mul_assoc (s a : WithOne S),he]
  · rw [WithOne.coe_mul,hTy,mul_assoc _ (s a : WithOne S),he]

theorem atPos_spacing {k : ℕ} (hk : k+1<g.frames.length) {d : ℕ}
    (hMin : ∀ i j : Fin g.frames.length, i<j → d≤g.q j-g.q i) :
    g.atPos k+d≤g.atPos (k+1) := by
  let i : Fin g.frames.length := ⟨k,by omega⟩
  let j : Fin g.frames.length := ⟨k+1,hk⟩
  have hIJ : i<j := Nat.lt_succ_self _
  have hd := hMin i j hIJ
  have hq := g.hStrict hIJ
  simp only [atPos,dif_pos (show k<g.frames.length by omega),dif_pos hk]
  change g.q i+d≤g.q j
  omega

theorem padded_distance_commutes (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (idem : s a*s a=s a)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hUR : 3*U≤R) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) (pad : ℕ)
    (i j : Fin g.frames.length) (hij : i<j) :
    let D := g.q j-g.q i
    let w := g.z.val*a.val^pad
    WordDist G.lang (w*a.val^D) (a.val^D*w) := by
  obtain ⟨hLeft,hRight⟩ := g.padding (i:=i) s idem
  have hDist := guarded_site_commutes s hSub a g.z idem hLeft hRight hWord
    g.frames[i.val] g.frames[j.val] g.alt (g.hWord i) (g.hWord j)
    (g.q i) (g.q j) g.width g.hWidth (g.hSep i j hij)
    ((g.hFit j).2.trans hUR) (g.hLeft i) (g.hRight i) (g.hLeft j) (g.hRight j)
    outer hZ short
  have hComm : a.val^pad*a.val^(g.q j-g.q i)=a.val^(g.q j-g.q i)*a.val^pad := by
    rw [←pow_add,←pow_add,Nat.add_comm]
  change WordDist G.lang ((g.z.val*a.val^pad)*a.val^(g.q j-g.q i))
    (a.val^(g.q j-g.q i)*(g.z.val*a.val^pad))
  rw [mul_assoc g.z.val,hComm,←mul_assoc g.z.val]
  simpa only [mul_assoc] using hDist.append_right (a.val^pad)

end DiagonalSites
end P13.OneHole
