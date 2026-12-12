import P11.LocalPeriodCountFromCodes
import Mathlib.Tactic.Ring

/-! The full grammar-specific count, with only quantitative
site density, window fit and size budgets left as inputs. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG FreeMonoid

/-- From a concrete dense family of true same-type frames, produce
the exact left-hand side of the local-period count ledger. -/
theorem count_from_site_family {N A S : Type*} [Fintype N] [Semigroup S] [Finite S]
    {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
    (env : AcceptingEnvelope G X) {a psi : List A} {R copies base T H U t P f e h c : ℕ}
    (K : MinimalIdeal S) (k : S) (hkK : k∈K.carrier)
    (s : FreeMonoid A →* WithOne S) (hL : WordSubst G.lang s)
    (hk : s (ofList psi)=(k : WithOne S))
    (hLtype : s (ofList a)*s (ofList psi)=s (ofList psi))
    (hRtype : s (ofList psi)*s (ofList a)=s (ofList psi))
    (hId : s (ofList psi)*s (ofList psi)=s (ofList psi))
    (hIdA : s (ofList a)*s (ofList a)=s (ofList a))
    (ha : 0<a.length)
    (ha1 : ofList a≠1) (haPow : ∀ j > 0, (ofList a)^j ≠ 1)
    (hSmall : ∀ i, 0 < i → i < R → ¬ WordDist G.lang (ofList a) ((ofList a)^(1+i)))
    (short : ShortChoice G T) (alt : Parse G Y) {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (xs : List (FramedSite p Y a copies base)) (hpair : xs.Pairwise (fun v w => v.hi≤w.lo))
    (hψ : ∀ u∈xs, u.replacement alt=psi)
    (hWidth : ∀ u∈xs, ∀ v∈xs, u.hi-u.lo=v.hi-v.lo)
    (hSize : 2≤xs.length) (hU : ∀ v∈xs, v.endCopy≤U) (hH : (2*p.height+1)*T≤H)
    (mass : ∀ j<3*t, (Nat.card K.carrier)^2*(1+2*3^j)<xs.length)
    (ht : 0<t) (hWin : U+(3*t*2)*U≤R) (hUR : 0<U) (hFit : R≤copies)
    (hP : 0<P) (hDense : U≤xs.length*(f*P))
    (hEnv : env.width≤e*P) (hHeight : H≤h*P) (hΨBound : psi.length≤c*P) :
    ∃ E C, E≤(e+2*h+1)*P ∧
      C≤(c+(Nat.card K.carrier)^2*(h+c)+2*f*a.length)*P ∧
      (3*t).choose t≤(Fintype.card N*(E+(3*t)*C+1)^2)*(3*t+1) := by
  have hm : 0<3*t := by omega
  obtain ⟨D,g,cs,l,r,hD,hg,hSpan,hCL,hV,hSums,hE,hAccept,hCollapse,hCs⟩ :=
    accepted_code_family env K k hkK s hL hk hLtype hRtype hId short alt hb hp ha
      xs hpair hψ hWidth hSize hU hH mass hm (hWin.trans hFit)
  let M := (Nat.card K.carrier)^2
  let E := env.width+2*H+1
  let C := psi.length+M*(H+psi.length)+g*a.length
  have hDb := minimum_dense_bound hSize hSpan hDense
  have hcb : C≤(c+M*(h+c)+2*f*a.length)*P := by
    calc
      C ≤ c*P+M*(h*P+c*P)+(2*(f*P))*a.length :=
        Nat.add_le_add (Nat.add_le_add hΨBound (Nat.mul_le_mul_left _ (Nat.add_le_add hHeight hΨBound)))
          (Nat.mul_le_mul_right _ (hg.trans hDb.le))
      _ = _ := by ring
  have heb : E≤(e+2*h+1)*P := by
    calc
      E ≤ e*P+2*(h*P)+P := Nat.add_le_add (Nat.add_le_add hEnv (Nat.mul_le_mul_left _ hHeight)) hP
      _ = _ := by ring
  refine ⟨E,C,heb,hcb,?_⟩
  apply count_from_code_list (s:=s) (a:=ofList a) (z:=ofList psi*(ofList a)^g)
    (fun _ _ h => hL h) hIdA ha1 haPow hD ht hSmall cs hCL hSums
    (by omega) hCollapse _ l r (by unfold E; omega) (by unfold E; omega) hAccept
  intro i hi
  have hs := hCs i hi
  exact ⟨hs.2.2.1,hs.2.2.2.1,hs.1,hs.2.2.2.2⟩

end P11.FixedTyping.LocalPeriod
