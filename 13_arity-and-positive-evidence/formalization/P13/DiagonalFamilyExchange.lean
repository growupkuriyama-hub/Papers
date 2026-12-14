import P13.GuardedGroupBound
import P13.DiagonalRetainedFamily
import P13.VirtualExchangeWitness
import Mathlib.Data.List.OfFn

/-! All exchange hypotheses for the one shared family of virtual
positions, with arbitrary quota-size selection and explicit bounds
for both the display and its surrounding contexts. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N] {G : BinaryCFG N A}
variable {X Z : N} {p : Parse G X}

namespace RetainedFamily
variable {a z : PosWord A} {pre post : List A} {U n d m W : ℕ}
variable (g : RetainedFamily p a z pre U n d m W)

omit [Fintype N] in
theorem display (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (hz : s z∈K.carrier)
    (hd : 0<d) (hm : 0<m) {R T : ℕ} (hUR : 3*U≤R)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (C : ParseContext G X Z) (hInit : Z∈G.initial) (short : ShortChoice G T)
    (f : Fin (siteQuota S) ↪o Fin n) :
    Nonempty (DisplayWitness s a z g.point
      (siteQuota S*(z.val.length+(2*p.height+1)*T+W*a.val.length)) f G.lang) := by
  let r := siteQuota S
  have hr : 0<r := by unfold r siteQuota; omega
  have he : r-1+1=r := Nat.sub_add_cancel hr
  let xs := List.ofFn (fun j : Fin r => g.batch (f j))
  have hxs : xs.length=r := List.length_ofFn
  have hp : xs.Pairwise (fun x y => x.stop≤y.start) := by
    rw [List.pairwise_ofFn]
    exact fun i j h => g.disjoint _ _ (f.strictMono h)
  have hFit (x : VirtualBatch p a pre d m z.val) (hx : x∈xs) :
      pre.length+x.stop*a.val.length≤p.yield.length := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((g.hi (f i)).trans hUR)) _).trans
      (Nat.le_add_right _ _)
  obtain ⟨P,hCoords,hGap⟩ := VirtualBatch.virtual_plan_of_batches xs (r-1) (hxs.trans he.symm) hp hFit short
  have hCoord (j : Fin r) :
      P.left j.val=pre.length+(g.batch (f j)).start*a.val.length ∧
      P.right j.val=pre.length+(g.batch (f j)).stop*a.val.length ∧
      P.front j.val=(g.batch (f j)).code.front := by
    obtain ⟨i,ha,hb,hc⟩ := hCoords (Fin.cast he.symm j)
    have hEq : xs[j.val]'(hxs.symm ▸ j.isLt)=g.batch (f j) := by
      simp only [xs,List.getElem_ofFn,Fin.eta]
    change P.left j.val=pre.length+(xs[j.val]'(hxs.symm ▸ j.isLt)).start*a.val.length at ha
    change P.right j.val=pre.length+(xs[j.val]'(hxs.symm ▸ j.isLt)).stop*a.val.length at hb
    change P.front j.val=(xs[j.val]'(hxs.symm ▸ j.isLt)).code.front at hc
    rw [hEq] at ha hb hc
    exact ⟨ha,hb,hc⟩
  let b (j : Fin r) := (g.batch (f j)).start
  have hB : Monotone b := by
    intro i j h
    rcases h.lt_or_eq with h'|rfl
    · exact (g.batch (f i)).aligned.trans (g.disjoint _ _ (f.strictMono h'))
    · exact le_rfl
  have hBfit (j : Fin r) : b j≤R := ((g.batch (f j)).aligned.trans (g.hi (f j))).trans hUR
  have hLengths : (displayed z.val (P.subgaps 0 (r-1))).length≤
      r*(z.val.length+(2*p.height+1)*T+W*a.val.length) := by
    have hg (u : Word A) (hu : u∈P.subgaps 0 (r-1)) :
        u.length≤(2*p.height+1)*T+W*a.val.length := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      have hlt : j<r-1 := by simpa [List.mem_range'] using hj
      let i : Fin r := ⟨j+1,by omega⟩
      have hFront := (g.batch (f i)).front_in_width.trans (g.width (f i))
      have hi := (hCoord i).2.2
      change P.front (j+1)=(g.batch (f i)).code.front at hi
      rw [←hi] at hFront
      exact (hGap j hlt).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hFront) _)
    have h := displayed_len_bound z.val _ _ hg
    simpa only [VirtualDisplay.subgaps,List.length_map,List.length_range',he,Nat.add_assoc] using h
  exact virtual_display_witness K s a z hz hWord g.point f (g.point_strict hd hm) P b hB hBfit
    (fun j => (hCoord j).1) (fun j => by rw [(hCoord j).2.2]; rfl) hLengths C hInit short

theorem context_before (g : RetainedFamily p a z pre U n d m W)
    {R T : ℕ} (hUR : 3*U≤R) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (C : ParseContext G X Z) (hInit : Z∈G.initial) (short : ShortChoice G T)
    (i j : Fin n) (hij : i<j) :
    ∃ l r : Word A, l.length+r.length≤2*((2*p.height+1)*T)+Fintype.card N*T ∧
      l*a.val^(2*(g.point j-g.point i))*z.val*r∈G.lang := by
  have hi := g.point_range i
  have hj := g.point_range j
  have hBefore : g.point i≤(g.batch j).start := by
    have h := (g.batch i).stop_eq
    exact (show (g.batch i).point≤(g.batch i).stop by omega).trans (g.disjoint i j hij)
  have hFront : (g.batch j).code.front≤2*(g.point j-g.point i) := by
    have he : g.point j=(g.batch j).start+(g.batch j).code.front := rfl
    omega
  exact (g.batch j).code.short_context_before_virtual a z.val hWord (g.batch j).aligned
    ((g.hi j).trans hUR) rfl hFront (by omega) C hInit short

theorem count (g : RetainedFamily p a z pre U n d m W) (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (idem : s a*s a=s a) (haz : s a*s z=s z) (hz : s z∈K.carrier)
    (hd : 0<d) (hm : 0<m) {R T : ℕ} (hUR : 3*U≤R)
    (hR : (R : WithTop ℕ)≤period G.lang a) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (C : ParseContext G X Z) (hInit : Z∈G.initial) (short : ShortChoice G T) :
    let Λ := siteQuota S*(z.val.length+(2*p.height+1)*T+W*a.val.length)
    let E := 2*((2*p.height+1)*T)+Fintype.card N*T
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*(5*Λ+E+1)^2 := by
  refine shifted_sites s hSub a z idem haz C hInit hR pre post hWord
    (K:=0) (U:=U) (W:=W) (Λ:=siteQuota S*(z.val.length+(2*p.height+1)*T+W*a.val.length))
    (by simpa using hUR) short (WordDist G.lang) (fun _ => .refl _) (fun h => h)
    (fun h h' => (h.append_right _).trans (h'.append_left _))
    (fun i => (g.batch i).start) (fun i => (g.batch i).stop) (fun i => (g.batch i).code.front)
    ?_ g.disjoint ?_ le_rfl ?_
  · intro i
    have h := (g.batch i).stop_eq
    have hp := Nat.mul_pos hm hd
    unfold VirtualBatch.point at h
    exact ⟨by simpa using g.lo i,by dsimp; omega,by simpa using g.hi i,
      (g.batch i).front_in_width.trans (g.width i)⟩
  · intro i
    let b := (g.batch i).code
    exact ⟨b.code.actual,by rw [←b.shape]; exact b.code.dist⟩
  · intro i j _ gs _ _
    rw [displayed_type]
    exact ImageReturn.minimal_image_le K hz _

end RetainedFamily
end P13.OneHole
