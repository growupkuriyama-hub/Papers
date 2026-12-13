import P11.LocalPeriodSelectedCodes
import P11.LocalPeriodPermutationContext

/-! Consolidate literal code selection and simultaneous acceptance.
An initial window of U copies gives total value at most 2mU. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG FreeMonoid

private theorem ordered_member_pair {B : Type*} {x y : B} {xs : List B}
    (h : (x,y)∈orderedPairs xs) : x∈xs ∧ y∈xs := by
  obtain ⟨u,v,w,rfl⟩ := mem_orderedPairs.mp h
  exact ⟨by simp,by simp⟩

private theorem sum_bound {B : Type*} (xs : List B) (f : B → ℕ) {D : ℕ}
    (h : ∀ x∈xs, f x≤D) : (xs.map f).sum≤xs.length*D := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Complete physical code construction from any sufficiently dense
family of common framed alternatives inside a prefix window. The
shortened common exterior is included in the conclusion. -/
theorem accepted_code_family {N A S : Type*} [Semigroup S] [Finite S]
    {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
    (env : AcceptingEnvelope G X) {a psi : List A} {copies base T H U m : ℕ}
    (K : MinimalIdeal S) (k : S) (hkK : k∈K.carrier)
    (s : FreeMonoid A →* WithOne S) (hL : WordSubst G.lang s)
    (hk : s (ofList psi)=(k : WithOne S))
    (hLtype : s (ofList a)*s (ofList psi)=s (ofList psi))
    (hRtype : s (ofList psi)*s (ofList a)=s (ofList psi))
    (hId : s (ofList psi)*s (ofList psi)=s (ofList psi))
    (short : ShortChoice G T) (alt : Parse G Y) {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post) (ha : 0<a.length)
    (xs : List (FramedSite p Y a copies base)) (hpair : xs.Pairwise (fun v w => v.hi≤w.lo))
    (hψ : ∀ u∈xs, u.replacement alt=psi)
    (hWidth : ∀ u∈xs, ∀ t∈xs, u.hi-u.lo=t.hi-t.lo)
    (hSize : 2≤xs.length) (hU : ∀ v∈xs, v.endCopy≤U) (hH : (2*p.height+1)*T≤H)
    (mass : ∀ j<m, (Nat.card K.carrier)^2*(1+2*3^j)<xs.length)
    (hm : 0<m) (hfit : U+(m*2)*U≤copies) :
    ∃ (D g : ℕ) (codes : List (ℕ×List A)) (l r : List A),
      0<D ∧ g≤D ∧ (xs.length-1)*D<U ∧ codes.length=m ∧
      (codes.map (fun c => c.1+D)).sum≤(m*2)*U ∧
      DistinctSums (codes.map (fun c => c.1+D)) ∧
      l.length+r.length≤env.width+2*H ∧
      (∀ ds : List (ℕ×List A), ds.Perm codes → ofList (l++(ds.map Prod.snd).flatten++r)∈G.lang) ∧
      let z := ofList psi*(ofList a)^g
      WordDist G.lang (z*z) ((ofList a)^D*z) ∧
      ∀ c∈codes, D≤c.1 ∧ c.1<U ∧ 0<c.2.length ∧
        c.2.length≤psi.length+(Nat.card K.carrier)^2*(H+psi.length)+g*a.length ∧
        WordDist G.lang (ofList c.2) ((ofList a)^c.1*z) ∧
        WordDist G.lang (z*(ofList a)^c.1) ((ofList a)^c.1*z) := by
  obtain ⟨v,w,D,g,cs,hvw,hD,hGap,hPos,hg,hSpan,hCollapse,hCL,hDistinct,hCs⟩ :=
    FramedSite.choose_native_codes K k hkK s hL hk hLtype hRtype hId short alt
      hb hp ha env xs hpair hψ hWidth hSize hU hH mass
  obtain ⟨hv,hw⟩ := ordered_member_pair hvw
  have hdis := orderedPairs_rel hpair hvw
  have hdis' : v.endCopy≤w.startCopy := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [v.hi_eq_mul ha,w.lo_eq_mul ha] at hdis
    omega
  have hWidthCopies : v.endCopy-v.startCopy+g=D := by
    rw [hGap,FramedSite.gap_copies_eq _ _ ha,hD]
    have hlt := v.start_lt_end ha
    omega
  let V := (cs.map (fun c => c.1+D)).sum
  have hDU : D≤U := by
    have h := (w.start_lt_end ha).trans_le (hU w hw)
    omega
  have hV : V≤(m*2)*U := by
    dsimp only [V]
    rw [Nat.mul_assoc,←hCL]
    apply sum_bound
    intro c hc
    have hh := (hCs c hc).2.1
    omega
  have hn : cs≠[] := by rintro rfl; simp at hCL; omega
  have hDV : D≤V := by
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil cs hn
    exact (Nat.le_add_left D c.1).trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (by
      exact List.mem_map.mpr ⟨c,hc,rfl⟩))
  have hLmin : v.endCopy-v.startCopy≤V := by omega
  have hvU := (v.start_lt_end ha).trans_le (hU v hv)
  have hFit : v.startCopy+V≤copies := by omega
  have hOne := FramedSite.single_installations_share_context v w alt hb hp env ha hdis
    (hWidth v hv w hw) (hψ v hv) (hψ w hw)
  simp only [powerWord_ofList,FramedSite.distance_eq _ _ ha,←hD] at hOne
  have hBase := padded_commutation hL hLtype hRtype hOne g
  obtain ⟨l,r,hE,hAccept⟩ := permutations_have_short_exterior env short v alt hb hp ha
    (hψ v hv) hWidthCopies cs hn hFit hLmin hDV hBase hCollapse
    (fun c hc => (hCs c hc).2.2.2.2)
  exact ⟨D,g,cs,l,r,hPos,hg,hSpan,hCL,hV,hDistinct,hE.trans (by omega),hAccept,hCollapse,hCs⟩

end P11.FixedTyping.LocalPeriod
