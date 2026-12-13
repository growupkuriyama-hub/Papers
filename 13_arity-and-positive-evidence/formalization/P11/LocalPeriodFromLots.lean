import P11.LocalPeriodCountFromSites
import P11.LocalPeriodLotBudget
import P11.LocalPeriodExtendWindow

/-! A fixed-size observer and base word give uniform constants for
the whole local-period bound. The height and thickness estimates
are those of the original derivation. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG FreeMonoid

private theorem subparse_height {N A : Type*} {G : BinaryCFG N A} {X Y : N}
    (c : ParseContext G X Y) (p : Parse G X) : p.height≤(c.plug p).height := by
  induction c with
  | hole => exact le_rfl
  | unit _ _ ih => exact ih.trans (Nat.le_succ _)
  | left _ _ _ ih => exact ih.trans (Nat.le_succ_of_le (le_max_left _ _))
  | right _ _ _ ih => exact ih.trans (Nat.le_succ_of_le (le_max_right _ _))

/-- The quantified local-period statement for a genuine weakly
type-shortest parse with the usual height bound. The coefficient
depends only on the observer, the base-word length, and an
idempotent exponent of the corner. -/
theorem local_period_bound_from_lots
    {N A S : Type*} [Fintype N] [DecidableEq N] [Semigroup S] [Fintype S] [DecidableEq S]
    {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
    {a pre post : List A} {copies R T u : ℕ} (short : ShortChoice G T)
    (reach : ParseContext G X Y) (hInit : Y∈G.initial)
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (hF : FibreCondition K s)
    (hOnto : Function.Surjective s) (hL : WordSubst G.lang (extendTyping s))
    (hBest : p.typedShortest (extendTyping s))
    {e : S} (hi : e*e=e) (hType : extendTyping s (ofList a)=(e : WithOne S))
    (hu : 0<u) (hU : letI := Corner.monoid e hi; ∀ x : Corner e, x^u*x^u=x^u)
    (ha : 0<a.length) (hT : 0<T)
    (hHeight : p.height≤Fintype.card N*(Fintype.card S+1))
    (hp : p.yield=pre++powerWord a copies++post) (hR : R≤copies)
    (hSmall : ∀ i, 0 < i → i < R → ¬ WordDist G.lang (ofList a) ((ofList a)^(1+i))) :
    let n := Fintype.card N
    let b := a.length
    let A₀ := Fintype.card S+1
    let F := 2*A₀+1
    let B := u*Fintype.card S*(F+3)+2
    let P := n^3*T
    let f := 2*((F*B+1)*(A₀*b))
    let c := (2*B+2)*b
    let M := (Nat.card K.carrier)^2
    let C₀ := 4*f*(3*M+2)
    let E₀ := 1+2*F+1
    let C₁ := c+M*(F+c)+2*f*b
    R≤(C₀*6*3^6+(162*C₀)*(16*(E₀+3*C₁+1)^2)^2*32^9)*P*(n*P^2)^2 := by
  let n := Fintype.card N
  let b := a.length
  let A₀ := Fintype.card S+1
  let F := 2*A₀+1
  let B := u*Fintype.card S*(F+3)+2
  let P := n^3*T
  let f := 2*((F*B+1)*(A₀*b))
  let c := (2*B+2)*b
  let M := (Nat.card K.carrier)^2
  let C₀ := 4*f*(3*M+2)
  let E₀ := 1+2*F+1
  let C₁ := c+M*(F+c)+2*f*b
  change R≤(C₀*6*3^6+(162*C₀)*(16*(E₀+3*C₁+1)^2)^2*32^9)*P*(n*P^2)^2
  letI : Nonempty N := ⟨X⟩
  have hn : 0<n := Fintype.card_pos
  have hP : 0<P := Nat.mul_pos (Nat.pow_pos hn) hT
  have hA₀ : 0<A₀ := Nat.succ_pos _
  have hf : 0<f := by dsimp only [f]; positivity
  have hC₀ : 0<C₀ := by dsimp only [C₀]; positivity
  let H := (2*p.height+1)*T
  let α := u*Fintype.card S*(H+3)+2
  let J := b*α
  let lot := (2*p.height+1)*α+1
  let q := n*A₀*b
  let C₂ := (F*B+1)*(A₀*b)*P
  have hLot := lot_budget (N:=n) (T:=T) (height:=p.height) (H:=H) (α:=α) (J:=J)
    (lot:=lot) (b:=b) (r:=u) (s:=Fintype.card S) (C:=A₀) hn hT ha hHeight rfl rfl rfl rfl
  obtain ⟨hJ,hSpace,hHB,hJB,hLotB⟩ := hLot
  have hLotPos : 0<lot := Nat.succ_pos _
  have hq : 0<q := by dsimp only [q,b]; positivity
  have hLq : lot*q≤C₂ := by
    calc
      _ ≤ ((F*B+1)*(n^2*T))*q := Nat.mul_le_mul_right q hLotB
      _ = _ := by dsimp only [q,C₂,P]; ring
  have hlFP : lot≤f*P := by
    have hh : lot≤lot*q := Nat.le_mul_of_pos_right _ hq
    have hC : f*P=2*C₂ := by dsimp only [f,C₂]; ring
    rw [hC]
    exact hh.trans (hLq.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hNP : n*T≤P := by
    apply Nat.mul_le_mul_right
    rw [show n^3=n*n^2 by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
  have hHB' : H≤F*P := hHB.trans (Nat.mul_le_mul_left _ hNP)
  have hJB' : J≤b*B*P := hJB.trans (Nat.mul_le_mul_left _ hNP)
  obtain ⟨env,hEnv⟩ := AcceptingEnvelope.exists_short short reach hInit
  have hEnv' : env.width≤1*P := by simpa only [Nat.one_mul] using hEnv.trans hNP
  have ha1 : ofList a≠1 := by
    intro h
    have h' := congrArg toList h
    change a=[] at h'
    simp [h'] at ha
  have haPow : ∀ j>0, (ofList a)^j≠1 := by
    intro j hj h
    rw [←powerWord_ofList] at h
    have h' := congrArg toList h
    change powerWord a j=[] at h'
    have hl := congrArg List.length h'
    rw [powerWord_length,List.length_nil] at hl
    exact (Nat.ne_of_gt (Nat.mul_pos hj ha)) hl
  have heA : (extendTyping s) (ofList a)*(extendTyping s) (ofList a)=(extendTyping s) (ofList a) := by
    rw [hType,←WithOne.coe_mul,hi]
  apply no_small_period_bound_from_count_family hn hP hC₀
  intro t ht htR
  let m := 3*t
  let U := R/(4*m)
  have hm : 0<m := by dsimp only [m]; omega
  obtain ⟨hUpos,hWin,hUB,hmass⟩ := ample_window (R:=R) (m:=m) (P:=P) (F:=f) (M:=M)
    hm hP hf htR
  have hFR : f*P≤U := calc
    _ ≤ (f*P)*(3*M+2) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (f*P)*(3*M+2)*3^m := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ U := hUB
  have hlu := hlFP.trans hFR
  have hUR : U≤copies := (Nat.le_add_right U _).trans (hWin.trans hR)
  let j := U/lot
  have hj : 0<j := (Nat.le_div_iff_mul_le hLotPos).mpr (by simpa only [Nat.one_mul] using hlu)
  have hjFit : j*lot≤U := Nat.div_mul_le_self _ _
  let post' := powerWord a (copies-U)++post
  have hp' : p.yield=pre++powerWord a U++post' := by
    rw [hp]
    have hsplit : powerWord a copies=powerWord a U++powerWord a (copies-U) := by
      conv_lhs => rw [show copies=U+(copies-U) by omega,powerWord_add]
    rw [hsplit]
    simp only [post',List.append_assoc]
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  letI : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
  obtain ⟨Z,ss,hss,hDense0,hDis,hband,hkey,hrep⟩ := aligned_lot_group short (extendTyping s)
    p a pre post' U hp' hBest ha hj hjFit hJ hSpace
  have hcardS : Fintype.card (WithOne S)=A₀ := by
    change Fintype.card (Option S)=Fintype.card S+1
    exact Fintype.card_option
  rw [hcardS] at hDense0
  obtain ⟨_,_,hDense⟩ := density_of_lots hLotPos hlu rfl hDense0 hLq
  have hDense' : U≤ss.length*(f*P) := hDense.trans_eq (by dsimp only [f,C₂]; ring)
  obtain ⟨hsize,hMass⟩ := hmass ss.length hDense'
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil ss hss
  have hVp := subparse_height v.site.context v.site.before
  rw [v.site.original] at hVp
  have hHV : (2*v.site.before.height+1)*T≤H := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨alt,psi,hAbs,hK,hI,hEL,hER,hStrict⟩ := exists_minimal_framed_alternative short v hi K s hF
    hOnto rfl hp' hBest ha hHV ((hband v hv).1) hType hu hU
  have hψBound' : psi.val.toList.length≤c*P := by
    have hFr₁ : v.paddedLeft≤b := (Nat.mod_lt _ ha).le
    have hFr₂ : v.paddedRight≤b := padRight_le _ _
    have hw := (hband v hv).2
    have hmid : psi.val.length≤2*J+2*b := by omega
    change psi.val.length≤c*P
    calc
      _ ≤ 2*J+2*b := hmid
      _ ≤ 2*(b*B*P)+(2*b)*P := Nat.add_le_add (Nat.mul_le_mul_left _ hJB')
        (Nat.le_mul_of_pos_right _ hP)
      _ = _ := by dsimp only [c]; ring
  let xs := ss.map (fun u => u.extendWindow hUR)
  have hxlen : xs.length=ss.length := by simp only [xs,List.length_map]
  have hxDis : xs.Pairwise (fun u v => u.hi≤v.lo) := by
    rw [List.pairwise_map]
    exact hDis
  have hxPsi : ∀ w∈xs, w.replacement alt=psi.val.toList := by
    intro w hw
    obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hw
    rw [FramedSite.extendWindow_replacement]
    exact (hrep w' hw' v hv alt).trans hAbs
  have hxWidth : ∀ w∈xs, ∀ t∈xs, w.hi-w.lo=t.hi-t.lo := by
    intro w hw t ht'
    obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hw
    obtain ⟨t',ht'',rfl⟩ := List.mem_map.mp ht'
    exact FramedSite.equal_aligned_widths w' t' (hkey w' hw' t' ht'').1 (hkey w' hw' t' ht'').2
  have hxU : ∀ w∈xs, w.endCopy≤U := by
    intro w hw
    obtain ⟨w',_,rfl⟩ := List.mem_map.mp hw
    exact w'.end_le_total ha
  have hpType : (extendTyping s) (ofList psi.val.toList)=(s psi : WithOne S) := by
    rw [ofList_toList,extendTyping_pos]
  have hLtype : (extendTyping s) (ofList a)*(extendTyping s) (ofList psi.val.toList)=
      (extendTyping s) (ofList psi.val.toList) := by rw [hType,hpType,←WithOne.coe_mul,hEL]
  have hRtype : (extendTyping s) (ofList psi.val.toList)*(extendTyping s) (ofList a)=
      (extendTyping s) (ofList psi.val.toList) := by rw [hType,hpType,←WithOne.coe_mul,hER]
  have hId : (extendTyping s) (ofList psi.val.toList)*(extendTyping s) (ofList psi.val.toList)=
      (extendTyping s) (ofList psi.val.toList) := by rw [hpType,←WithOne.coe_mul,hI]
  exact count_from_site_family env K (s psi) hK (extendTyping s) hL hpType hLtype hRtype hId
    heA ha ha1 haPow hSmall short alt rfl hp xs hxDis hxPsi hxWidth (by rwa [hxlen]) hxU
    le_rfl (by simpa only [hxlen,M,m] using hMass) (by omega) hWin hUpos hR hP (by rwa [hxlen]) hEnv' hHB' hψBound'

end P11.FixedTyping.LocalPeriod
