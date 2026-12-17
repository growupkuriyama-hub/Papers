import P11.CFGTypedExtremality
import P11.LocalPeriodPieceReplacement
import P11.CFGSliceRepresentativeTransport
import P11.AlignedBlockCells

/-! Short representatives of arbitrary transient types in the
original positive binary CFG, by applying the new local bound
to the genuine factors of a single extremal derivation. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG AlignedBlocks BinaryCFG.LiteralExtension FreeMonoid

variable {A N S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] [Fintype N]
variable {G : BinaryCFG N A} {X Y : N}

def transientCost (D states r minimumSize labels T : ℕ) : ℕ :=
  let P := labels^3*T
  let L := localPowerConstant D states r minimumSize*P*(labels*P^2)^2
  2*(states+1)*max D (D*L)+D

private theorem expands_pure {D : ℕ} (a : Block A D) (u : List (Block A D))
    (ha : AllA a u) : expand u=powerWord a.val u.length := by
  have h := allA_power ha
  have he := congrArg (expandHom A D) h
  rw [map_pow] at he
  have hx : expandHom A D (FreeMonoid.of a)=ofList a.val := by simp [expandHom]
  have hu : expandHom A D (ofList u)=ofList (expand u) := rfl
  rw [hu] at he
  exact ofList.injective (he.trans (by rw [hx,powerWord_ofList]))

/-- Every transient type has a distribution representative with
degree-27 size in the normalized grammar's two size variables. -/
theorem transient_representative_by_local_period
    (s : PosWord A →ₙ* S) (K : MinimalIdeal S) (hF : FibreCondition K s)
    (onto : Function.Surjective s) (hSub : WordSubst G.lang (extendTyping s))
    {D r T : ℕ} (hD : 0<D) (hr : 0<r) (hT : 0<T)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hid : ∀ x : WithOne S, x^r*x^r=x^r)
    (short : ShortChoice G T)
    (reach : ParseContext G X Y) (hInit : Y∈G.initial)
    (p : Parse G X) (hOut : ¬liftedIdeal K (extendTyping s (ofList p.yield))) :
    ∃ w : List A, w≠[] ∧ w.length≤transientCost D (Fintype.card S) r
      (Nat.card K.carrier) (Fintype.card N) T ∧
      extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      WordDist G.lang (ofList p.yield) (ofList w) := by
  classical
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  letI : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
  let t := extendTyping s
  let tD := extendTyping (sliceTyping s hD)
  let N₀ := Fintype.card N
  let P := N₀^3*T
  let C := max D (D*(localPowerConstant D (Fintype.card S) r (Nat.card K.carrier)*P*(N₀*P^2)^2))
  obtain ⟨q,hEq,hBest,hqHeight⟩ := p.exists_typed_shortest_bounded_height t
  have hFp : Fintype.card (WithOne S)=Fintype.card S+1 := Fintype.card_option
  rw [hFp] at hqHeight
  let env := AcceptingEnvelope.ofContext reach hInit
  have hh := hSub hEq ⟨ofList env.left,ofList env.right,
    by simpa only [ofList_append] using env.accepts q,
    by simpa only [ofList_append] using env.accepts p⟩
  have hqOut : ¬liftedIdeal K (t (ofList q.yield)) := hEq ▸ hOut
  let b := q.yield.length-q.yield.length%D
  let core := q.yield.take b
  let rem := q.yield.drop b
  have hCore : q.yield=core++rem := (List.take_append_drop b q.yield).symm
  have hRem : rem.length<D := by
    have hmod := Nat.mod_lt q.yield.length hD
    simp only [rem,List.length_drop,b]
    omega
  have hCoreD : D∣core.length := by
    have hB : core.length=b := by simp [core, b,Nat.min_eq_left (Nat.sub_le ..)]
    rw [hB]
    exact ⟨q.yield.length/D,by have := Nat.mod_add_div q.yield.length D; dsimp only [b]; omega⟩
  obtain ⟨bs,hbs⟩ := exists_blocks_of_dvd hCoreD
  have hQ : q.yield=expand bs++rem := by rw [hbs]; exact hCore
  have hBOut : ¬liftedIdeal K (1*wordValue tD bs) := by
    rw [one_mul]
    change ¬liftedIdeal K (extendTyping (sliceTyping s hD) (ofList bs))
    rw [extend_sliceTyping]
    intro h
    apply hqOut
    rw [hQ,ofList_append,map_mul]
    exact (liftedIdeal_mul K).mul_right h
  obtain ⟨cov⟩ := jump_piece_cover tD (liftedIdeal_mul K)
    (pureFibre_of_aligned hD s K hF hnames) hr hid 1 bs hBOut
  let ps := cov.pieces.map expand
  have hFlatten : ps.flatten=expand bs := by
    rw [←cov.spell]
    have he (ys : List (List (Block A D))) : (ys.map expand).flatten=expand ys.flatten := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons,List.flatten_cons,ih,expand_append]
    exact he _
  have hQ' : q.yield=[]++ps.flatten++rem := by simpa only [List.nil_append,hFlatten] using hQ
  have hPs : ps.length≤2*(Fintype.card S+1) := by
    simpa only [ps,List.length_map,hFp] using cov.count_le
  have hOracle : ∀ u∈ps, ∀ l rr, []++ps.flatten++rem=l++u++rr →
      ∃ w : List A, w≠[] ∧ w.length≤C ∧ t (ofList w)=t (ofList u) ∧
        WordDist G.lang (ofList u) (ofList w) := by
    intro u hu l rr he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    have hxPos := List.length_pos_iff.mpr (cov.nonempty x hx)
    rcases cov.admissible x hx with h₁ | ⟨a,ha,hAll⟩
    · have hl := expand_length (D:=D) x
      rw [h₁,Nat.one_mul] at hl
      exact ⟨expand x,List.length_pos_iff.mp (hl.symm ▸ hD),(hl.trans_le (Nat.le_max_left ..)),
        rfl,WordDist.refl _⟩
    have hraw := expands_pure a x hAll
    let e := sliceTyping s hD (letter a)
    have heId : e*e=e := ha.1
    have haType : t (ofList a.val)=(e : WithOne S) := by
      have h := extend_sliceTyping hD s (letter a).val
      rw [extendTyping_pos] at h
      change ((e : S) : WithOne S)=t (expandHom A D (ofList [a])) at h
      simpa [expandHom] using h.symm
    have hLen : a.val.length=D := a.property
    have haPos : 0<a.val.length := hLen.symm ▸ hD
    have hOcc : q.yield=l++powerWord a.val x.length++rr := by rw [hQ',he,hraw]
    obtain ⟨j,hj,hJ,hJT,hJD⟩ := local_power_representative short reach hInit K s hF onto
      hSub hBest heId haType hr (corner_power_of_uniform heId hr hid) haPos hT hqHeight hOcc hxPos
    have hw := powerWord_ofList a.val j
    have ho := powerWord_ofList a.val x.length
    refine ⟨powerWord a.val j,List.length_pos_iff.mp ?_,?_,?_,?_⟩
    · rw [powerWord_length]
      exact Nat.mul_pos hj haPos
    · rw [powerWord_length,hLen]
      exact (Nat.mul_le_mul_right _ (by simpa only [hLen] using hJ)).trans
        (by rw [Nat.mul_comm]; exact Nat.le_max_right ..)
    · rw [hw,hraw,ho,hJT]
      have hp (k : ℕ) : (e : WithOne S)^(k+1)=(e : WithOne S) := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ (e : WithOne S) (k+1),ih,←WithOne.coe_mul,heId]
      obtain ⟨k,hpow⟩ := Nat.exists_eq_succ_of_ne_zero hxPos.ne'
      rw [map_pow,haType,hpow]
      exact (hp k).symm
    · simpa only [hraw,ho,hw] using hJD
  obtain ⟨v,hvEmpty,hvLen,hvType,hvDist⟩ := replace_fixed_pieces t ps rem [] C hOracle
  have hne : v++rem≠[] := by
    intro h
    obtain ⟨hv,hr⟩ := List.append_eq_nil_iff.mp h
    have hh := hvEmpty.mp hv
    apply q.yield_ne_nil
    simp [hQ',hh,hr]
  refine ⟨v++rem,hne,?_,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (hvLen.trans (Nat.mul_le_mul_right _ hPs)) hRem.le
  · rw [hEq.symm,hQ',List.nil_append,ofList_append,ofList_append,map_mul,map_mul,hvType]
  · apply hh.symm.trans
    rw [hQ',List.nil_append,ofList_append,ofList_append]
    exact hvDist.append_right _

end P11.FixedTyping.LocalPeriod
