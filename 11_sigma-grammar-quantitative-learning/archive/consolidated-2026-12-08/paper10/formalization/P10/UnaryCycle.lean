import P10.CongruenceBound
import Mathlib.Data.Nat.ModEq

namespace P10

def unaryCycleSig : Signature where
  Symbol := Bool
  arity b := if b then 1 else 0

private def cycleChild : Fin (unaryCycleSig.arity true) := ⟨0, by decide⟩

def cycleResidue (m : Nat) (hm : 0 < m) (k : Nat) : Fin m :=
  ⟨k % m, Nat.mod_lt k hm⟩

def unaryCycleGrammar (m : Nat) (hm : 0 < m) : RTG unaryCycleSig (Fin m) where
  start i := i.val = 0
  rule i f qs := match f with
    | false => i.val = 0
    | true => qs cycleChild = cycleResidue m hm (i.val + 1)

def unaryCycleObserver (q : Nat) (hq : 0 < q) : Algebra unaryCycleSig (Fin q) where
  op f ps := match f with
    | false => cycleResidue q hq 0
    | true => cycleResidue q hq ((ps cycleChild).val + 1)

def unaryChain : Nat → Term unaryCycleSig
  | 0 => .node false (fun i => Fin.elim0 i)
  | k+1 => .node true (fun _ => unaryChain k)

@[simp] theorem unaryChain_nodes (k : Nat) : (unaryChain k).nodes = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unaryChain,Term.nodes_node]
    change 1 + (∑ _ : Fin 1, (unaryChain k).nodes) = k+1+1
    rw [Fin.sum_univ_one,ih]
    omega

theorem unaryChain_normal (t : Term unaryCycleSig) : ∃ k, t = unaryChain k := by
  induction t with
  | node f cs ih =>
    cases f
    · refine ⟨0,?_⟩
      change @Term.node unaryCycleSig false cs = @Term.node unaryCycleSig false _
      congr 1
      funext i
      exact Fin.elim0 i
    · obtain ⟨k,hk⟩ := ih cycleChild
      refine ⟨k+1,?_⟩
      change @Term.node unaryCycleSig true cs = @Term.node unaryCycleSig true _
      congr 1
      funext i
      have hi : i = cycleChild := @Subsingleton.elim (Fin 1) inferInstance _ _
      exact hi ▸ hk

@[simp] theorem unaryChain_eval (q : Nat) (hq : 0 < q) (k : Nat) :
    (unaryChain k).eval (unaryCycleObserver q hq) = cycleResidue q hq k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cycleResidue q hq (((unaryChain k).eval (unaryCycleObserver q hq)).val+1) = _
    rw [ih]
    apply Fin.ext
    exact (Nat.mod_modEq k q).add_right 1

theorem unaryChain_derives (m : Nat) (hm : 0 < m) (i : Fin m) (k : Nat) :
    (unaryCycleGrammar m hm).Derives i (unaryChain k) ↔ m ∣ i.val + k := by
  induction k generalizing i with
  | zero =>
    constructor
    · intro h
      cases h with
      | node hr _ =>
        change i.val = 0 at hr
        simp [hr]
    · intro hd
      have h0 := Nat.eq_zero_of_dvd_of_lt (by simpa using hd) i.isLt
      exact .node (qs := fun j => Fin.elim0 j) h0 (fun j => Fin.elim0 j)
  | succ k ih =>
    let j := cycleResidue m hm (i.val+1)
    have hh : m ∣ j.val + k ↔ m ∣ i.val + (k+1) := by
      have hi := (Nat.mod_modEq (i.val+1) m).add_right k
      rw [show i.val+(k+1)=i.val+1+k by omega]
      rw [←Nat.modEq_zero_iff_dvd, ←Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => hi.symm.trans h, fun h => hi.trans h⟩
    constructor
    · intro h
      cases h with
      | @node _ _ qs _ hr hc =>
        change qs cycleChild = j at hr
        have hd : (unaryCycleGrammar m hm).Derives (qs cycleChild) (unaryChain k) := hc cycleChild
        rw [hr] at hd
        exact hh.mp ((ih j).mp hd)
    · intro h
      exact .node (qs := fun _ => j) rfl (fun _ => (ih j).mpr (hh.mpr h))

theorem unaryCycle_productive (m : Nat) (hm : 0 < m) (i : Fin m) :
    ∃ k < m, (unaryCycleGrammar m hm).Derives i (unaryChain k) := by
  by_cases hi : i.val = 0
  · exact ⟨0,hm,(unaryChain_derives m hm i 0).mpr (by simp [hi])⟩
  · have hil := i.isLt
    exact ⟨m-i.val,by omega,(unaryChain_derives m hm i _).mpr
      (by rw [show i.val+(m-i.val)=m by omega])⟩

theorem unaryCycle_realizes_small (m q : Nat) (hm : 0 < m) (hq : 0 < q)
    (co : m.Coprime q) (i : Fin m) (p : Fin q) :
    ∃ k < m*q, (unaryCycleGrammar m hm).Derives i (unaryChain k) ∧
      (unaryChain k).eval (unaryCycleObserver q hq) = p := by
  obtain ⟨j,_,hj⟩ := unaryCycle_productive m hm i
  let k := Nat.chineseRemainder co j p.val
  refine ⟨k,Nat.chineseRemainder_lt_mul co j p.val (by omega) (by omega),?_,?_⟩
  · apply (unaryChain_derives m hm i _).mpr
    exact Nat.modEq_zero_iff_dvd.mp ((k.prop.1.add_left i.val).trans ((unaryChain_derives m hm i j).mp hj).modEq_zero_nat)
  · rw [unaryChain_eval]
    apply Fin.ext
    exact (show (k : Nat) % q = p.val % q from k.prop.2).trans (Nat.mod_eq_of_lt p.isLt)

theorem unaryCycle_realizedPairs (m q : Nat) (hm : 0 < m) (hq : 0 < q)
    (co : m.Coprime q) :
    ((unaryCycleGrammar m hm).realizedPairs (unaryCycleObserver q hq)).card = m*q := by
  let g := unaryCycleGrammar m hm
  let a := unaryCycleObserver q hq
  have hu : g.realizedPairs a = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro p
    obtain ⟨k,_,hd,he⟩ := unaryCycle_realizes_small m q hm hq co p.1 p.2
    exact (g.mem_realizedPairs a p).mpr ⟨unaryChain k,hd,he⟩
  change (g.realizedPairs a).card = m*q
  rw [hu]
  simp

theorem unaryChain_from_one (m : Nat) (hm : 0 < m) (k : Nat) :
    (unaryCycleGrammar m hm).Derives (cycleResidue m hm 1) (unaryChain k) ↔ m ∣ k+1 := by
  rw [unaryChain_derives]
  have h := (Nat.mod_modEq 1 m).add_right k
  change m ∣ 1 % m + k ↔ m ∣ k+1
  rw [Nat.add_comm k 1, ←Nat.modEq_zero_iff_dvd, ←Nat.modEq_zero_iff_dvd]
  exact ⟨fun hp => h.symm.trans hp, fun hp => h.trans hp⟩

theorem unaryCycle_ordinary (m : Nat) (hm : 0 < m) :
    (unaryCycleGrammar m hm).ordinaryThickness = m := by
  let g := unaryCycleGrammar m hm
  apply le_antisymm
  · unfold RTG.ordinaryThickness
    apply Finset.sup_le
    intro i _
    obtain ⟨k,hk,hd⟩ := unaryCycle_productive m hm i
    obtain ⟨u,_,he,hmin⟩ := minimumSize_attains ⟨unaryChain k,hd⟩
    rw [←he]
    exact (hmin _ hd).trans (by simpa using Nat.succ_le_of_lt hk)
  · let i := cycleResidue m hm 1
    have hsum : m-1+1 = m := by omega
    have hd : g.Derives i (unaryChain (m-1)) :=
      (unaryChain_from_one m hm _).mpr (by rw [hsum])
    obtain ⟨t,ht,hs⟩ := g.ordinaryThickness_attains i ⟨unaryChain (m-1),hd⟩
    obtain ⟨k,rfl⟩ := unaryChain_normal t
    rw [unaryChain_nodes] at hs
    exact (Nat.le_of_dvd (by omega) ((unaryChain_from_one m hm k).mp ht)).trans hs

theorem unaryCycle_typed (m q : Nat) (hm : 0 < m) (hq : 0 < q)
    (co : m.Coprime q) : (unaryCycleGrammar m hm).typedThickness (unaryCycleObserver q hq) = m*q := by
  let g := unaryCycleGrammar m hm
  let a := unaryCycleObserver q hq
  apply le_antisymm
  · unfold RTG.typedThickness
    apply Finset.sup_le
    intro p _
    obtain ⟨k,hk,hd,he⟩ := unaryCycle_realizes_small m q hm hq co p.1 p.2
    obtain ⟨u,_,hs,hmin⟩ := minimumSize_attains (P := fun t => g.Derives p.1 t ∧ t.eval a = p.2) ⟨unaryChain k,hd,he⟩
    rw [←hs]
    exact (hmin _ ⟨hd,he⟩).trans (by simpa using Nat.succ_le_of_lt hk)
  · let i := cycleResidue m hm 1
    let p := cycleResidue q hq (m*q-1)
    have hpos : 0 < m*q := Nat.mul_pos hm hq
    have hsum : m*q-1+1 = m*q := by omega
    have hd : g.Derives i (unaryChain (m*q-1)) :=
      (unaryChain_from_one m hm _).mpr (hsum ▸ dvd_mul_right m q)
    obtain ⟨t,ht,he,hs⟩ := g.typedThickness_pair_attains a i p
      ⟨unaryChain (m*q-1),hd,unaryChain_eval q hq _⟩
    obtain ⟨k,rfl⟩ := unaryChain_normal t
    rw [unaryChain_nodes] at hs
    have hmdiv := (unaryChain_from_one m hm k).mp ht
    change (unaryChain k).eval (unaryCycleObserver q hq) = p at he
    rw [unaryChain_eval] at he
    have hmod : k ≡ m*q - 1 [MOD q] := congrArg Fin.val he
    have hnext := hmod.add_right 1
    rw [hsum] at hnext
    have hqdiv := Nat.modEq_zero_iff_dvd.mp
      (hnext.trans (dvd_mul_left q m).modEq_zero_nat)
    exact (Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd hmdiv hqdiv)).trans hs

theorem unaryCycle_exact (m q : Nat) (hm : 0 < m) (hq : 2 ≤ q) (co : m.Coprime q) :
    let hq' : 0 < q := by omega
    let g := unaryCycleGrammar m hm
    let a := unaryCycleObserver q hq'
    g.ordinaryThickness = m ∧ (g.realizedPairs a).card = m*q ∧ g.typedThickness a = m*q :=
  ⟨unaryCycle_ordinary m hm, unaryCycle_realizedPairs m q hm (by omega) co,
   unaryCycle_typed m q hm (by omega) co⟩

end P10
