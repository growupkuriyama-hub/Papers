import P13.PhysicalBankEmbedding
import P13.PhysicalMaskPower

/-! Quotient/remainder and mask preparation run on selected columns
of one shared physical bank. They never destructively reformat
caller's registers into an isolated tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem division_until_embedded {E n : ℕ} (select : Fin 5↪Fin E)
    (x : Fin n→Bool) (i : Fin (n+2)) (ws : List (Row E))
    (hd : 0 < value (column (select 0) ws)) (hOne : value (column (select 4) ws)=1)
    (hFit : value (column (select 3) ws)+value (column (select 1) ws)/value (column (select 0) ws)
      <2^ws.length) :
    let d := value (column (select 0) ws)
    let a := value (column (select 1) ws)
    ∃ out,Until (liftDriver select divDriver) x divDone
        ⟨0,i,ws⟩ (List.replicate (4*(a/d)+2) 0) ⟨4,i,out⟩ ∧
      value (column (select 1) out)=a%d ∧
      value (column (select 3) out)=value (column (select 3) ws)+a/d ∧
      column (select 0) out=column (select 0) ws ∧
      column (select 4) out=column (select 4) ws ∧
      (∀ k : Fin E,k∉Set.range select → column k out=column k ws) := by
  let d := value (column (select 0) ws)
  let a := value (column (select 1) ws)
  let small := smallRows select ws
  have hd0 : number 0 small=d := congrArg value (select_column select _ _)
  have ha : number 1 small=a/d*d+a%d := by
    rw [show number 1 small=a from congrArg value (select_column select _ _),Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hOne' : number 4 small=1 := (congrArg value (select_column select _ _)).trans hOne
  have hFit' : number 3 small+a/d<2^small.length := by
    simpa only [small,number,select_column,smallRows_length] using hFit
  obtain ⟨out,H,hRem,hQuot,hKeepD,hKeepOne⟩ := division_until x i small d (a/d) (a%d)
    (Nat.mod_lt _ hd) hd0 ha hOne' hFit'
  obtain ⟨ST,ht,htProj,hFrame⟩ := lift_until select divDriver x divDone H ⟨0,i,ws⟩ rfl
  cases ST with
  | mk pc inputHead rows =>
    have hp : pc=4 := congrArg Snapshot.pc htProj
    have hi : inputHead=i := congrArg Snapshot.inputHead htProj
    have hProj : smallRows select rows=out := congrArg Snapshot.rows htProj
    subst pc
    subst inputHead
    rw [←hProj] at hRem hQuot hKeepD hKeepOne
    simp only [number,select_column,small] at hRem hQuot hKeepD hKeepOne
    exact ⟨rows,ht,hRem,hQuot,hKeepD,hKeepOne,hFrame⟩

theorem mask_until_embedded {E n : ℕ} (select : Fin 3↪Fin E)
    (x : Fin n→Bool) (i : Fin (n+2)) (ws : List (Row E))
    (j : ℕ) (hZ : value (column (select 0) ws)=0)
    (hI : value (column (select 1) ws)=j) (hOne : value (column (select 2) ws)=1)
    (hFit : j<ws.length) :
    ∃ out,Until (liftDriver select maskDriver) x maskDone
        ⟨0,i,ws⟩ (List.replicate (2*j+1) 0) ⟨2,i,out⟩ ∧
      value (column (select 2) out)=2^j ∧
      column (select 0) out=column (select 0) ws ∧
      (∀ k : Fin E,k∉Set.range select → column k out=column k ws) := by
  let small := smallRows select ws
  have hZ' : pvalue 0 small=0 := (congrArg value (select_column select _ _)).trans hZ
  have hI' : pvalue 1 small=j := (congrArg value (select_column select _ _)).trans hI
  have hOne' : pvalue 2 small=1 := (congrArg value (select_column select _ _)).trans hOne
  have hFit' : pvalue 2 small*2^j<2^small.length := by
    rw [hOne',Nat.one_mul]
    change 2^j<2^(smallRows select ws).length
    rw [smallRows_length]
    exact Nat.pow_lt_pow_right (by decide) hFit
  obtain ⟨out,H,hV,hZout⟩ := mask_until x i small j hZ' hI' hFit'
  obtain ⟨ST,ht,htProj,hFrame⟩ := lift_until select maskDriver x maskDone H ⟨0,i,ws⟩ rfl
  cases ST with
  | mk pc inputHead rows =>
    have hp : pc=2 := congrArg Snapshot.pc htProj
    have hi : inputHead=i := congrArg Snapshot.inputHead htProj
    have hProj : smallRows select rows=out := congrArg Snapshot.rows htProj
    subst pc
    subst inputHead
    rw [←hProj,hOne',Nat.one_mul] at hV
    rw [←hProj] at hZout
    simp only [pvalue,select_column,small] at hV hZout
    exact ⟨rows,ht,hV,hZout,hFrame⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
