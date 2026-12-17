import P10.ThreeLowerCatalog

namespace P10.ThreeLower

private theorem digit_reconstruction (n : Nat) (h : n < 19683) :
    n = 1*((n/1)%3)+3*((n/3)%3)+9*((n/9)%3)+27*((n/27)%3)+81*((n/81)%3)+243*((n/243)%3)+729*((n/729)%3)+2187*((n/2187)%3)+6561*((n/6561)%3) := by omega

theorem table_injective_on_range {m n : Nat} (hm : m < 19683) (hn : n < 19683)
    (he : table m = table n) : m=n := by
  have h0 := congrArg Fin.val (congrFun (congrFun he (2 : A)) (2 : A))
  change (m/1)%3=(n/1)%3 at h0
  have h1 := congrArg Fin.val (congrFun (congrFun he (2 : A)) (1 : A))
  change (m/3)%3=(n/3)%3 at h1
  have h2 := congrArg Fin.val (congrFun (congrFun he (2 : A)) (0 : A))
  change (m/9)%3=(n/9)%3 at h2
  have h3 := congrArg Fin.val (congrFun (congrFun he (1 : A)) (2 : A))
  change (m/27)%3=(n/27)%3 at h3
  have h4 := congrArg Fin.val (congrFun (congrFun he (1 : A)) (1 : A))
  change (m/81)%3=(n/81)%3 at h4
  have h5 := congrArg Fin.val (congrFun (congrFun he (1 : A)) (0 : A))
  change (m/243)%3=(n/243)%3 at h5
  have h6 := congrArg Fin.val (congrFun (congrFun he (0 : A)) (2 : A))
  change (m/729)%3=(n/729)%3 at h6
  have h7 := congrArg Fin.val (congrFun (congrFun he (0 : A)) (1 : A))
  change (m/2187)%3=(n/2187)%3 at h7
  have h8 := congrArg Fin.val (congrFun (congrFun he (0 : A)) (0 : A))
  change (m/6561)%3=(n/6561)%3 at h8
  rw [digit_reconstruction m hm,digit_reconstruction n hn]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem table_enumerates : Function.Surjective (fun i : Fin 19683 => table i.val) := by
  have h := (Fintype.bijective_iff_injective_and_card (fun i : Fin 19683 => table i.val)).mpr
    ⟨fun i j he => Fin.ext (table_injective_on_range i.isLt j.isLt he),
      by simp [Fintype.card_fun]⟩
  exact h.2

end P10.ThreeLower
