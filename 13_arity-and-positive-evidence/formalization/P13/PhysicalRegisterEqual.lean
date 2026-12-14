import P13.PhysicalTableRead.TwoTrackWideExit

/-! Exact nondestructive equality on two numeric registers in an
arbitrarily wide physical bank. This tests decoded successor fields
without first constructing a second packed ordinal. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem equal_bits_of_equal_value {u v : List Bool} (hL : u.length=v.length)
    (hV : value u=value v) : u=v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hL.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hL
    | cons b v =>
      have h : u.length=v.length := Nat.succ.inj hL
      cases a <;> cases b <;> simp [value] at hV ⊢
      · exact ih h (by omega)
      · omega
      · omega
      · exact ih h (by omega)

theorem compare_rows_exact {C : ℕ} (a b : Fin C) (f : Bool) (ws : List (Row C)) :
    (evaluate .compare a b f ws).2=ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    have hW : writeCol b (w b) w=w := by
      funext p
      by_cases h : p=b <;> simp [writeCol,h]
    simp [evaluate,Register.cell,ih,hW]

theorem compare_numeric_flag {C : ℕ} (a b : Fin C) (ws : List (Row C)) :
    (evaluate .compare a b false ws).1=decide (value (column a ws)≠value (column b ws)) := by
  have hE := compare_flag a b false ws
  have hV : value (column a ws)=value (column b ws) ↔ column a ws=column b ws :=
    ⟨equal_bits_of_equal_value (by simp [column]),congrArg value⟩
  cases h : (evaluate .compare a b false ws).1 with
  | false =>
    have he := hV.mpr ((hE.mp h).2)
    simp [he]
  | true =>
    have he : value (column a ws)≠value (column b ws) := fun hv => by
      have hf := hE.mpr ⟨rfl,hV.mp hv⟩
      rw [hf] at h
      contradiction
    simp [he]

private theorem rows_agree {C : ℕ} {t u : ℕ→Symbol} {j : ℕ} {ws : List (Row C)}
    (ht : Rows t j ws) (hu : Rows u j ws) (p : ℕ) (hL : j≤p) (hR : p<j+C*ws.length) :
    u p=t p := by
  induction ht with
  | nil => simp at hR; omega
  | @cons j w ws hFirst hRest ih =>
    cases hu with
    | cons hU hUS =>
      by_cases h : p<j+C
      · let col : Fin C := ⟨p-j,by omega⟩
        have he : j+col.val=p := by dsimp [col]; omega
        exact he ▸ (hU col).trans (hFirst col).symm
      · exact ih hUS (by omega) (by simp only [List.length_cons,Nat.mul_succ] at hR; omega)

theorem register_equal_first {C n : ℕ} (a b : Fin C) (x : Fin n→Bool)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t base=marker) (hRows : Rows t (base+1) ws) (hr : t (base+1+C*ws.length)=marker) :
    let P := program (c:=1) .compare a b false
    let start := active (ready a false) i (base+1) t
    let flag := decide (value (column a ws)≠value (column b ws))
    ∃ as : List (Fin 1), as.length≤4*(C*ws.length)+2 ∧
      BoundedTrace P x (base+1+C*ws.length) start as ∧
      FirstExit P x exit start as (active (done flag) i base t) := by
  obtain ⟨as,u,hA,hE,hS,hU,hF⟩ := bank_first_exit .compare a b false (0 : Fin 1) x i base t ws hl hRows hr
  rw [compare_rows_exact] at hU
  have hu : u=t := by
    funext p
    by_cases hp : p≤base ∨ base+C*ws.length<p
    · exact hF p hp
    · exact rows_agree hRows hU p (by omega) (by omega)
  rw [compare_numeric_flag,hu] at hE
  exact ⟨as,hA,hS,hE⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
