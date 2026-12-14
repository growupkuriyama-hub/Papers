import P13.AppendixHeavySelection

/-! Lemma A.3 for arbitrary nullable CFGs. A valid specification
marks only incomparable nonterminal occurrences and retains all
individual replacement choices. -/
namespace P13.AppendixHeavy

open P11.FixedTyping
variable {A N S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]

def constant (S : Type*) [Semigroup S] [Fintype S] [DecidableEq S] (e : S) :=
  2*Fintype.card S+(Fintype.card S+1)*(Fintype.card (Corner e)-1)

theorem marked_antichain_bound (G : GeneralCFG N A) (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (hAll : ∀ e : S,e*e=e → e ∈ K.carrier) {e : S}
    (he : e*e=e) (heK : e∈K.carrier)
    {ss : List (A ⊕ N)} {xs : List (Token A)}
    (hV : Valid G ss xs)
    (hMin : ∀ w : List A,G.Parse ss w → val s w=val s (oldTokens xs) →
      (oldTokens xs).length≤w.length) :
    countSites xs≤constant S e := by
  classical
  letI := P13.AppendixRees.Intrinsic.cornerGroup K e he heK
  let i₀ := P13.AppendixRees.Intrinsic.rowBase K e he heK
  let j₀ := P13.AppendixRees.Intrinsic.colBase K e he heK
  let R := P13.AppendixRees.Intrinsic.rees (he:=he) (heK:=heK)
  let k := Fintype.card S
  let c := Fintype.card (Corner e)
  letI : Nonempty (Corner e) := ⟨⟨e,he,he⟩⟩
  have hPos : 0<c := Fintype.card_pos
  by_contra ho
  have hc : k+(k+1)*c≤countSites xs := by
    change ¬ countSites xs≤2*k+(k+1)*(c-1) at ho
    have hh : c=(c-1)+1 := by omega
    have h : (k+1)*c=(k+1)*(c-1)+(k+1) := (congrArg (fun n => (k+1)*n) hh).trans (Nat.mul_succ ..)
    omega
  obtain ⟨rs,tail,hLen,hSrc,hTail,hGood⟩ := collect_buffers k c xs hV.good hc
  have hLen' : Fintype.card (Corner e)≤(asEntries rs).length := by
    rw [asEntries,List.length_map,hLen]
  have hG : ∀ b∈asEntries rs,Fintype.card S≤b.gap.length := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    exact (hGood z hz).1
  have hS : ∀ b∈asEntries rs,b.short.length<b.old.length := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    exact (hGood z hz).2
  obtain ⟨i,j,hij,_,hLess,hValue⟩ :=
    buffered_interval_exists R s i₀ j₀ he hAll (asEntries rs) (oldTokens tail) hLen' hG hS hTail
  have hW : Replay xs (onlyInterval (asEntries rs) (oldTokens tail) i j) :=
    hSrc ▸ replay_onlyInterval rs tail hij.le
  have hOld : render false (asEntries rs)++oldTokens tail=oldTokens xs := by
    rw [rendering_old,←old_append,hSrc]
  rw [hOld] at hLess hValue
  exact (Nat.not_le_of_gt hLess) (hMin _ (hV.replay hW) hValue.symm)

end P13.AppendixHeavy
