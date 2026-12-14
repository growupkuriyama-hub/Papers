import P13.AppendixHeavyBound

/-! Stage-5 Appendix A.3. Factor every unchanged gap through the
same idempotent. Each independent change then changes just one
factor of an ordered group product. The ambient semigroup is
never cancelled. -/
namespace P13.AppendixHeavy.Stage5

open P11.FixedTyping

variable {A S : Type*}
abbrev Chosen (A : Type*) := Bool × Entry A

private def tag (b : Bool) (xs : List (Entry A)) : List (Chosen A) :=
  xs.map (fun x => (b,x))

private def words (xs : List (Chosen A)) : List A :=
  (xs.map fun x => x.2.gap ++ middle x.1 x.2).flatten

@[simp] private theorem words_append (xs ys : List (Chosen A)) :
    words (xs++ys)=words xs++words ys := by
  simp only [words,List.map_append,List.flatten_append]

@[simp] private theorem words_tag (b : Bool) (xs : List (Entry A)) :
    words (tag b xs)=render b xs := by
  simp only [words,tag,render,List.map_map, Function.comp_def]

private def front (L : List A→WithOne S) (xs : List (Chosen A)) (a : WithOne S) : WithOne S :=
  match xs with
  | [] => a
  | x::_ => L x.2.gap

@[simp] private theorem front_append (L : List A→WithOne S) (xs ys : List (Chosen A))
    (a : WithOne S) : front L (xs++ys) a=front L xs (front L ys a) := by cases xs <;> rfl

@[simp] private theorem front_tag (L : List A→WithOne S) (b : Bool) (xs : List (Entry A))
    (a : WithOne S) : front L (tag b xs) a=front L (tag false xs) a := by cases xs <;> rfl

variable [Semigroup S]

private noncomputable def slots (s : PosWord A →ₙ* S) (L R : List A→WithOne S)
    {e : S} (he : e*e=e) (a : WithOne S) : List (Chosen A)→List (Corner e)
  | [] => []
  | x::xs => Corner.cap he (R x.2.gap * val s (middle x.1 x.2) * front L xs a) ::
      slots s L R he a xs

@[simp] private theorem slots_append (s : PosWord A →ₙ* S) (L R : List A→WithOne S)
    {e : S} (he : e*e=e) (a : WithOne S) (xs ys : List (Chosen A)) :
    slots s L R he a (xs++ys)=slots s L R he (front L ys a) xs++slots s L R he a ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, slots, front_append, ih]

variable [Fintype S] {K : MinimalIdeal S} {e : S} (he : e*e=e) (heK : e∈K.carrier)

omit [Fintype S] in
private theorem value_in_slots [Finite S] (s : PosWord A →ₙ* S) (L R : List A→WithOne S)
    (xs : List (Chosen A)) (tail : List A)
    (hG : ∀ x∈xs,val s x.2.gap=L x.2.gap*(e : WithOne S)*R x.2.gap)
    (hT : val s tail = L tail*(e : WithOne S)*R tail) :
    letI := P13.AppendixRees.Intrinsic.cornerGroup K e he heK
    val s (words xs++tail) =
      front L xs (L tail) * (((slots s L R he (L tail) xs).prod).val : WithOne S) * R tail := by
  letI := P13.AppendixRees.Intrinsic.cornerGroup K e he heK
  induction xs with
  | nil => exact hT
  | cons x xs ih =>
    let g := Corner.cap he (R x.2.gap * val s (middle x.1 x.2) * front L xs (L tail))
    let p := (slots s L R he (L tail) xs).prod
    have ih' := ih (fun z hz => hG z (List.mem_cons_of_mem _ hz))
    have hRight : (e : WithOne S)*(p.val : WithOne S)=(p.val : WithOne S) := by
      rw [←WithOne.coe_mul,p.property.1]
    have hmul : (((g*p).val : S) : WithOne S)=(g.val : WithOne S)*(p.val : WithOne S) :=
      WithOne.coe_mul g.val p.val
    have hword : words (x::xs) ++ tail = x.2.gap ++ (middle x.1 x.2 ++ (words xs ++ tail)) := by
      simp only [words,List.map_cons,List.flatten_cons,List.append_assoc]
    rw [hword,val_append,val_append,hG x List.mem_cons_self,ih']
    change _ = L x.2.gap * (((g*p).val : S) : WithOne S) * R tail
    rw [hmul,show (g.val : WithOne S)=
      (e : WithOne S)*(R x.2.gap * val s (middle x.1 x.2) * front L xs (L tail)) * (e : WithOne S)
      from Corner.coe_cap he _]
    simp only [mul_assoc,hRight,←mul_assoc (e : WithOne S) (p.val : WithOne S) (R tail)]
    rfl

omit [Fintype S] in
private theorem cancel_selected_interval [Finite S] (s : PosWord A →ₙ* S) (L R : List A→WithOne S)
    (a : WithOne S) (pre cut post : List (Entry A)) :
    letI := P13.AppendixRees.Intrinsic.cornerGroup K e he heK
    let product := fun xs => (slots s L R he a xs).prod
    product (tag true pre++tag false cut++tag false post) =
        product (tag true pre++tag true cut++tag false post) →
      product (tag false pre++tag false cut++tag false post) =
        product (tag false pre++tag true cut++tag false post) := by
  letI := P13.AppendixRees.Intrinsic.cornerGroup K e he heK
  dsimp only
  simp only [slots_append,List.prod_append,front_append,front_tag]
  intro h
  have hs := mul_right_cancel h
  have hm := mul_left_cancel hs
  rw [hm]

include he heK in
/-- The two repeated products are compared *inside* the group. The
only yields changed are in the nonempty disagreement interval. -/
theorem buffered_interval_group (s : PosWord A →ₙ* S)
    (hAll : ∀ d : S,d*d=d → d∈K.carrier)
    (xs : List (Entry A)) (tail : List A) [Fintype (Corner e)]
    (hn : Fintype.card (Corner e)≤xs.length)
    (hG : ∀ b∈xs,Fintype.card S≤b.gap.length)
    (hS : ∀ b∈xs,b.short.length<b.old.length) (hT : Fintype.card S≤tail.length) :
    ∃ i j : ℕ,i<j ∧ j≤xs.length ∧
      (onlyInterval xs tail i j).length<(render false xs++tail).length ∧
      val s (render false xs++tail)=val s (onlyInterval xs tail i j) := by
  classical
  letI := P13.AppendixRees.Intrinsic.cornerGroup K e he heK
  have hf (w : List A) (hw : Fintype.card S≤w.length) :
      ∃ a b : WithOne S, val s w=a*(e : WithOne S)*b := by
    obtain ⟨g,hg,rfl'⟩ := long_val_ideal s hAll hw
    rw [rfl']
    exact K.mem_principal e hg
  have hAllFactored (w : List A) :
      ∃ a b : WithOne S,Fintype.card S≤w.length → val s w=a*(e : WithOne S)*b := by
    by_cases h : Fintype.card S≤w.length
    · obtain ⟨a,b,hab⟩ := hf w h
      exact ⟨a,b,fun _ => hab⟩
    · exact ⟨1,1,fun hu => (h hu).elim⟩
  choose L R hFact using hAllFactored
  let prod := fun ys : List (Chosen A) => (slots s L R he (L tail) ys).prod
  let f : Fin (xs.length+1) → Corner e := fun i =>
    prod (tag true (xs.take i)++tag false (xs.drop i))
  have hN : ¬ Function.Injective f := fun hh => by
    have h := Fintype.card_le_of_injective f hh
    rw [Fintype.card_fin] at h
    omega
  unfold Function.Injective at hN
  push_neg at hN
  obtain ⟨i,j,heq,hne⟩ := hN
  have aux {i j : Fin (xs.length+1)} (hij : i.val<j.val) (hEq : f i=f j) :
      val s (render false xs++tail)=val s (onlyInterval xs tail i j) := by
    let pre := xs.take i
    let cut := (xs.drop i).take (j-i)
    let post := xs.drop j
    have hd : xs.drop i=cut++post := drop_decomp xs hij.le
    have hp : xs.take j=pre++cut := prefix_decomp hij.le
    have hs : xs=pre++cut++post := by
      rw [List.append_assoc,←hd,List.take_append_drop]
    have hh : prod (tag true pre++tag false cut++tag false post) =
        prod (tag true pre++tag true cut++tag false post) := by
      unfold f at hEq
      rw [hd,hp] at hEq
      simpa only [tag,List.map_append,List.append_assoc] using hEq
    have hc := cancel_selected_interval he heK s L R (L tail) pre cut post hh
    have hG' (b₀ b₁ b₂ : Bool) : ∀ z∈tag b₀ pre++tag b₁ cut++tag b₂ post,
        val s z.2.gap=L z.2.gap*(e : WithOne S)*R z.2.gap := by
      intro z hz
      apply hFact
      apply hG
      rw [hs]
      have recover (b : Bool) (ws : List (Entry A)) (hz : z∈tag b ws) : z.2∈ws := by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact hx
      rcases List.mem_append.mp hz with h|h
      · rcases List.mem_append.mp h with h|h
        · exact List.mem_append_left _ (List.mem_append_left _ (recover _ _ h))
        · exact List.mem_append_left _ (List.mem_append_right _ (recover _ _ h))
      · exact List.mem_append_right _ (recover _ _ h)
    have hold : words (tag false pre++tag false cut++tag false post)=render false xs := by
      rw [←show tag false xs=tag false pre++tag false cut++tag false post from by rw [hs]; simp only [tag,List.map_append],words_tag]
    have hnew : words (tag false pre++tag true cut++tag false post)++tail =
        onlyInterval xs tail i j := by
      simp only [words_append,words_tag,onlyInterval,pre,cut,post]
    rw [←hold,←hnew,value_in_slots he heK s L R _ tail (hG' false false false) (hFact tail hT),
      value_in_slots he heK s L R _ tail (hG' false true false) (hFact tail hT)]
    dsimp only at hc
    rw [hc]
    simp only [front_append,front_tag]
  have done {i j : Fin (xs.length+1)} (hij : i.val<j.val) (hEq : f i=f j) :
      ∃ i j : ℕ,i<j ∧ j≤xs.length ∧ (onlyInterval xs tail i j).length<(render false xs++tail).length ∧
        val s (render false xs++tail)=val s (onlyInterval xs tail i j) :=
    ⟨i.val,j.val,hij,Nat.le_of_lt_succ j.isLt,interval_improves hij (Nat.le_of_lt_succ j.isLt) hS tail,
      aux hij hEq⟩
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact done h heq
  · exact (hne (Fin.ext h)).elim
  · exact done h heq.symm

omit he heK in
omit [Fintype S] in
/-- Stage-5 heavy antichains, with the same sharp cutoff and actual
parse replay, now using only intrinsic corner-group cancellation. -/
theorem marked_antichain_group {N : Type*} [Fintype S] [DecidableEq S] (G : GeneralCFG N A) (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (hAll : ∀ e : S,e*e=e → e ∈ K.carrier) {e : S}
    (he : e*e=e) (heK : e∈K.carrier)
    {ss : List (A ⊕ N)} {xs : List (Token A)}
    (hV : Valid G ss xs)
    (hMin : ∀ w : List A,G.Parse ss w → val s w=val s (oldTokens xs) →
      (oldTokens xs).length≤w.length) :
    countSites xs≤constant S e := by
  classical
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
    buffered_interval_group he heK s hAll (asEntries rs) (oldTokens tail) hLen' hG hS hTail
  have hW : Replay xs (onlyInterval (asEntries rs) (oldTokens tail) i j) :=
    hSrc ▸ replay_onlyInterval rs tail hij.le
  have hOld : render false (asEntries rs)++oldTokens tail=oldTokens xs := by
    rw [rendering_old,←old_append,hSrc]
  rw [hOld] at hLess hValue
  exact (Nat.not_le_of_gt hLess) (hMin _ (hV.replay hW) hValue.symm)

end P13.AppendixHeavy.Stage5
