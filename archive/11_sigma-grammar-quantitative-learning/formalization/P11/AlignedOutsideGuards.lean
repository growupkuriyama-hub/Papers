import P11.AlignedOutsideFibres
import P11.GuardedCriterion

/-! Transfer the guarded threshold without assuming that the
aligned-block typing is onto the original semigroup. Surjectivity
is used only for the raw typing in the corner argument. -/

namespace P11.FixedTyping

open FreeMonoid BinaryCFG

variable {A B S : Type*} [Semigroup S]

theorem guards_raw_decomposition (s : PosWord B →ₙ* S) {a : B} {q : ℕ} {w : List B}
    (h : Guards a q w) :
    ∃ xs : List (WithOne S × PosWord B), ∃ t : WithOne S,
      xs.length=q ∧ guardedRaw s a xs t=extendTyping s (ofList w) ∧
      ∀ x ∈ xs, ∃ b ∈ x.2.val.toList, b≠a := by
  induction h with
  | zero w =>
    exact ⟨[],extendTyping s (ofList w),rfl,by simp [guardedRaw], by simp⟩
  | suc pre mid tail hmid _ ih =>
    obtain ⟨xs,t,hlen,he,hn⟩ := ih
    have hne : ofList mid≠1 := by
      intro heq
      have hnil : mid=[] := congrArg toList heq
      obtain ⟨b,hb,_⟩ := hmid
      exact List.not_mem_nil (hnil ▸ hb)
    let v : PosWord B := ⟨ofList mid,hne⟩
    let u := extendTyping s (ofList pre)
    have hv : (letter a * v * letter a).val=ofList ([a]++mid++[a]) := by rfl
    have hg : (s (letter a * v * letter a) : WithOne S) =
        extendTyping s (ofList ([a]++mid++[a])) := by
      rw [← hv,extendTyping_pos]
    refine ⟨(u,v)::xs,t,by simp [hlen],?_,?_⟩
    · have ht : guardedRaw s a ((u,v)::xs) t =
        u*(s ((letter a*v)*letter a) : WithOne S)*guardedRaw s a xs t := by
        simp only [guardedRaw,List.map_cons,List.prod_cons,mul_assoc]
      rw [ht,he,hg]
      simp only [u,ofList_append,map_mul,mul_assoc]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hmid
      · exact hn x hx

private theorem extend_guard_ends (s : PosWord B →ₙ* S) {a : B} {w : List B} {e : S}
    (he : e*e=e) (ha : s (letter a)=e) (hl : Starts a w) (hr : Ends a w) :
    (e : WithOne S)*extendTyping s (ofList w)*(e : WithOne S)=extendTyping s (ofList w) := by
  have ha' : extendTyping s (of a)=(e : WithOne S) :=
    (extendTyping_pos s (letter a)).trans (congrArg (fun x : S => (x : WithOne S)) ha)
  have hleft : (e : WithOne S)*extendTyping s (ofList w)=extendTyping s (ofList w) := by
    obtain ⟨t,rfl⟩ := hl
    rw [ofList_cons,map_mul,ha',← mul_assoc,← WithOne.coe_mul,he]
  have hright : extendTyping s (ofList w)*(e : WithOne S)=extendTyping s (ofList w) := by
    obtain ⟨t,rfl⟩ := hr
    rw [ofList_append,map_mul]
    change extendTyping s (ofList t)*extendTyping s (of a)*(e : WithOne S)=extendTyping s (ofList t)*extendTyping s (of a)
    rw [ha',mul_assoc,← WithOne.coe_mul,he]
  rw [hleft,hright]

/-- The finite-corner threshold, stated with a separate typing for the
actual guards. Its proof uses only the fibre at the chosen idempotent
for that guard typing. -/
theorem guarded_with_ambient_typing [Fintype S] [DecidableEq S]
    (raw : PosWord A →ₙ* S) (onto : Function.Surjective raw)
    (blk : PosWord B →ₙ* S) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre raw f)
    {a : B} {e : S} (he : e*e=e) (ha : blk (letter a)=e) (hfb : CommFibre blk e) :
    GuardHypothesis (extendTyping blk) K a (Fintype.card S+1) := by
  intro w hstart hend hg
  obtain ⟨xs,t,hn,ht,hx⟩ := guards_raw_decomposition blk hg
  letI := Corner.monoid e he
  let ys := xs.map (fun (u,w) => (Corner.cap he u,guardedValue blk he w))
  have hys : ∀ p ∈ ys, ¬IsUnit p.2 := by
    intro p hp
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hp
    exact guardedValue_nonunit blk he hfb ha x.2 (hx _ hx')
  have hCard : Fintype.card S<ys.length := by
    simp only [ys,List.length_map,hn]
    omega
  have hm := corner_interleaved_mem_ideal raw onto K.carrier K.mul_mem_left K.mul_mem_right
    hF e he ys (Corner.cap he t) hys hCard
  let c : Corner e := (ys.map fun u => u.1*u.2).prod*Corner.cap he t
  have hEq : (c.val : WithOne S)=extendTyping blk (ofList w) := by
    simp only [c,ys,List.map_map,Function.comp_def]
    rw [guardedRaw_cap blk he ha,ht,extend_guard_ends blk he ha hstart hend]
  exact ⟨c.val,hm,hEq.symm⟩

namespace AlignedBlocks

theorem outside_letter_guard [Fintype S] [DecidableEq S]
    {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (K : MinimalIdeal S) (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    (a : Block A D) (ha : OutsideLetter hD s K a) :
    let blk := sliceTyping s hD
    blk (letter a)*blk (letter a)=blk (letter a) ∧
      GuardHypothesis (extendTyping blk) K a (Fintype.card S+1) := by
  exact ⟨ha.1,guarded_with_ambient_typing s onto _ K hF ha.1 rfl
    (aligned_fibre_commutes hD s (hF _ ha.1 ha.2))⟩

end AlignedBlocks
end P11.FixedTyping
