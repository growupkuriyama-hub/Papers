import P13.DiagnosticSupport.CayleyTableInputs

/-! The executable local test. Skip suffixes that cannot reach the
target. Cross-check words by literal concatenation and comparison. -/
namespace P11.FixedTyping.Cayley

open WordWork
variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def compareCompleted (u v w : List A) : Work Bool :=
  let x := u ++ v
  let h := eqWord (x ++ w) (w ++ x)
  ⟨h.value, h.steps + u.length + x.length + w.length + 4⟩

theorem compareCompleted_spec (u v w : List A) :
    (compareCompleted u v w).value = true ↔ listCommutes (u ++ v) w := by
  exact eqWord_spec _ _

theorem compareCompleted_steps (u v w : List A) (n : ℕ)
    (hu : u.length ≤ n) (hv : v.length ≤ n) (hw : w.length ≤ n) :
    (compareCompleted u v w).steps ≤ 7*n+5 := by
  have h := eqWord_steps ((u ++ v) ++ w) (w ++ (u ++ v))
  simp only [List.length_append] at h
  simp only [compareCompleted,List.length_append]
  omega

def attachLetter (a : A) (p : Work (Option (List A))) : Work (Option (List A)) :=
  ⟨p.value.map (List.cons a),p.steps+2⟩

def checkCompleted (p q : Work (Option (List A))) (w : List A) : Work Bool :=
  match p.value, q.value with
  | some u, some v =>
    let h := compareCompleted u v w
    ⟨h.value,p.steps+q.steps+h.steps+2⟩
  | _, none => ⟨true,p.steps+q.steps+2⟩
  | none, some _ => ⟨false,p.steps+q.steps+2⟩

theorem checkCompleted_spec (p q : Work (Option (List A))) (w u : List A)
    (h : p.value = some u) : (checkCompleted p q w).value = true ↔
    ∀ v, q.value = some v → listCommutes (u ++ v) w := by
  cases hq : q.value with
  | none => simp [checkCompleted,h,hq]
  | some v => simp [checkCompleted,h,hq,compareCompleted_spec]

theorem checkCompleted_steps (p q : Work (Option (List A))) (w : List A) (n : ℕ)
    (hp : ∀ u, p.value = some u → u.length ≤ n)
    (hq : ∀ v, q.value = some v → v.length ≤ n) (hw : w.length ≤ n) :
    (checkCompleted p q w).steps ≤ p.steps+q.steps+7*n+7 := by
  cases h : p.value <;> cases k : q.value <;> simp only [checkCompleted,h,k] <;> try omega
  have hb := compareCompleted_steps _ _ _ n (hp _ h) (hq _ k) hw
  omega

def checkAlong (f : A → S) (nodes : List S) (L : List A) (e : S)
    (U V : Table (WithOne S) A) : Work Bool :=
  (get (e : WithOne S) U).thenDo fun name =>
    let w := name.getD []
    both
      (WordWork.all (fun p : S =>
        checkCompleted (get (p : WithOne S) U) (get (p : WithOne S) V) w) nodes)
      (WordWork.all (fun p =>
        WordWork.all (fun a => checkCompleted (get p U)
          (attachLetter a ((get (step f p a) V).thenDo Work.ret)) w) L)
        (vertices nodes))

def localBudget (n a : ℕ) : ℕ :=
  let q := n+1
  let k := 4*q+7*n+15
  2*q+10+n*(k+1)+q*(2+a*(k+1))

theorem checkAlong_steps (f : A → S) (nodes : List S) (L : List A) (e : S)
    (hnodes : ∀ p : S, p ∈ nodes) :
    (checkAlong f nodes L e (prefixes f nodes L).value (suffixes f nodes L e).value).steps ≤
      localBudget nodes.length L.length := by
  let n := nodes.length
  let Q := vertices nodes
  let q := n+1
  let k := 4*q+7*n+15
  let U := (prefixes f nodes L).value
  let V := (suffixes f nodes L e).value
  let w := (get (e : WithOne S) U).value.getD []
  have hlenU : U.length = q := prefixes_length f nodes L
  have hlenV : V.length = q := by simp only [V,suffixes,settle_length,vertices_length]; rfl
  have gu (p : WithOne S) : (get p U).steps ≤ 2*q+1 := hlenU ▸ get_steps p U
  have gv (p : WithOne S) : (get p V).steps ≤ 2*q+1 := hlenV ▸ get_steps p V
  have lu (p : WithOne S) (u : List A) (h : (get p U).value = some u) : u.length ≤ n := by
    change (get p (prefixes f nodes L).value).value = some u at h
    rw [prefix_get f nodes L hnodes] at h
    exact (settle_sound _ _ _ _ _ (vertices_complete nodes hnodes) _ h).2
  have lv (p : WithOne S) (v : List A) (h : (get p V).value = some v) :
      v.length ≤ n-1 :=
    (settle_sound _ _ _ _ _ (vertices_complete nodes hnodes) _ h).2
  have hw : w.length ≤ n := by
    dsimp only [w]
    cases h : (get (e : WithOne S) U).value with
    | none => simp
    | some w => exact lu e w h
  let vtest (p : S) := checkCompleted (get (p : WithOne S) U) (get (p : WithOne S) V) w
  let etest (p : WithOne S) (a : A) := checkCompleted (get p U)
    (attachLetter a ((get (step f p a) V).thenDo Work.ret)) w
  have hb₁ : (WordWork.all vtest nodes).steps ≤ 1+n*(k+1) := by
    apply all_steps
    intro p _
    have h := checkCompleted_steps (get (p : WithOne S) U) (get (p : WithOne S) V) w n
      (lu p) (fun v hv => (lv p v hv).trans (Nat.sub_le _ _)) hw
    have hu := gu p
    have hv := gv p
    dsimp only [vtest,k] at *
    omega
  have hpos : 0 < n := List.length_pos_of_mem (hnodes e)
  have hb₂ : (WordWork.all (fun p => WordWork.all (etest p) L) Q).steps ≤
      1+q*(1+L.length*(k+1)+1) := by
    have hq : Q.length = q := vertices_length nodes
    rw [← hq]
    apply all_steps
    intro p _
    apply all_steps
    intro a _
    have htail (v : List A) (h : (attachLetter a
        ((get (step f p a) V).thenDo Work.ret)).value = some v) : v.length ≤ n := by
      cases hu : (get (step f p a) V).value with
      | none => simp [attachLetter,Work.thenDo,Work.ret,hu] at h
      | some u =>
        have huv : a::u = v := by simpa [attachLetter,Work.thenDo,Work.ret,hu] using h
        rw [← huv,List.length_cons]
        have hb := lv _ u hu
        omega
    have h := checkCompleted_steps (get p U)
      (attachLetter a ((get (step f p a) V).thenDo Work.ret)) w n
      (lu p) htail hw
    have hu := gu p
    have hv := gv (step f p a)
    dsimp only [etest,k,attachLetter,Work.thenDo,Work.ret] at *
    omega
  have hge := gu e
  change (get (e : WithOne S) U).steps +
    ((WordWork.all vtest nodes).steps +
      (WordWork.all (fun p => WordWork.all (etest p) L) Q).steps + 1) + 1 ≤ localBudget _ _
  change _ ≤ 2*q+10+n*(k+1)+q*(2+L.length*(k+1))
  rw [show ∀ x : ℕ, 1+x+1=2+x from fun x => by omega] at hb₂
  omega

section Correctness
variable [Fintype S]

theorem checkAlong_spec (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (nodes : List S) (hN : nodes.Nodup) (hnodes : ∀ p : S, p ∈ nodes)
    (L : List A) (hL : ∀ a, a ∈ L) (e : S) :
    let f := fun a => s (letter a)
    (checkAlong f nodes L e (prefixes f nodes L).value (suffixes f nodes L e).value).value = true
      ↔ CommFibre s e := by
  dsimp only
  let f := fun a => s (letter a)
  let U := (prefixes f nodes L).value
  let V := (suffixes f nodes L e).value
  let M := tableNames s onto nodes hN hnodes L hL e
  let w := M.pref e
  have prefHit (p : WithOne S) : (get p U).value = some (M.pref p) := by
    obtain ⟨u,hu⟩ := prefix_complete s onto nodes hN hnodes L hL p
    change (get p U).value = some u at hu
    change (get p U).value = some ((get p U).value.getD [])
    simp only [hu,Option.getD_some]
  have suffHit (p : S) : ((get (p : WithOne S) V).value = some (M.suff p)) ↔
      ∃ v, run (step f) p v = (e : WithOne S) := by
    constructor
    · intro h
      have hs := settle_sound _ _ _ _ _ (vertices_complete nodes hnodes) _ h
      exact ⟨M.suff p,hs.1⟩
    · intro h
      obtain ⟨v,hv⟩ := suffix_complete f nodes hN hnodes L hL h
      change (get (p : WithOne S) V).value = some v at hv
      change (get (p : WithOne S) V).value = some ((get (p : WithOne S) V).value.getD [])
      simp only [hv,Option.getD_some]
  have vertex (p : S) :
      (checkCompleted (get (p : WithOne S) U) (get (p : WithOne S) V) w).value = true ↔
        ((∃ v, run (step f) p v = (e : WithOne S)) → listCommutes (M.pref p ++ M.suff p) w) := by
    rw [checkCompleted_spec _ _ _ _ (prefHit p)]
    constructor
    · intro h hv
      exact h _ ((suffHit p).mpr hv)
    · intro h v hv
      have he : M.suff p = v := by
        change (get (p : WithOne S) V).value.getD [] = v
        simp only [hv,Option.getD_some]
      subst v
      exact h ((suffHit p).mp hv)
  have edge (p : WithOne S) (a : A) (q : S) (hq : step f p a = (q : WithOne S)) :
      (checkCompleted (get p U) (attachLetter a
        ((get (step f p a) V).thenDo Work.ret)) w).value = true ↔
        ((∃ v, run (step f) q v = (e : WithOne S)) → listCommutes (M.pref p ++ a :: M.suff q) w) := by
    rw [hq,checkCompleted_spec _ _ _ _ (prefHit p)]
    simp only [attachLetter,Work.thenDo,Work.ret]
    cases h : (get (q : WithOne S) V).value with
    | none =>
      exact iff_of_true (fun _ hh => by contradiction) (fun hv => by
        have hh := (suffHit q).mpr hv
        rw [h] at hh
        contradiction)
    | some v =>
      have hv : M.suff q = v := by
        change (get (q : WithOne S) V).value.getD [] = v
        simp only [h,Option.getD_some]
      have hr := (suffHit q).mp (h.trans (congrArg some hv.symm))
      simp [hv,hr]
  have hcheck : (checkAlong f nodes L e U V).value = true ↔
      ∀ x, TestWord M x → listCommutes x w := by
    simp only [checkAlong,Work.thenDo,both,prefHit e,Option.getD_some,Bool.and_eq_true,all_spec]
    change ((∀ p ∈ nodes, (checkCompleted (get (p : WithOne S) U)
      (get (p : WithOne S) V) w).value = true) ∧
        (∀ p ∈ vertices nodes, ∀ a ∈ L,
          (checkCompleted (get p U)
            (attachLetter a ((get (step f p a) V).thenDo Work.ret)) w).value = true))
      ↔ _
    constructor
    · rintro ⟨hves,heds⟩ x hx
      cases hx with
      | vertex p hp => exact (vertex p).mp (hves p (hnodes p)) hp
      | edge p a q eq hp =>
        exact (edge p a q eq).mp (heds p (vertices_complete nodes hnodes p) a (hL a)) hp
    · intro h
      exact ⟨fun p _ => (vertex p).mpr (fun hp => h _ (TestWord.vertex p hp)),
        fun p _ a _ => let ⟨q,hq⟩ := step_old f p a
          (edge p a q hq).mpr (fun hp => h _ (TestWord.edge p a q hq hp))⟩
  change (checkAlong f nodes L e U V).value = true ↔ CommFibre s e
  rw [hcheck,tests_iff_commutes M]
  have hrun (x : PosWord A) :
      run (step f) 1 x.val.toList = (e : WithOne S) ↔ s x = e := by
    rw [run_eq,one_mul,FreeMonoid.ofList_toList,show f = (fun a => s (letter a)) from rfl,
      DirectWordRec.tableTyping_eq_extend,extendTyping_pos]
    exact ⟨Option.some.inj,fun h => congrArg some h⟩
  constructor
  · intro h x y hx hy
    simpa only [FreeMonoid.ofList_toList] using
      (listCommutes_iff _ _).mp (h _ _ ((hrun x).mpr hx) ((hrun y).mpr hy))
  · intro h x y hx hy
    have nonempty (z : List A) (hz : run (step f) 1 z = (e : WithOne S)) :
        FreeMonoid.ofList z ≠ 1 := by
      intro he
      rw [run_eq,he,map_one,one_mul] at hz
      exact WithOne.one_ne_coe hz
    let x' : PosWord A := ⟨FreeMonoid.ofList x,nonempty x hx⟩
    let y' : PosWord A := ⟨FreeMonoid.ofList y,nonempty y hy⟩
    exact (listCommutes_iff _ _).mpr
      (h x' y' ((hrun x').mp hx) ((hrun y').mp hy))

end Correctness
end P11.FixedTyping.Cayley
