import P13.DiagnosticSupport.TransitionTwoWayReductions

/-! The layered DFA construction of Fleischer--Jack, Lemma 4.9,
with two distinct labels for its reset. Counters use zero-based
ordinals here, so the first layer is 0. -/
namespace P13.Diagnostics.FleischerJack
open P11.FixedTyping.LabelledGraph

abbrev Vertex (n : ℕ) := Option (Fin n × Fin n)
abbrev Label (n m : ℕ) := (Fin m × Fin n) ⊕ Bool

def initial {n : ℕ} (q₀ : Fin n) : Vertex n := some (q₀,⟨0,Nat.zero_lt_of_lt q₀.isLt⟩)

def transition {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (final : Fin n→Bool) : Vertex n→Label n m→Vertex n
  | none,_ => none
  | some (q,_),.inr _ => if final q then initial q₀ else none
  | some (q,k),.inl (a,j) =>
      if h : k=j ∧ k.val+1<n ∧ final q=false then
        some (d q a,⟨k.val+1,h.2.1⟩)
      else none

def accepted {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) : Prop :=
  ∃ w, final (read d q₀ w)=true

@[simp] theorem read_dead {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (w : List (Label n m)) :
    read (transition d q₀ f) none w=none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

def resetFree {n m : ℕ} : List (Label n m)→Prop
  | [] => True
  | .inl _::w => resetFree w
  | .inr _::_ => False

private theorem advance_phase {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (w : List (Label n m)) (hW : resetFree w)
    (q k r j : Fin n) (h : read (transition d q₀ f) (some (q,k)) w=some (r,j)) :
    j.val=k.val+w.length := by
  induction w generalizing q k with
  | nil =>
    have e : (q,k)=(r,j) := Option.some.inj h
    simpa only [List.length_nil,Nat.add_zero] using congrArg (fun v : Fin n×Fin n => v.2.val) e.symm
  | cons a w ih =>
    cases a with
    | inr b => exact hW.elim
    | inl qb =>
      obtain ⟨a,b⟩ := qb
      change read (transition d q₀ f) (transition d q₀ f (some (q,k)) (.inl (a,b))) w=_ at h
      by_cases e : k=b ∧ k.val+1<n ∧ f q=false
      · simp only [transition,dif_pos e] at h
        have z := ih hW (d q a) ⟨k.val+1,e.2.1⟩ h
        change j.val=k.val+1+w.length at z
        simp only [List.length_cons]
        omega
      · simp [transition,e] at h

private theorem reset_free_square {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (w : List (Label n m)) (hW : resetFree w) (hn : w≠[]) (p : Vertex n) :
    read (transition d q₀ f) p (w++w)=none := by
  cases w with
  | nil => exact (hn rfl).elim
  | cons a w =>
    cases p with
    | none => apply read_dead
    | some qk =>
      obtain ⟨q,k⟩ := qk
      cases a with
      | inr b => exact hW.elim
      | inl qb =>
        obtain ⟨a,b⟩ := qb
        let T := transition d q₀ f
        let w' : List (Label n m) := .inl (a,b)::w
        change read T (some (q,k)) (w'++w')=none
        rw [read_append]
        by_cases e : k=b ∧ k.val+1<n ∧ f q=false
        · cases hl : read T (some (q,k)) w' with
          | none => apply read_dead
          | some v =>
            obtain ⟨r,j⟩ := v
            have hJ := advance_phase d q₀ f w' hW q k r j hl
            have hNe : j≠b := by
              intro hj
              have hi := e.1
              rw [hj,hi] at hJ
              simp [w'] at hJ
            simp [w',read_cons,T,transition,hNe]
        · have hDie : read T (some (q,k)) w'=none := by
            simp [w',T,transition,e]
          rw [hDie,read_dead]

private theorem dead_after_reset {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (he : ¬accepted d q₀ f)
    (w : List (Label n m)) (hW : ¬resetFree w) (q k : Fin n) (hq : Reach d q₀ q) :
    read (transition d q₀ f) (some (q,k)) w=none := by
  induction w generalizing q k with
  | nil => exact (hW trivial).elim
  | cons a w ih =>
    have hF : f q=false := by
      obtain ⟨u,hu⟩ := hq
      cases hf : f q
      · rfl
      · exact (he ⟨u,by rwa [hu]⟩).elim
    cases a with
    | inr b => simp [transition,hF]
    | inl ab =>
      obtain ⟨a,b⟩ := ab
      by_cases e : k=b ∧ k.val+1<n ∧ f q=false
      · simp only [read_cons,transition,dif_pos e]
        exact ih hW (d q a) ⟨k.val+1,e.2.1⟩ (hq.trans ⟨[a],rfl⟩)
      · simp [transition,e]

private theorem read_square_reset {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (he : ¬accepted d q₀ f) (v w : List (Label n m))
    (hV : ¬resetFree v) (hW : ¬resetFree w) (p : Vertex n) :
    read (transition d q₀ f) p (v++w)=none := by
  induction v generalizing p with
  | nil => exact (hV trivial).elim
  | cons a v ih =>
    simp only [List.cons_append,read_cons]
    cases a with
    | inl _ => exact ih hV _
    | inr b =>
      cases p with
      | none => apply read_dead
      | some qk =>
        obtain ⟨q,k⟩ := qk
        cases h : f q
        · simp [transition,h]
        · have hCat : ¬resetFree (v++w) := by
            intro hR
            apply hW
            clear hV ih
            induction v with
            | nil => exact hR
            | cons a v hi =>
              cases a with
              | inr b => exact hR.elim
              | inl ab => exact hi hR
          simpa only [transition,h,if_true] using
            dead_after_reset d q₀ f he (v++w) hCat q₀
              ⟨0,Nat.zero_lt_of_lt q₀.isLt⟩ ⟨[],rfl⟩

theorem empty_every_square {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (he : ¬accepted d q₀ f) (w : List (Label n m)) (hn : w≠[])
    (p : Vertex n) : read (transition d q₀ f) p (w++w)=none := by
  classical
  by_cases h : resetFree w
  · exact reset_free_square d q₀ f w h hn p
  · exact read_square_reset d q₀ f he w w h h p

private theorem shortest_accept {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (h : accepted d q₀ f) :
    ∃ w, w.length<n ∧ f (read d q₀ w)=true ∧
      ∀ p a s, w=p++a::s→f (read d q₀ p)=false := by
  let A : ℕ→Prop := fun j => ∃ w : List (Fin m),w.length=j ∧ f (read d q₀ w)=true
  have hex : ∃ k,A k := by obtain ⟨w,hw⟩ := h; exact ⟨w.length,w,rfl,hw⟩
  classical
  obtain ⟨w,hw,hf⟩ := Nat.find_spec hex
  obtain ⟨u,hu,huL⟩ := (reach_iff_short d q₀ (read d q₀ w)).mp ⟨w,rfl⟩
  rw [Fintype.card_fin] at huL
  have hmin : Nat.find hex≤u.length := Nat.find_min' hex ⟨u,rfl,by rwa [hu]⟩
  refine ⟨w,by omega,hf,?_⟩
  intro p a s hW
  cases hF : f (read d q₀ p)
  · rfl
  · have hMin : Nat.find hex≤p.length := Nat.find_min' hex ⟨p,rfl,hF⟩
    rw [hW,List.length_append,List.length_cons] at hw
    omega

def tag {n m : ℕ} (fallback : Fin n) (k : ℕ) : List (Fin m)→List (Label n m)
  | [] => []
  | a::w => .inl (a,if h : k<n then ⟨k,h⟩ else fallback) :: tag fallback (k+1) w

private theorem tag_run {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (w : List (Fin m)) (q k : Fin n) (hL : k.val+w.length<n)
    (hPref : ∀ p a s,w=p++a::s→f (read d q p)=false) :
    ∃ j : Fin n, j.val=k.val+w.length ∧
      read (transition d q₀ f) (some (q,k)) (tag q₀ k.val w)=some (read d q w,j) := by
  induction w generalizing q k with
  | nil => exact ⟨k,by simp,rfl⟩
  | cons a w ih =>
    have hn : k.val+1<n := by simp only [List.length_cons] at hL; omega
    let k' : Fin n := ⟨k.val+1,hn⟩
    have hPref' : ∀ p b s,w=p++b::s→f (read d (d q a) p)=false := by
      intro p b s h
      exact hPref (a::p) b s (congrArg (List.cons a) h)
    obtain ⟨j,hJ,hRun⟩ := ih (d q a) k'
      (by simp only [List.length_cons] at hL; dsimp [k']; omega) hPref'
    refine ⟨j,by simp only [List.length_cons]; dsimp [k'] at hJ; omega,?_⟩
    have hF : f q=false := hPref [] a w rfl
    simpa [tag,k.isLt,transition,hn,hF,k'] using hRun

theorem accepted_internal_branch {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (h₀ : f q₀=false) (h : accepted d q₀ f) :
    ∃ p, Mergeable (transition d q₀ f) p ∧ InternalBranch (pairStep (transition d q₀ f)) p := by
  obtain ⟨w,hL,hF,hPref⟩ := shortest_accept d q₀ f h
  let k : Fin n := ⟨0,Nat.zero_lt_of_lt q₀.isLt⟩
  obtain ⟨j,_,hRun⟩ := tag_run d q₀ f w q₀ k (by simpa [k] using hL) hPref
  let p : Vertex n×Vertex n := (some (read d q₀ w,j),none)
  let T := transition d q₀ f
  let a : Label n m := .inr false
  let b : Label n m := .inr true
  have ha : pairStep T p a=(initial q₀,none) := by simp [p,T,a,pairStep,transition,hF]
  have hb : pairStep T p b=(initial q₀,none) := by simp [p,T,b,pairStep,transition,hF]
  have hBack : Reach (pairStep T) (initial q₀,none) p := by
    refine ⟨tag q₀ 0 w,?_⟩
    rw [read_pairStep,read_dead]
    exact congrArg (fun x => (x,none)) hRun
  refine ⟨p,⟨by simp [p],none,[a,a],?_⟩,a,b,by simp [a,b],ha.symm ▸ hBack,hb.symm ▸ hBack⟩
  change pairStep T (pairStep T p a) a=(none,none)
  rw [ha]
  simp [pairStep,T,a,transition,initial,h₀]

theorem branch_iff_accepted {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (h₀ : f q₀=false) :
    (∃ p, Mergeable (transition d q₀ f) p ∧ InternalBranch (pairStep (transition d q₀ f)) p) ↔
      accepted d q₀ f := by
  refine ⟨?_,accepted_internal_branch d q₀ f h₀⟩
  intro h
  by_contra hn
  obtain ⟨p,hM,a,_,_,⟨u,hu⟩,_⟩ := h
  let T := transition d q₀ f
  have hLoop : read (pairStep T) p (a::u)=p := hu
  have hTwice : read (pairStep T) p ((a::u)++(a::u))=p := by rw [read_append,hLoop,hLoop]
  have hx := empty_every_square d q₀ f hn (a::u) (by simp) p.1
  have hy := empty_every_square d q₀ f hn (a::u) (by simp) p.2
  rw [read_pairStep,hx,hy] at hTwice
  exact hM.1 ((congrArg Prod.fst hTwice).symm.trans (congrArg Prod.snd hTwice))

private def vertexCode (n : ℕ) : Fin (n*n+1) ≃ Vertex n :=
  (finSuccEquiv (n*n)).trans finProdFinEquiv.symm.optionCongr

private def labelCode (n m : ℕ) : Fin (m*n+2) ≃ Label n m :=
  finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr finTwoEquiv)

def table {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (f : Fin n→Bool) :
    Fin (n*n+1)→Fin (m*n+2)→Fin (n*n+1) :=
  fun p a => (vertexCode n).symm (transition d q₀ f (vertexCode n p) (labelCode n m a))

private theorem map_read_equiv {V U A B : Type*} (e : V≃U) (l : A≃B)
    (d : U→B→U) (d' : V→A→V) (h : ∀ p a,e (d' p a)=d (e p) (l a))
    (p : V) (w : List A) : e (read d' p w)=read d (e p) (w.map l) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simpa only [List.map_cons,read_cons,h] using ih (d' p a)

private theorem reach_equiv {V U A B : Type*} (e : V≃U) (l : A≃B)
    (d : U→B→U) (d' : V→A→V) (h : ∀ p a,e (d' p a)=d (e p) (l a))
    (p q : V) : Reach d' p q ↔ Reach d (e p) (e q) := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.map l,by rw [←map_read_equiv e l d d' h,hw]⟩
  · rintro ⟨w,hw⟩
    refine ⟨w.map l.symm,e.injective ?_⟩
    rw [map_read_equiv e l d d' h,List.map_map]
    have he : (fun b => l (l.symm b))=id := funext l.apply_symm_apply
    change read d (e p) (w.map (fun b => l (l.symm b)))=e q
    rwa [he,List.map_id]

private theorem branch_equiv {V U A B : Type*} (e : V≃U) (l : A≃B)
    (d : U→B→U) (d' : V→A→V) (h : ∀ p a,e (d' p a)=d (e p) (l a)) :
    (∃ p,Mergeable d' p ∧ InternalBranch (pairStep d') p) ↔
      ∃ p,Mergeable d p ∧ InternalBranch (pairStep d) p := by
  let ep := e.prodCongr e
  have hp (p : V×V) (a : A) : ep (pairStep d' p a)=pairStep d (ep p) (l a) := by
    change (e (d' p.1 a),e (d' p.2 a))=(d (e p.1) (l a),d (e p.2) (l a))
    rw [h,h]
  have hM (p : V×V) : Mergeable d' p ↔ Mergeable d (ep p) := by
    constructor
    · rintro ⟨hn,z,hz⟩
      exact ⟨fun he => hn (e.injective he),e z,(reach_equiv ep l _ _ hp p (z,z)).mp hz⟩
    · rintro ⟨hn,z,hz⟩
      refine ⟨fun he => hn (congrArg e he),e.symm z,(reach_equiv ep l _ _ hp p _).mpr ?_⟩
      change Reach (pairStep d) (ep p) (e (e.symm z),e (e.symm z))
      simpa using hz
  have hB (p : V×V) : InternalBranch (pairStep d') p ↔ InternalBranch (pairStep d) (ep p) := by
    constructor
    · rintro ⟨a,b,hn,ha,hb⟩
      refine ⟨l a,l b,fun he => hn (l.injective he),?_,?_⟩
      · simpa only [hp] using (reach_equiv ep l _ _ hp _ _).mp ha
      · simpa only [hp] using (reach_equiv ep l _ _ hp _ _).mp hb
    · rintro ⟨a,b,hn,ha,hb⟩
      refine ⟨l.symm a,l.symm b,fun he => hn (l.symm.injective he),?_,?_⟩
      · exact (reach_equiv ep l _ _ hp _ _).mpr (by simpa only [hp,Equiv.apply_symm_apply] using ha)
      · exact (reach_equiv ep l _ _ hp _ _).mpr (by simpa only [hp,Equiv.apply_symm_apply] using hb)
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ⟨ep p,(hM p).mp hp,(hB p).mp hq⟩
  · rintro ⟨p,hp,hq⟩
    exact ⟨ep.symm p,(hM _).mpr (by simpa only [Equiv.apply_symm_apply] using hp),
      (hB _).mpr (by simpa only [Equiv.apply_symm_apply] using hq)⟩

theorem table_condition_iff_empty {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (h₀ : f q₀=false) :
    TableCondition (table d q₀ f) ↔ ¬accepted d q₀ f := by
  obtain ⟨K⟩ := generated_ideal_exists (table d q₀ f) (by omega)
  have hr := branch_equiv (vertexCode n) (labelCode n m) (transition d q₀ f)
    (table d q₀ f) (fun p a => (vertexCode n).apply_symm_apply _)
  have he := (Generated.failure_iff_branch (table d q₀ f) K).trans (hr.trans (branch_iff_accepted d q₀ f h₀))
  classical
  exact (tableCondition_iff _ K).trans (by simpa only [not_not] using not_congr he)

/-- The positive route as stated in the manuscript: the two literal
words induce the same idempotent, whose image contains two points,
and the two words do not commute. -/
theorem accepted_alias_idempotent {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (h : accepted d q₀ f) :
    let T := transition d q₀ f
    ∃ u : List (Label n m),
      let w := u++[.inr false]
      let v := u++[.inr true]
      (∀ p,read T p w=read T p v) ∧
      (∀ p,read T p (w++w)=read T p w) ∧
      read T (initial q₀) w=initial q₀ ∧ read T none w=none ∧
      w++v≠v++w := by
  obtain ⟨w,hL,hF,hPref⟩ := shortest_accept d q₀ f h
  let k : Fin n := ⟨0,Nat.zero_lt_of_lt q₀.isLt⟩
  obtain ⟨j,_,hRun⟩ := tag_run d q₀ f w q₀ k (by simpa [k] using hL) hPref
  let T := transition d q₀ f
  let u : List (Label n m) := tag q₀ 0 w
  let a : Label n m := .inr false
  let b : Label n m := .inr true
  have hAlias (p : Vertex n) : T p a=T p b := by
    cases p <;> rfl
  have hImage (p : Vertex n) : T p a=none ∨ T p a=initial q₀ := by
    cases p with
    | none => exact .inl rfl
    | some qk =>
      obtain ⟨q,k⟩ := qk
      cases h : f q <;> simp [T,a,transition,h]
  have hFixed : read T (initial q₀) (u++[a])=initial q₀ := by
    rw [read_append]
    change read T (some (q₀,k)) u=_ at hRun
    change read T (read T (some (q₀,k)) u) [a]=_
    rw [hRun]
    simp [T,a,transition,hF]
  refine ⟨u,?_,?_,hFixed,read_dead d q₀ f _,?_⟩
  · intro p
    rw [read_append,read_append]
    exact hAlias _
  · intro p
    rw [read_append]
    cases hImage (read T p u) with
    | inl hD =>
      have hE : read T p (u++[a])=none := by simpa only [read_append,read_cons,read_nil] using hD
      rw [hE,read_dead]
    | inr hI =>
      have hE : read T p (u++[a])=initial q₀ := by simpa only [read_append,read_cons,read_nil] using hI
      rw [hE,hFixed]
  · intro hE
    have ht := congrArg List.getLast? hE
    change ((u++[a])++(u++[b])).getLast?=((u++[b])++(u++[a])).getLast? at ht
    simp only [List.append_assoc,List.getLast?_append,List.getLast?_singleton,Option.some_or] at ht
    exact (by simp [a,b] : a≠b) (Option.some.inj ht).symm

end P13.Diagnostics.FleischerJack
