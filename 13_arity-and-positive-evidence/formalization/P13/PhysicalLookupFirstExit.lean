import P13.PhysicalBankSource
import P13.PhysicalFirstExitLink

/-! The verified physical lookup returns the actual input symbol in
finite control. A stable return state yields a first-exit trace, so
callers can consume it directly without replaying a padded run. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem first_exit_of_sticky_replay {q c n B : ℕ} (M : Source q c) (x : Fin n→Bool)
    (exit : Fin q→Bool)
    (sticky : ∀ (p : Config q n) (a : Fin c),atExit exit p=true → TwoTrack.step M x p a=p)
    {p z : Config q n} {as : List (Fin c)}
    (hr : read (TwoTrack.step M x) p as=z) (hEnd : atExit exit z=true)
    (hB : BoundedTrace M x B p as) :
    ∃ bs,bs.length≤as.length ∧ FirstExit M x exit p bs z ∧ BoundedTrace M x B p bs := by
  induction hB generalizing z with
  | nil h =>
    rw [←hr] at hEnd ⊢
    exact ⟨[],le_rfl,.done hEnd,.nil h⟩
  | @cons p a rest hp hTail ih =>
    cases he : atExit exit p with
    | false =>
      obtain ⟨bs,hLen,hExit,hSpace⟩ := ih hr hEnd
      exact ⟨a::bs,by simp only [List.length_cons]; omega,.more he hExit,.cons hp hSpace⟩
    | true =>
      have hEq : read (TwoTrack.step M x) p (a::rest)=p := by
        generalize a::rest=cs
        induction cs with
        | nil => rfl
        | cons d ds ih => rw [read_cons,sticky p d he,ih]
      rw [←hEq.symm.trans hr]
      exact ⟨[],Nat.zero_le _,.done he,.nil hp⟩

def seekExit {C : ℕ} : Fin (Wide.size C+4)→Bool := secondExit (fun _ => true)
def absoluteExit {C : ℕ} : Fin (2+(Wide.size C+4))→Bool := secondExit seekExit
def shiftedExit {C : ℕ} : Fin (2+(2+(Wide.size C+4)))→Bool := secondExit absoluteExit
def lookupExit {C : ℕ} : Fin (Wide.size C+(2+(2+(Wide.size C+4))))→Bool := secondExit shiftedExit

theorem sticky_right {q r c n : ℕ} (M : Source q c) (N : Source r c) (x : Fin n→Bool)
    (f : Fin q→Bool) (g : Fin r→Bool) (resume : Fin q→Fin r)
    (h : ∀ (p : Config r n) a,atExit g p=true → TwoTrack.step N x p a=p)
    (p : Config (q+r) n) (a : Fin c) (hp : atExit (secondExit g) p=true) :
    TwoTrack.step (link M N f resume) x p a=p := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · contradiction
  · contradiction
  cases hs : finSumFinEquiv.symm s with
  | inl u => simp [atExit,secondExit,hs] at hp
  | inr v =>
    have hv : s=rightPC v := finSumFinEquiv.symm.injective (by simp [hs,rightPC])
    subst s
    change TwoTrack.step (link M N f resume) x (mapConfig rightPC (some (some (v,i,j,t)))) a=_
    have hDone : atExit g (some (some (v,i,j,t)))=true :=
      (exit_right_exact (q:=q) g (some (some (v,i,j,t)))).symm.trans hp
    rw [link_second_step,h _ a hDone]
    rfl

theorem sticky_seek {C n : ℕ} (zero addr : Fin C) (x : Fin n→Bool)
    (p : Config (Wide.size C+4) n) (a : Fin 1) (hp : atExit seekExit p=true) :
    TwoTrack.step (seek zero addr) x p a=p := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · contradiction
  · contradiction
  cases hs : finSumFinEquiv.symm s with
  | inl u => simp [atExit,seekExit,secondExit,hs] at hp
  | inr v =>
    have hv : s=rightPC v := finSumFinEquiv.symm.injective (by simp [hs,rightPC])
    subst s
    simp [TwoTrack.step,seek,rightPC,move,moveNat,Counter.put_same]

theorem sticky_lookup {C n : ℕ} (zero addr scratch : Fin C) (x : Fin n→Bool)
    (p : Config (Wide.size C+(2+(2+(Wide.size C+4)))) n) (a : Fin 1) (hp : atExit lookupExit p=true) :
    TwoTrack.step (lookup zero addr scratch) x p a=p := by
  apply sticky_right _ _ x _ _ _ _ p a hp
  intro s k hs
  apply sticky_right _ _ x _ _ _ _ s k hs
  intro t k ht
  apply sticky_right _ _ x _ _ _ _ t k ht
  exact sticky_seek zero scratch x

theorem lookup_first {C n : ℕ} (zero addr scratch : Fin C) (hzs : zero≠scratch)
    (x : Fin n→Bool) (goal i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (ha : value (column addr ws)=goal.val)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤4*(C*ws.length)+i.val+7+(goal.val+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (lookup zero addr scratch) x (b+1+C*ws.length) (lookupStart addr i (b+1) t) as ∧
      FirstExit (lookup zero addr scratch) x lookupExit (lookupStart addr i (b+1) t) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed (readInput x goal) goal b u)))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ (∀ p,p≠scratch → column p out=column p ws) ∧
      (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨as,u,out,hL,hS,hRun,hRows,hLen,hKeep,hFrame⟩ :=
    lookup_replay zero addr scratch hzs x i b t ws hz hl hw hr
  rw [ha] at hL hRun
  rw [lookupResult_exact] at hRun
  have hEnd : atExit lookupExit
      (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed (C:=C) (readInput x goal) goal b u))))=true := by
    simp only [lookupExit,shiftedExit,absoluteExit,exit_right_exact,seekExit,observed,atExit,
      secondExit,rightPC,mapConfig,Equiv.symm_apply_apply]
  obtain ⟨bs,hBs,hExit,hTrace⟩ := first_exit_of_sticky_replay (lookup zero addr scratch) x lookupExit
    (sticky_lookup zero addr scratch x) hRun hEnd hS
  exact ⟨bs,u,out,hBs.trans hL,hTrace,hExit,hRows,hLen,hKeep,hFrame⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
