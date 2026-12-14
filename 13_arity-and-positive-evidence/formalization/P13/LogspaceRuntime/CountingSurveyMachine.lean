import P13.LogspaceRuntime.IndexedMachine
import P13.DiagnosticSupport.TransitionInductiveCounting

/-! An executable local walk and an ordinal survey. None of their states
contains a list of vertices, a path, or a set of reachable vertices. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

open P11.Complexity.IndexedMachine

abbrev Choice (A : Type*) := Bool ⊕ A
abbrev WalkReg (Q : Type*) := Q × Q × ℕ -- target, current vertex, remaining steps

def walkCode {Q A : Type*} [DecidableEq Q] (d : Q → A → Q) :
    Code (WalkReg Q) (Choice A) Unit
  | (z,p,_), .inl _ => if p=z then some (.inr ()) else none
  | (_,_,0), .inr _ => none
  | (z,p,k+1), .inr a => some (.inl (z,d p a,k))

variable {Q A : Type*} [DecidableEq Q]

private theorem walk_run_sound (d : Q → A → Q) {s : WalkReg Q} {r : Unit}
    (h : Run (walkCode d) s r) : Walk d s.1 s.2.2 s.2.1 := by
    induction h with
    | @halt s a r h =>
      obtain ⟨z,p,k⟩ := s
      cases a with
      | inl v =>
        by_cases hp : p=z
        · subst p; exact .stop k
        · simp [walkCode,hp] at h
      | inr a => cases k <;> simp [walkCode] at h
    | @step s a t r h _ ih =>
      obtain ⟨z,p,k⟩ := s
      cases a with
      | inl v => by_cases hp : p=z <;> simp [walkCode,hp] at h
      | inr a =>
        cases k with
        | zero => simp [walkCode] at h
        | succ k =>
          simp [walkCode] at h
          subst t
          exact .move a ih

theorem walk_run_iff (d : Q → A → Q) (z p : Q) (k : ℕ) :
    Run (walkCode d) (z,p,k) () ↔ Walk d z k p := by
  constructor
  · exact walk_run_sound d
  · intro h
    induction h with
    | stop k => exact Run.halt (a:=.inl false) (by simp [walkCode])
    | move a h ih => exact Run.step (a:=.inr a) rfl ih

def down (vertex : ℕ → Q) : ℕ → List Q
  | 0 => []
  | k+1 => vertex k :: down vertex k

omit [DecidableEq Q] in
theorem mem_down (vertex : ℕ → Q) (x : Q) (k : ℕ) :
    x ∈ down vertex k ↔ ∃ j < k, vertex j=x := by
  induction k with
  | zero => simp [down]
  | succ k ih =>
    rw [down,List.mem_cons,ih]
    constructor
    · rintro (he | ⟨j,hj,h⟩)
      · exact ⟨k,by omega,he.symm⟩
      · exact ⟨j,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases H : j=k
      · subst j; exact Or.inl h.symm
      · exact Or.inr ⟨j,by omega,h⟩

omit [DecidableEq Q] in
theorem nodup_down (vertex : ℕ → Q) (k : ℕ)
    (h : ∀ i j, i<k → j<k → vertex i=vertex j → i=j) :
    (down vertex k).Nodup := by
  induction k with
  | zero => simp [down]
  | succ k ih =>
    rw [down,List.nodup_cons,mem_down]
    refine ⟨?_,ih (fun i j hi hj => h i j (by omega) (by omega))⟩
    rintro ⟨i,hi,he⟩
    have := h i k (by omega) (by omega) he
    omega

abbrev ScanReg := ℕ × ℕ × Bool -- candidates left, successes, flag

def scanEntry (vertex : ℕ → Q) (s : Q) (depth : ℕ) :
    ScanReg → Choice A → Plan ScanReg (WalkReg Q) (ℕ × Bool)
  | (0,c,b), _ => .answer (c,b)
  | (k+1,c,b), .inl false => .again (k,c,b)
  | (k+1,_,_), _ => .invoke (vertex k,s,depth)

def scanResume (vertex : ℕ → Q) (test : Q → Bool) : ScanReg → Unit → Option ScanReg
  | (0,_,_), _ => none
  | (k+1,c,b), _ => some (k,c+1,b || test (vertex k))

def scanCode (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (depth : ℕ)
    (test : Q → Bool) : Code (Frame ScanReg (WalkReg Q)) (Choice A) (ℕ × Bool) :=
  driver (walkCode d) (scanEntry vertex s depth) (scanResume vertex test)

private theorem scan_iter_iff (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (depth : ℕ)
    (test : Q → Bool) (k c : ℕ) (b : Bool) (answer : ℕ × Bool) :
    Iter (walkCode d) (scanEntry vertex s depth) (scanResume vertex test) (k,c,b) answer ↔
      ∃ v h, Survey d s depth test (down vertex k) v h ∧ answer=(c+v,b || h) := by
  induction k generalizing c b answer with
  | zero =>
    constructor
    · intro h
      cases h with
      | answer he =>
        simp [scanEntry] at he
        exact ⟨0,false,.done,by simp [←he]⟩
      | again he => simp [scanEntry] at he
      | invoke he => simp [scanEntry] at he
    · rintro ⟨v,h,hs,he⟩
      simp only [down] at hs
      cases hs
      subst answer
      exact Iter.answer (a:=.inl false) (by simp [scanEntry])
  | succ k ih =>
    constructor
    · intro h
      cases h with
      | @answer _ a _ he =>
        cases a with
        | inl b => cases b <;> simp [scanEntry] at he
        | inr a => simp [scanEntry] at he
      | @again _ a t _ he ht =>
        cases a with
        | inl b' =>
          cases b' with
          | false =>
            simp [scanEntry] at he
            subst t
            obtain ⟨v,h,hv,he⟩ := (ih c b answer).mp ht
            exact ⟨v,h,.skip hv,he⟩
          | true => simp [scanEntry] at he
        | inr a => simp [scanEntry] at he
      | @invoke _ a i x t _ he hw hr ht =>
        have hi : (vertex k,s,depth) = i := by
          cases a with
          | inl b =>
            cases b <;> simp [scanEntry] at he
            exact he
          | inr a => simpa [scanEntry] using he
        subst i
        cases x
        simp [scanResume] at hr
        subst t
        obtain ⟨v,h,hv,he⟩ := (ih (c+1) (b || test (vertex k)) answer).mp ht
        refine ⟨v+1,test (vertex k) || h,.count ((walk_run_iff d _ _ _).mp hw) hv,?_⟩
        simpa only [Nat.add_assoc,Nat.add_comm 1 v,Bool.or_assoc] using he
    · rintro ⟨v,h,hs,he⟩
      subst answer
      simp only [down] at hs
      cases hs with
      | skip hs =>
        exact Iter.again (a:=.inl false) rfl
          ((ih c b _).mpr ⟨_,_,hs,rfl⟩)
      | @count _ _ v h hw hs =>
        refine Iter.invoke (a:=.inl true) rfl ((walk_run_iff d _ _ _).mpr hw) rfl
          ((ih (c+1) (b || test (vertex k)) _).mpr ⟨v,h,hs,?_⟩)
        simp only [Nat.add_assoc,Nat.add_comm 1 v,Bool.or_assoc]

theorem scan_run_iff (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (depth : ℕ)
    (test : Q → Bool) (k c : ℕ) (b : Bool) (answer : ℕ × Bool) :
    Run (scanCode d vertex s depth test) (.inl (k,c,b)) answer ↔
      ∃ v h, Survey d s depth test (down vertex k) v h ∧ answer=(c+v,b || h) :=
  (driver_iff _ _ _).trans (scan_iter_iff d vertex s depth test k c b answer)

theorem survey_run_iff (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (depth : ℕ)
    (test : Q → Bool) (k c : ℕ) (b : Bool) :
    Run (scanCode d vertex s depth test) (.inl (k,0,false)) (c,b) ↔
      Survey d s depth test (down vertex k) c b := by
  rw [scan_run_iff]
  simp

end P11.FixedTyping.LabelledGraph.Stream.Machine
