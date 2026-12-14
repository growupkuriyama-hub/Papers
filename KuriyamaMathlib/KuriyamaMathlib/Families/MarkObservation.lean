import KuriyamaMathlib.Families.BracketedCFG
import KuriyamaMathlib.Families.UnaryFrames

/-! The precise nonempty-word mark observer s_U of paper 09, with a fresh
empty-word value. Both unary bracket letters are marks. The Bool value is
false for 1 and true for zeta; Option.none is the newly adjoined identity. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def markLetter : Letter → Bool
  | unaryOpen | unaryClose => true
  | _ => false

def hasMark (w : Word Letter) : Bool := w.any markLetter

theorem hasMark_append (x y : Word Letter) :
    hasMark (x ++ y) = (hasMark x || hasMark y) := by
  simp [hasMark, List.any_append]

def markObs (w : Word Letter) : Option Bool :=
  if w = [] then none else some (hasMark w)

def markMul : Option Bool → Option Bool → Option Bool
  | none, b => b
  | some a, none => some a
  | some a, some b => some (a || b)

theorem markObs_append (x y : Word Letter) :
    markObs (x ++ y) = markMul (markObs x) (markObs y) := by
  cases x with
  | nil => simp [markObs, markMul]
  | cons a x =>
    cases y with
    | nil => simp [markObs, markMul]
    | cons b y =>
      simp [markObs, markMul]
      exact hasMark_append (a :: x) (b :: y)

def Tree.marked : {n : Nat} → Tree n → Bool
  | _, .leaf => false
  | _, .unary _ => true
  | _, .binary l r => l.marked || r.marked

theorem Tree.hasMark_serialize {n : Nat} (t : Tree n) :
    hasMark t.serialize = t.marked := by
  induction t with
  | leaf => rfl
  | unary t ih => simp [Tree.serialize, Tree.marked, hasMark_append, hasMark, markLetter]
  | binary l r ihl ihr =>
    simp only [Tree.serialize, Tree.marked, hasMark_append, ihl, ihr]
    change (((false || l.marked) || r.marked) || false) = _
    simp

theorem Tree.serialize_ne_nil {n : Nat} (t : Tree n) : t.serialize ≠ [] := by
  cases t <;> simp [Tree.serialize]

theorem Tree.markObs_serialize {n : Nat} (t : Tree n) :
    markObs t.serialize = some t.marked := by
  simp [markObs, t.serialize_ne_nil, t.hasMark_serialize]

theorem Tree.serialize_eq_clean_of_unmarked {n : Nat} (t : Tree n)
    (h : t.marked = false) : t.serialize = cleanWord n := by
  induction t with
  | leaf => rfl
  | unary t ih => simp [Tree.marked] at h
  | binary l r ihl ihr =>
    have hm : l.marked = false ∧ r.marked = false := by
      simpa [Tree.marked] using h
    simp only [Tree.serialize, cleanWord_succ, ihl hm.1, ihr hm.2]

theorem cleanTree_unmarked (n : Nat) : (cleanTree n).marked = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cleanTree, Tree.marked, ih]

theorem Tree.marked_iff_deleted {n : Nat} (t : Tree n) :
    t.marked = true ↔ t.serialize ∈ deletedLanguage n := by
  constructor
  · intro hm
    refine ⟨⟨t,rfl⟩, ?_⟩
    intro he
    have he' : t.serialize = cleanWord n := he
    have h := congrArg hasMark he'
    rw [t.hasMark_serialize] at h
    change t.marked = hasMark (cleanTree n).serialize at h
    rw [Tree.hasMark_serialize, cleanTree_unmarked, hm] at h
    contradiction
  · intro hd
    cases hm : t.marked with
    | true => rfl
    | false => exact False.elim (hd.2 (t.serialize_eq_clean_of_unmarked hm))

theorem fullLanguage_mark_fiber (n : Nat) (b : Bool) :
    fullLanguage n ∩ fiber markObs (some b) =
      {w | ∃ t : Tree n, t.serialize = w ∧ t.marked = b} := by
  ext w
  constructor
  · rintro ⟨⟨t,rfl⟩,hw⟩
    change markObs t.serialize = some b at hw
    rw [t.markObs_serialize] at hw
    exact ⟨t,rfl,Option.some.inj hw⟩
  · rintro ⟨t,rfl,ht⟩
    exact ⟨⟨t,rfl⟩, by change markObs t.serialize = some b; rw [t.markObs_serialize, ht]⟩

theorem unmarked_fiber (n : Nat) :
    fullLanguage n ∩ fiber markObs (some false) = {cleanWord n} := by
  rw [fullLanguage_mark_fiber]
  ext w
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact t.serialize_eq_clean_of_unmarked ht
  · intro hw
    have he : w = cleanWord n := hw
    subst w
    exact ⟨cleanTree n,rfl,cleanTree_unmarked n⟩

theorem marked_fiber (n : Nat) :
    fullLanguage n ∩ fiber markObs (some true) = deletedLanguage n := by
  rw [fullLanguage_mark_fiber]
  ext w
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact t.marked_iff_deleted.mp ht
  · intro hw
    obtain ⟨t,ht⟩ := hw.1
    exact ⟨t,ht,t.marked_iff_deleted.mpr (by simpa only [ht] using hw)⟩

end KuriyamaMathlib.BracketedDoubling
