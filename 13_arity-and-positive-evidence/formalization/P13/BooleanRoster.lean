import P13.BooleanExponentParikh
import P13.ParikhRosterBuild

/-! The exponent grammar's finite rosters are constructed from
the input grammars' explicit rosters. This also accounts for all
possible run labels, and all binary-normalization suffix labels. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.MCFG P13.Lower P13.Parikh

section
variable {Q : Type*} (qs : List Q)

def functions : (n : ℕ)→List (Fin n→Q)
  | 0 => [Fin.elim0]
  | n+1 => qs.flatMap (fun x => (functions n).map (Fin.cases x))

theorem functions_full (all : ∀ q,q∈qs) (n : ℕ) (f : Fin n→Q) :
    f∈functions qs n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (Subsingleton.elim ..)
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,all _,List.mem_map.mpr ⟨(fun i => f i.succ),ih _,?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

end

variable {A N : Type*} {n : ℕ} (u : Fin n→PosWord A)

def counterStates : List (BlockState u) :=
  List.ofFn BlockState.boundary ++
    (List.ofFn fun j =>
      (List.ofFn (fun i : Fin (word u j).length => i)).filterMap fun (i : Fin (word u j).length) =>
        letI : Decidable (Nat.lt 0 i.val) := Nat.decLt 0 i.val
        if h : Nat.lt 0 i.val then some (.inside j i h) else none).flatten

theorem counterStates_full (q : BlockState u) : q∈counterStates u := by
  cases q with
  | boundary b => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨b,rfl⟩)
  | inside j i h =>
    refine List.mem_append_right _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩)
    exact List.mem_filterMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,dif_pos h⟩

def decoratedLetters (AS : List A) : List (EdgeLetter A n) :=
  AS.flatMap (fun a => (none::List.ofFn (fun j : Fin n => some j)).map (Prod.mk a))

theorem decoratedLetters_full (AS : List A) (all : ∀ a,a∈AS) (z : EdgeLetter A n) :
    z∈decoratedLetters AS := by
  obtain ⟨a,j⟩ := z
  apply List.mem_flatMap.mpr
  refine ⟨a,all a,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  cases j with
  | none => exact List.mem_cons_self
  | some j => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

def pairs : List (BlockState u × BlockState u) :=
  (counterStates u).flatMap fun p => (counterStates u).map (Prod.mk p)

theorem pairs_full (x : BlockState u × BlockState u) : x∈pairs u :=
  List.mem_flatMap.mpr ⟨x.1,counterStates_full u _,
    List.mem_map.mpr ⟨x.2,counterStates_full u _,rfl⟩⟩

variable [DecidableEq A] [DecidableEq N] [Fintype A] [Fintype N]
variable (G : CountedMCFG A N) (ls : Roster N A)

def annotatedLabels : List (Label (ErasedPath.grammar (B:=EdgeLetter A n) Prod.fst G.grammar) (BlockState u)) :=
  ls.nts.flatMap fun X => (functions (pairs u) (G.grammar.fan X)).map (fun o => ⟨X,o⟩)

omit [DecidableEq A] [DecidableEq N] [Fintype A] [Fintype N] in
theorem annotatedLabels_full (x : Label (ErasedPath.grammar (B:=EdgeLetter A n) Prod.fst G.grammar) (BlockState u)) :
    x∈annotatedLabels u G ls := by
  obtain ⟨X,o⟩ := x
  exact List.mem_flatMap.mpr ⟨X,ls.nts_all X,List.mem_map.mpr
    ⟨o,functions_full (pairs u) (pairs_full u) _ o,rfl⟩⟩

def computedRoster (q : Fin (n+1)) : RosterFor u G q :=
  binaryRoster
    ⟨annotatedLabels u G ls,decoratedLetters ls.alphabet,annotatedLabels_full u G ls,
      decoratedLetters_full ls.alphabet ls.alphabet_all⟩
    (exponentCFG u G 0 q)

def computedCodes : List (LinearCode (Fin n→ℕ)) :=
  exponentCodes u G (computedRoster u G ls)

theorem computed_codes_exact (v : Fin n→ℕ) :
    exponentWord u v∈G.lang ↔ ∃ c∈computedCodes u G ls,c.accepts v :=
  exponent_codes_exact u G (computedRoster u G ls) v

end P13.BooleanComparison
