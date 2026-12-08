import P10.WeightedUnionCorrectness

namespace P10.Reconstruction

/-- A deterministic word-key dictionary. A node may store a key ending
there and have descendants, so a prefix is distinct from its extensions. -/
inductive BitTrie (V : Type)
  | empty
  | fork (here : Option V) (zero one : BitTrie V)
deriving Inhabited

def BitTrie.find {V : Type} : BitTrie V → List Bool → Option V
  | .empty, _ => none
  | .fork v _ _, [] => v
  | .fork _ l r, b :: bs => (if b then r else l).find bs

def BitTrie.put {V : Type} (t : BitTrie V) (key : List Bool) (v : V) : BitTrie V :=
  match t, key with
  | .empty, [] => .fork (some v) .empty .empty
  | .fork _ l r, [] => .fork (some v) l r
  | .empty, b :: rest =>
      if b then .fork none .empty ((BitTrie.empty : BitTrie V).put rest v) else .fork none ((BitTrie.empty : BitTrie V).put rest v) .empty
  | .fork u l r, b :: rest =>
      if b then .fork u l (r.put rest v) else .fork u (l.put rest v) r
termination_by key.length

theorem BitTrie.find_put {V : Type} (t : BitTrie V) (k q : List Bool) (v : V) :
    (t.put k v).find q = if q=k then some v else t.find q := by
  induction k generalizing t q with
  | nil => cases t <;> cases q <;> simp [BitTrie.put,BitTrie.find]
  | cons b bs ih =>
    cases t <;> cases q with
    | nil => cases b <;> simp [BitTrie.put,BitTrie.find]
    | cons a qs => cases b <;> cases a <;> simp [BitTrie.put,BitTrie.find,ih]

/-- Cost of lookup (including stopping at a missing node). -/
def BitTrie.findNodes {V : Type} : BitTrie V → List Bool → Nat
  | .empty, _ => 1
  | .fork _ _ _, [] => 1
  | .fork _ l r, b :: bs => 1+(if b then r else l).findNodes bs

theorem BitTrie.findNodes_le {V : Type} (t : BitTrie V) (k : List Bool) :
    t.findNodes k ≤ k.length+1 := by
  induction k generalizing t with
  | nil => cases t <;> simp [BitTrie.findNodes]
  | cons b bs ih =>
    cases t with
    | empty => simp [BitTrie.findNodes]
    | fork u l r =>
      simp only [BitTrie.findNodes,List.length_cons]
      have h := ih (if b then r else l)
      omega

/-- Each persistent update builds one new record per key prefix.
On a word RAM this is a constant number of pointer operations per record. -/
def BitTrie.putNodes {V : Type} (t : BitTrie V) (key : List Bool) : Nat :=
  match t,key with
  | _,[] => 1
  | .empty,b::rest =>
      if b then 1+(BitTrie.empty : BitTrie V).putNodes rest
      else 1+(BitTrie.empty : BitTrie V).putNodes rest
  | .fork _ l r,b::rest =>
      if b then 1+r.putNodes rest else 1+l.putNodes rest
termination_by key.length

theorem BitTrie.putNodes_exact {V : Type} (t : BitTrie V) (k : List Bool) :
    t.putNodes k = k.length+1 := by
  induction k generalizing t with
  | nil => cases t <;> simp [BitTrie.putNodes]
  | cons b bs ih => cases t <;> cases b <;> simp [BitTrie.putNodes,ih,Nat.add_comm,Nat.add_left_comm]

structure KeyInterner where
  dictionary : BitTrie Nat
  next : Nat

def KeyInterner.initial : KeyInterner := ⟨.empty,0⟩

def KeyInterner.Valid (s : KeyInterner) : Prop :=
  (∀ k id, s.dictionary.find k = some id → id < s.next) ∧
  (∀ k q id, s.dictionary.find k = some id → s.dictionary.find q = some id → k=q)

theorem KeyInterner.initial_valid : KeyInterner.initial.Valid := by
  simp [KeyInterner.Valid,KeyInterner.initial,BitTrie.find]

def KeyInterner.intern (s : KeyInterner) (k : List Bool) : KeyInterner × Nat :=
  match s.dictionary.find k with
  | some i => (s,i)
  | none => (⟨s.dictionary.put k s.next,s.next+1⟩,s.next)

theorem KeyInterner.intern_find (s : KeyInterner) (k : List Bool) :
    (s.intern k).1.dictionary.find k = some (s.intern k).2 := by
  unfold KeyInterner.intern
  split
  · assumption
  · simp [BitTrie.find_put]

theorem KeyInterner.intern_preserves (s : KeyInterner) (k q : List Bool) (i : Nat)
    (hi : s.dictionary.find q = some i) :
    (s.intern k).1.dictionary.find q = some i := by
  unfold KeyInterner.intern
  split
  · exact hi
  · rename_i hk
    have he : q ≠ k := by intro he; rw [he,hk] at hi; contradiction
    simp [BitTrie.find_put,he,hi]

theorem KeyInterner.intern_valid (s : KeyInterner) (k : List Bool) (hs : s.Valid) :
    (s.intern k).1.Valid := by
  unfold KeyInterner.intern
  split
  · exact hs
  · rename_i hk
    constructor
    · intro q i hi
      change (s.dictionary.put k s.next).find q = some i at hi
      rw [BitTrie.find_put] at hi
      by_cases he : q=k
      · simp [he] at hi
        change i < s.next+1
        omega
      · simp [he] at hi
        change i < s.next+1
        exact Nat.lt_succ_of_lt (hs.1 _ _ hi)
    · intro q p i hq hp
      change (s.dictionary.put k s.next).find q = some i at hq
      change (s.dictionary.put k s.next).find p = some i at hp
      rw [BitTrie.find_put] at hq hp
      by_cases hqk : q=k <;> by_cases hpk : p=k
      · exact hqk.trans hpk.symm
      · simp [hqk] at hq
        simp [hpk] at hp
        have hl := hs.1 _ _ hp
        omega
      · simp [hqk] at hq
        simp [hpk] at hp
        have hl := hs.1 _ _ hq
        omega
      · exact hs.2 _ _ _ (by simpa [hqk] using hq) (by simpa [hpk] using hp)

theorem KeyInterner.intern_next_le (s : KeyInterner) (k : List Bool) :
    (s.intern k).1.next ≤ s.next+1 := by
  unfold KeyInterner.intern
  split <;> simp

def KeyInterner.internCost (s : KeyInterner) (k : List Bool) : Nat :=
  s.dictionary.findNodes k +
    if (s.dictionary.find k).isSome then 0 else s.dictionary.putNodes k

theorem KeyInterner.internCost_le (s : KeyInterner) (k : List Bool) :
    s.internCost k ≤ 2*(k.length+1) := by
  unfold KeyInterner.internCost
  rw [BitTrie.putNodes_exact]
  have h := s.dictionary.findNodes_le k
  split <;> omega

end P10.Reconstruction
