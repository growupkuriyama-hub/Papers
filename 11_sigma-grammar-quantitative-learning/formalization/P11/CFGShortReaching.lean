import P11.CFGPureHeight
import P11.CFGMarkCompile

/-! Short reaching contexts for a reduced positive binary CFG.
Minimization counts only the path to the hole, then siblings are
replaced by ordinary short parses with the same labels. -/

namespace P11.FixedTyping.BinaryCFG.ParseContext

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N}

def depth : {Y : N} → ParseContext G X Y → ℕ
  | _, .hole => 0
  | _, .unit _ c | _, .left _ c _ | _, .right _ _ c => c.depth+1

def path : {Y : N} → ParseContext G X Y → List N
  | _, .hole => [X]
  | Y, .unit _ c | Y, .left _ c _ | Y, .right _ _ c => Y::c.path

theorem path_length (c : ParseContext G X Y) : c.path.length = c.depth+1 := by
  induction c <;> simp [path, depth, *]

theorem exists_at_label (c : ParseContext G X Y) {Z : N} (h : Z ∈ c.path) :
    ∃ q : ParseContext G X Z, q.depth≤c.depth := by
  induction c with
  | hole =>
    have hx : Z=X := by simpa [path] using h
    subst Z
    exact ⟨.hole,le_rfl⟩
  | @unit U V rule c ih =>
    simp only [path,List.mem_cons] at h
    rcases h with rfl | hz
    · exact ⟨.unit rule c,le_rfl⟩
    · obtain ⟨q,hq⟩ := ih hz
      exact ⟨q,hq.trans (Nat.le_succ _)⟩
  | @left U V W rule c sib ih =>
    simp only [path,List.mem_cons] at h
    rcases h with rfl | hz
    · exact ⟨.left rule c sib,le_rfl⟩
    · obtain ⟨q,hq⟩ := ih hz
      exact ⟨q,hq.trans (Nat.le_succ _)⟩
  | @right U V W rule sib c ih =>
    simp only [path,List.mem_cons] at h
    rcases h with rfl | hz
    · exact ⟨.right rule sib c,le_rfl⟩
    · obtain ⟨q,hq⟩ := ih hz
      exact ⟨q,hq.trans (Nat.le_succ _)⟩

theorem path_nodup_of_minimal (c : ParseContext G X Y)
    (h : ∀ q : ParseContext G X Y, c.depth≤q.depth) : c.path.Nodup := by
  induction c with
  | hole => simp [path]
  | @unit U V rule c ih =>
    simp only [path,List.nodup_cons]
    refine ⟨?_,ih (fun q => Nat.le_of_succ_le_succ (h (.unit rule q)))⟩
    intro hm
    obtain ⟨q,hq⟩ := c.exists_at_label hm
    exact (Nat.not_succ_le_self _) ((h q).trans hq)
  | @left U V W rule c sib ih =>
    simp only [path,List.nodup_cons]
    refine ⟨?_,ih (fun q => Nat.le_of_succ_le_succ (h (.left rule q sib)))⟩
    intro hm
    obtain ⟨q,hq⟩ := c.exists_at_label hm
    exact (Nat.not_succ_le_self _) ((h q).trans hq)
  | @right U V W rule sib c ih =>
    simp only [path,List.nodup_cons]
    refine ⟨?_,ih (fun q => Nat.le_of_succ_le_succ (h (.right rule sib q)))⟩
    intro hm
    obtain ⟨q,hq⟩ := c.exists_at_label hm
    exact (Nat.not_succ_le_self _) ((h q).trans hq)

def shortSiblings {T : ℕ} (short : ShortChoice G T) :
    {Y : N} → ParseContext G X Y → ParseContext G X Y
  | _, .hole => .hole
  | _, .unit h c => .unit h (shortSiblings short c)
  | _, .left h c q => .left h (shortSiblings short c) (short q).val
  | _, .right h q c => .right h (short q).val (shortSiblings short c)

theorem shortSiblings_length {T : ℕ} (c : ParseContext G X Y) (short : ShortChoice G T) :
    (c.shortSiblings short).prefixWord.length+(c.shortSiblings short).suffixWord.length ≤ c.depth*T := by
  induction c with
  | hole => simp [shortSiblings,prefixWord,suffixWord,depth]
  | unit _ c ih =>
    simp only [shortSiblings,prefixWord,suffixWord,depth,Nat.add_mul,Nat.one_mul]
    exact ih.trans (Nat.le_add_right ..)
  | left _ c q ih =>
    simp only [shortSiblings,prefixWord,suffixWord,depth,List.length_append,Nat.add_mul,Nat.one_mul]
    have hs := (short q).property
    omega
  | right _ q c ih =>
    simp only [shortSiblings,prefixWord,suffixWord,depth,List.length_append,Nat.add_mul,Nat.one_mul]
    have hs := (short q).property
    omega

theorem exists_short_reaching [Fintype N] {T : ℕ}
    (c : ParseContext G X Y) (short : ShortChoice G T) :
    ∃ q : ParseContext G X Y, q.prefixWord.length+q.suffixWord.length≤Fintype.card N*T := by
  classical
  let H (n : ℕ) := ∃ q : ParseContext G X Y, q.depth=n
  have hex : ∃ n, H n := ⟨c.depth,c,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hex
  have hmin (t : ParseContext G X Y) : q.depth≤t.depth :=
    hq.trans_le (Nat.find_min' hex ⟨t,rfl⟩)
  have hn := q.path_nodup_of_minimal hmin
  have hcard := Finset.card_le_univ q.path.toFinset
  rw [List.toFinset_card_of_nodup hn,q.path_length] at hcard
  exact ⟨q.shortSiblings short,(q.shortSiblings_length short).trans
    (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hcard))⟩

end P11.FixedTyping.BinaryCFG.ParseContext
