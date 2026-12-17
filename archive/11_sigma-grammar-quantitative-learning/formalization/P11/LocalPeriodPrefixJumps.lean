import P11.AlignedOutsideFibres

/-! A last-return decomposition never revisits a boundary type.
Repeated occurrences of the same type are consumed in one jump,
followed by one block when there is still a block to consume. -/

namespace P11.FixedTyping.LocalPeriod

open FreeMonoid BinaryCFG BinaryCFG.LiteralExtension

variable {A M : Type*} [Monoid M]

def prefixValue (s : FreeMonoid A →* M) (p : M) (w : List A) (i : ℕ) : M :=
  p * wordValue s (w.take i)

/-- Every prefix including the empty one is examined. The last
one returning to the initial type is maximal among actual
boundaries, not merely the last checked by an implementation. -/
theorem exists_last_return (s : FreeMonoid A →* M) (p : M) (w : List A) :
    ∃ j≤w.length, prefixValue s p w j=p ∧
      ∀ i ≤ w.length, j < i → prefixValue s p w i≠p := by
  classical
  let P (i : ℕ) := prefixValue s p w i=p
  let j := Nat.findGreatest P w.length
  have h₀ : P 0 := by simp [P,prefixValue,wordValue]
  have h : P j := Nat.findGreatest_spec (Nat.zero_le _) h₀
  obtain ⟨hJ,_,hMax⟩ := Nat.findGreatest_eq_iff.mp (show Nat.findGreatest P w.length=j from rfl)
  exact ⟨j,hJ,h,fun i hi hji => hMax hji hi⟩

theorem value_at_split (s : FreeMonoid A →* M) (p : M) (w : List A)
    {j i : ℕ} :
    prefixValue s p w (j+i)=prefixValue s (prefixValue s p w j) (w.drop j) i := by
  simp only [prefixValue,List.take_add,wordValue,ofList_append,map_mul,mul_assoc]

structure Jump (s : FreeMonoid A →* M) where
  state : M
  word : List A
  next : Option A
  stable : state*wordValue s word=state

namespace Jump

variable {s : FreeMonoid A →* M}

def literal (f : Jump s) : List A := f.word++f.next.toList

theorem from_to {p : M} {w : List A} (h : p*wordValue s w=p) {x : A} :
    p*wordValue s (w++[x])=p*wordValue s [x] := by
  simp only [wordValue,ofList_append,map_mul,←mul_assoc]
  rw [h]

theorem prefix_label_of_last (s : FreeMonoid A →* M) (p : M) (w : List A)
    {i j : ℕ} (hjW : j≤w.length) (hret : prefixValue s p w j=p)
    (hLast : ∀ i ≤ w.length, j < i → prefixValue s p w i≠p)
    {x : A} {rest : List A} (he : w.drop j=x::rest) (hi : i≤rest.length) :
    prefixValue s (p*wordValue s [x]) rest i≠p := by
  have hLen := congrArg List.length he
  simp only [List.length_drop,List.length_cons] at hLen
  have h := hLast (j+(1+i)) (by omega) (by omega)
  rw [value_at_split s p w,hret,he] at h
  simpa only [show 1+i=i+1 by omega,prefixValue,List.take_succ_cons,wordValue,ofList_cons,ofList_nil,map_mul,map_one,one_mul,mul_assoc] using h

end Jump

/-- Partition the whole word into last-return jumps, each followed
by zero or one literal block. Their starting types are distinct
and are actual prefixes of the unchanged input. -/
theorem exists_jump_partition (s : FreeMonoid A →* M) (p : M) (w : List A) :
    ∃ fs : List (Jump s),
      (fs.map Jump.literal).flatten=w ∧ (fs.map Jump.state).Nodup ∧
      (∀ f∈fs, f.literal≠[] ∧ ∃ j≤w.length, f.state=prefixValue s p w j) := by
  generalize hlen : w.length = n
  induction n using Nat.strong_induction_on generalizing w p with
  | h n ih =>
    by_cases hw : w=[]
    · subst w
      exact ⟨[],rfl,by simp,by simp⟩
    obtain ⟨j,hj,hret,hLast⟩ := exists_last_return s p w
    cases he : w.drop j with
    | nil =>
      let c : Jump s := ⟨p,w.take j,none,hret⟩
      have hword : c.literal=w := by
        simpa only [c,Jump.literal,Option.toList_none,List.append_nil,he] using
          List.take_append_drop j w
      refine ⟨[c],by simp [hword],by simp,?_⟩
      intro f hf
      obtain rfl := List.mem_singleton.mp hf
      refine ⟨hword ▸ hw,0,Nat.zero_le _,?_⟩
      simp [c,prefixValue,wordValue]
    | cons a rest =>
      let c : Jump s := ⟨p,w.take j,some a,hret⟩
      let q := p*wordValue s [a]
      have hdec : w=(w.take j)++a::rest := by rw [←he,List.take_append_drop]
      have hRest : rest.length<n := by
        have hh := congrArg List.length he
        simp only [List.length_drop,List.length_cons,hlen] at hh
        omega
      obtain ⟨ts,hspell,hnd,hpre⟩ := ih rest.length hRest q rest rfl
      refine ⟨c::ts,?_,?_,?_⟩
      · simp only [List.map_cons,List.flatten_cons,hspell,c,Jump.literal,Option.toList_some]
        rw [List.append_assoc,List.singleton_append]; exact hdec.symm
      · apply List.nodup_cons.mpr
        refine ⟨?_,hnd⟩
        intro hb
        obtain ⟨f,hf,hEq⟩ := List.mem_map.mp hb
        obtain ⟨_,i,hi,hiEq⟩ := hpre f hf
        have hne := Jump.prefix_label_of_last s p w hj hret hLast he hi
        exact hne (hiEq.symm.trans hEq)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · refine ⟨?_,0,Nat.zero_le _,by simp [c,prefixValue,wordValue]⟩
          simp [c,Jump.literal]
        · obtain ⟨hne,i,hi,hEq⟩ := hpre f hf
          have hlen' := congrArg List.length he
          simp only [List.length_drop,List.length_cons] at hlen'
          have hb : j+(1+i)≤w.length := by omega
          refine ⟨hne,j+(1+i),by rwa [←hlen],?_⟩
          rw [value_at_split s p w,hret,he,hEq]
          simp only [show 1+i=i+1 by omega,q,prefixValue,List.take_succ_cons,wordValue,ofList_cons,ofList_nil,map_mul,map_one,one_mul,mul_assoc]

theorem state_outside_of_prefix {J : M → Prop} (hJ : IdealPred J)
    (s : FreeMonoid A →* M) (p : M) {w : List A} (hw : ¬J (p*wordValue s w))
    (j : ℕ) : ¬J (prefixValue s p w j) := by
  intro h
  apply hw
  have hh := hJ.mul_right (y:=wordValue s (w.drop j)) h
  have eq : p*wordValue s w=(prefixValue s p w j)*wordValue s (w.drop j) := by
    simp only [prefixValue,wordValue, mul_assoc,←map_mul,←ofList_append,List.take_append_drop]
  rwa [eq]

private theorem word_repeat_value (s : FreeMonoid A →* M) (w : List A) (r : ℕ) :
    wordValue s (List.replicate r w).flatten=(wordValue s w)^r := by
  induction r with
  | zero => simp [wordValue]
  | succ r ih =>
    rw [List.replicate_succ,List.flatten_cons,pow_succ']
    simp only [wordValue,ofList_append,map_mul] at ih ⊢
    rw [ih]

/-- A nonempty jump over blocks fixes its transient prefix. An
idempotent power of its type is therefore transient, and (F) forces
every block in the jump to be the same eligible block. -/
theorem Jump.pure_of_stable {s : FreeMonoid A →* M} {J : M → Prop}
    (hJ : IdealPred J) {eligible : A → Prop} (hF : PureFibre s J eligible)
    (u : Jump s) (hU : ¬J u.state) (hne : u.word≠[])
    {r : ℕ} (hr : 0<r) (hId : IsIdempotentElem ((wordValue s u.word)^r)) :
    ∃ a, eligible a ∧ AllA a u.word := by
  have hFix (k : ℕ) : u.state*(wordValue s u.word)^k=u.state := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,←mul_assoc,ih,u.stable]
  let w := (List.replicate r u.word).flatten
  have hw : wordValue s w=(wordValue s u.word)^r := word_repeat_value s u.word r
  have hout : ¬J (wordValue s w) := by
    rw [hw]
    intro h
    exact hU ((hFix r) ▸ hJ.mul_left (x:=u.state) h)
  have hm (x : A) (hx : x∈u.word) : x∈w := List.mem_flatten.mpr
    ⟨u.word,List.mem_replicate.mpr ⟨hr.ne',rfl⟩,hx⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil u.word hne
  obtain ⟨a,ha,hAll⟩ := hF w (List.ne_nil_of_mem (hm x hx)) hout (hw.symm ▸ hId)
  exact ⟨a,ha,fun x hx => hAll x (hm x hx)⟩

namespace Jump

variable {s : FreeMonoid A →* M}

def pieces (u : Jump s) : List (List A) :=
  (if u.word.isEmpty then [] else [u.word])++u.next.toList.map (fun x => [x])

@[simp] theorem pieces_flatten (u : Jump s) : u.pieces.flatten=u.literal := by
  cases h : u.word <;> cases h' : u.next <;> simp [pieces,literal,h,h']

theorem pieces_length (u : Jump s) : u.pieces.length≤2 := by
  cases h : u.word <;> cases h' : u.next <;> simp [pieces,h,h']

theorem pieces_mem_cases (u : Jump s) {x : List A} (hx : x∈u.pieces) :
    (x=u.word ∧ u.word≠[]) ∨ ∃ a, x=[a] := by
  unfold pieces at hx
  rcases List.mem_append.mp hx with hx | hx
  · cases h : u.word with
    | nil => simp [h] at hx
    | cons a as =>
      simp only [h,List.isEmpty_cons,Bool.false_eq_true,if_false,List.mem_singleton] at hx
      exact Or.inl ⟨hx,List.cons_ne_nil _ _⟩
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact Or.inr ⟨a,rfl⟩

end Jump

/-- At most twice the number of prefix types many nonempty pieces
suffice, as each jump contributes at most a pure power and a block. -/
theorem jump_piece_cover [Fintype M] (s : FreeMonoid A →* M)
    {J : M → Prop} (hJ : IdealPred J) {eligible : A → Prop} (hF : PureFibre s J eligible)
    {r : ℕ} (hr : 0<r) (hid : ∀ u : M, IsIdempotentElem (u^r))
    (p : M) (w : List A) (hw : ¬J (p*wordValue s w)) :
    Nonempty (PieceCover eligible w (2*Fintype.card M)) := by
  classical
  obtain ⟨fs,hsp,hn,hStates⟩ := exists_jump_partition s p w
  let pieces := fs.flatMap Jump.pieces
  have hparts {x : List A} (hx : x∈pieces) :
      (∃ a, x=[a]) ∨ ∃ f ∈ fs, x=f.word ∧ f.word≠[] := by
    obtain ⟨t,ht,htx⟩ := List.mem_flatMap.mp hx
    exact (t.pieces_mem_cases htx).elim (fun h => Or.inr ⟨t,ht,h⟩) Or.inl
  have hCard := Finset.card_le_univ (fs.map Jump.state).toFinset
  rw [List.toFinset_card_of_nodup hn,List.length_map] at hCard
  refine ⟨⟨pieces,?_,?_,?_,?_⟩⟩
  · intro x hx
    rcases hparts hx with ⟨a,rfl⟩ | ⟨u,_,rfl,hh⟩
    · simp
    · exact hh
  · intro x hx
    rcases hparts hx with ⟨a,rfl⟩ | ⟨u,hu,rfl,hh⟩
    · exact Or.inl rfl
    · refine Or.inr (u.pure_of_stable hJ hF ?_ hh hr (hid _))
      obtain ⟨_,i,_,hEq⟩ := hStates u hu
      rw [hEq]
      exact state_outside_of_prefix hJ s p hw i
  · suffices he : (fs.flatMap Jump.pieces).flatten=(fs.map Jump.literal).flatten by exact he.trans hsp
    clear hparts hsp hn hStates hCard pieces
    induction fs with
    | nil => rfl
    | cons u us ih =>
      simp only [List.flatMap_cons,List.flatten_append,Jump.pieces_flatten,ih,List.map_cons,List.flatten_cons]
  · have hL : pieces.length≤2*fs.length := by
      dsimp only [pieces]
      clear hparts hsp hn hStates hCard
      induction fs with
      | nil => rfl
      | cons u us ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
        have hh := u.pieces_length
        omega
    exact hL.trans (Nat.mul_le_mul_left _ hCard)

end P11.FixedTyping.LocalPeriod
