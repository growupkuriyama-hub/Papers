import P13.CompletionMarkedSlots
import P13.MCFGTapeCut

/-! Certify every boundary of the chosen slot/run spelling. In
particular no boundary between pieces is invisible merely because
a bounded filler happens to be empty. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG.TreeFrame

variable {A T : Type*}

abbrev Flagged (A : Type*) := Bool × Word A

def width (ps : List (Flagged A)) : ℕ := (ps.map fun p => p.2.length).sum

def ProtectedAt : List (Flagged A) → ℕ → Prop
  | [], _ => False
  | p::ps,k => (p.1=true ∧ k<p.2.length) ∨
      (p.2.length≤k ∧ ProtectedAt ps (k-p.2.length))

theorem width_append (ps qs : List (Flagged A)) : width (ps++qs)=width ps+width qs := by
  simp [width,List.sum_append]

theorem width_word (ps : List (Flagged A)) : width ps=(expandedWord ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.2.length+width ps=(p.2*expandedWord ps).length
    rw [FreeMonoid.length_mul,ih]

theorem ProtectedAt.append_right {p : List (Flagged A)} {k : ℕ}
    (h : ProtectedAt p k) (q : List (Flagged A)) : ProtectedAt (p++q) k := by
  induction p generalizing k with
  | nil => exact h.elim
  | cons x xs ih =>
    rcases h with h | ⟨hle,ht⟩
    · exact .inl h
    · exact .inr ⟨hle,ih ht⟩

theorem ProtectedAt.shift_left {q : List (Flagged A)} {k : ℕ}
    (h : ProtectedAt q k) (p : List (Flagged A)) : ProtectedAt (p++q) (width p+k) := by
  induction p with
  | nil => simpa only [List.nil_append,width,List.map_nil,List.sum_nil,zero_add] using h
  | cons x xs ih =>
    refine .inr ⟨by change x.2.length≤x.2.length+width xs+k; omega,?_⟩
    simpa only [width,List.map_cons,List.sum_cons,Nat.add_assoc,Nat.add_sub_cancel_left] using ih

theorem cutOffsets_append (x y : List ℕ) :
    cutOffsets (x++y)=cutOffsets x++(cutOffsets y).map (x.sum+·) := by
  induction x with
  | nil => simp [cutOffsets]
  | cons a xs ih =>
    simp only [List.cons_append,cutOffsets,ih,List.map_append,List.map_map,
      List.sum_cons,Function.comp_def,Nat.add_assoc]

structure Guarded (ps : List (Flagged A)) : Prop where
  first : 0<width ps → ProtectedAt ps 0
  last : 0<width ps → ProtectedAt ps (width ps-1)
  cuts : ∀ k∈cutOffsets (ps.map fun p => p.2.length),
    k=0 ∨ k=width ps ∨ ProtectedAt ps k ∨ (∃ j, k=j+1 ∧ ProtectedAt ps j)

theorem Guarded.nil : Guarded ([] : List (Flagged A)) := by
  exact ⟨fun h => (Nat.lt_irrefl _ h).elim,fun h => (Nat.lt_irrefl _ h).elim,by simp [cutOffsets]⟩

theorem Guarded.single (w : Word A) : Guarded ([(true,w)] : List (Flagged A)) := by
  refine ⟨fun h => .inl ⟨rfl,h⟩,fun h => .inl ⟨rfl,?_⟩,?_⟩
  · change 0<w.length at h
    change w.length-1<w.length
    omega
  · intro k hk
    exact .inr (.inl (List.mem_singleton.mp hk))

theorem Guarded.append {p q : List (Flagged A)} (P : Guarded p) (Q : Guarded q) :
    Guarded (p++q) := by
  constructor
  · intro hp
    rw [width_append] at hp
    by_cases h : width p=0
    · have hm := (Q.first (by omega)).shift_left p
      rwa [h,zero_add] at hm
    · exact (P.first (Nat.pos_of_ne_zero h)).append_right q
  · intro hp
    rw [width_append] at hp ⊢
    by_cases h : width q=0
    · rw [h,add_zero]
      exact (P.last (by omega)).append_right q
    · have hm := (Q.last (Nat.pos_of_ne_zero h)).shift_left p
      rwa [show width p+(width q-1)=width p+width q-1 by omega] at hm
  · intro k hk
    simp only [List.map_append,cutOffsets_append,List.mem_append,List.mem_map] at hk
    change k∈cutOffsets (p.map fun z => z.2.length) ∨
      (∃ j, j∈cutOffsets (q.map fun z => z.2.length) ∧ width p+j=k) at hk
    rw [width_append]
    rcases hk with hp | ⟨j,hj,rfl⟩
    · rcases P.cuts k hp with rfl | rfl | h | ⟨l,rfl,h⟩
      · exact .inl rfl
      · by_cases hq : width q=0
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (.inl (by
            simpa only [zero_add] using (Q.first (Nat.pos_of_ne_zero hq)).shift_left p)))
      · exact .inr (.inr (.inl (h.append_right q)))
      · exact .inr (.inr (.inr ⟨l,rfl,h.append_right q⟩))
    · rcases Q.cuts j hj with rfl | rfl | h | ⟨l,rfl,h⟩
      · by_cases hp : width p=0
        · exact .inl (by omega)
        · exact .inr (.inr (.inr ⟨width p-1,by omega,
            (P.last (Nat.pos_of_ne_zero hp)).append_right q⟩))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl (h.shift_left p)))
      · exact .inr (.inr (.inr ⟨width p+l,by omega,h.shift_left p⟩))

private theorem Guarded.run (p q r : Word A) (hp : 0<p.length) (hr : 0<r.length) :
    Guarded ([(true,p),(false,q),(true,r)] : List (Flagged A)) := by
  have hw : (width ([(true,p),(false,q),(true,r)] : List (Flagged A)))=
      p.length+(q.length+r.length) := by simp [width]
  have tailCover (k : ℕ) (ha : p.length+q.length≤k) (hb : k<p.length+q.length+r.length) :
      ProtectedAt [(true,p),(false,q),(true,r)] k := by
    apply Or.inr
    constructor
    · change p.length≤k; omega
    · apply Or.inr
      constructor
      · change q.length≤k-p.length; omega
      · apply Or.inl
        exact ⟨rfl,by change k-p.length-q.length<r.length; omega⟩
  constructor
  · intro _
    exact .inl ⟨rfl,hp⟩
  · intro _
    rw [hw]
    exact tailCover _ (by omega) (by omega)
  · intro k hk
    change k∈[p.length,p.length+q.length,p.length+(q.length+r.length)] at hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact .inr (.inr (.inr ⟨p.length-1,by omega,.inl ⟨rfl,by change p.length-1<p.length; omega⟩⟩))
    · exact .inr (.inr (.inl (tailCover _ (by omega) (by omega))))
    · exact .inr (.inl hw.symm)

theorem MarkedPiece.guarded (p : MarkedPiece A) : Guarded p.pieces := by
  cases p with
  | fixed w => exact Guarded.single w
  | run a k =>
    have hp : 0<a.val.length :=
      Nat.pos_of_ne_zero (fun h => a.property (FreeMonoid.length_eq_zero.mp h))
    apply Guarded.run _ _ _ _ hp
    rw [P11.FixedTyping.LowerCodeWords.len_pow]
    omega

theorem MarkedSegment.guarded (p : MarkedSegment A T) : Guarded p.pieces := by
  cases p with
  | literal a => exact Guarded.single (FreeMonoid.of a)
  | slot _ ps =>
    change Guarded (ps.flatMap MarkedPiece.pieces)
    induction ps with
    | nil => exact Guarded.nil
    | cons p ps ih => exact p.guarded.append ih

theorem expanded_guarded (ps : List (MarkedSegment A T)) :
    Guarded (ps.flatMap MarkedSegment.pieces) := by
  induction ps with
  | nil => exact Guarded.nil
  | cons p ps ih => exact p.guarded.append ih

/-- Exact whole-word tape split obtained from the marked normalized
slot refinement and avoidance in the chosen subtree. -/
theorem split_marked_tape {d : ℕ} (x : Tuple A d) (ps : List (MarkedSegment A T))
    (tape : List (Token A d)) (he : markedWord ps=spelling x tape)
    (avoids : ∀ k, ProtectedAt (ps.flatMap MarkedSegment.pieces) k → AvoidsMark x k tape) :
    ∃ rows : List (List (Token A d)), rows.flatten=tape ∧
      rows.map (spelling x)=(ps.flatMap MarkedSegment.pieces).map Prod.snd := by
  apply cut_all_marked_words tape _
  · exact (expand_marked_word ps).trans he
  · intro k hk
    have hG := expanded_guarded ps
    simp only [List.map_map,Function.comp_def] at hk
    rcases hG.cuts k hk with h0 | h1 | h2 | ⟨j,hj,h3⟩
    · exact .inl h0
    · exact .inr (.inl (h1.trans ((width_word _).trans
        (congrArg FreeMonoid.length ((expand_marked_word ps).trans he)))))
    · exact .inr (.inr (.inl (avoids k h2)))
    · exact .inr (.inr (.inr ⟨j,hj,avoids j h3⟩))


inductive RunRows {d : ℕ} (x : Tuple A d) :
    List (Flagged A) → List (List (Token A d)) → Prop
  | nil : RunRows x [] []
  | cons {p ps r rs} : spelling x r=p.2 → RunRows x ps rs → RunRows x (p::ps) (r::rs)

theorem RunRows.of_map {d : ℕ} (x : Tuple A d) (ps : List (Flagged A))
    (rs : List (List (Token A d))) (h : rs.map (spelling x)=ps.map Prod.snd) :
    RunRows x ps rs := by
  induction ps generalizing rs with
  | nil => cases rs with
    | nil => exact .nil
    | cons _ _ => simp at h
  | cons p ps ih => cases rs with
    | nil => simp at h
    | cons r rs =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      exact .cons h₁ (ih rs h₂)

inductive ProtectedRows {d : ℕ} : List (Flagged A) → List (List (Token A d)) → Prop
  | nil : ProtectedRows [] []
  | cons {p ps r rs} : (p.1=true → ∀ i, Token.hole i∉r) →
      ProtectedRows ps rs → ProtectedRows (p::ps) (r::rs)

/-- The protected pieces contain only literal letters in the
tape. This is a statement about the actual distinguished component
addresses, not just about the old spelling of protected pieces. -/
theorem RunRows.protected {d : ℕ} {x : Tuple A d}
    {ps : List (Flagged A)} {rs : List (List (Token A d))} (h : RunRows x ps rs)
    (avoids : ∀ k, ProtectedAt ps k → AvoidsMark x k rs.flatten) :
    ProtectedRows ps rs := by
  induction h with
  | nil => exact .nil
  | @cons p ps r rs hr htail ih =>
    apply ProtectedRows.cons
    · intro hp i hi
      obtain ⟨pre,post,hpart⟩ := List.mem_iff_append.mp hi
      have hpos : 0<(x i).val.length :=
        Nat.pos_of_ne_zero (fun hz => (x i).property (FreeMonoid.length_eq_zero.mp hz))
      have hPre : (spelling x pre).length<p.2.length := by
        rw [←hr,hpart,spelling_append,FreeMonoid.length_mul]
        change (spelling x pre).length <
          (spelling x pre).length + ((x i).val * spelling x post).length
        rw [FreeMonoid.length_mul]
        omega
      have hMk := avoids _ (.inl ⟨hp,hPre⟩)
      apply hMk pre i (post++rs.flatten)
      · simp only [List.flatten_cons,hpart,List.append_assoc,List.cons_append]
      · exact ⟨le_rfl,by omega⟩
    · apply ih
      intro k hk pre i post ht ⟨hl,hh⟩
      have hm : ProtectedAt (p::ps) (p.2.length+k) := by
        apply Or.inr
        exact ⟨Nat.le_add_right _ _,by simpa only [Nat.add_sub_cancel_left] using hk⟩
      have he := avoids _ hm
      apply he (r++pre) i post (by simp only [List.flatten_cons,ht,List.append_assoc])
      rw [spelling_append,FreeMonoid.length_mul,hr]
      exact ⟨by omega,by omega⟩

theorem split_marked_tape_protected {d : ℕ} (x : Tuple A d) (ps : List (MarkedSegment A T))
    (tape : List (Token A d)) (he : markedWord ps=spelling x tape)
    (avoids : ∀ k, ProtectedAt (ps.flatMap MarkedSegment.pieces) k → AvoidsMark x k tape) :
    ∃ rs : List (List (Token A d)), rs.flatten=tape ∧
      RunRows x (ps.flatMap MarkedSegment.pieces) rs ∧
      ProtectedRows (ps.flatMap MarkedSegment.pieces) rs := by
  obtain ⟨rs,hr,hm⟩ := split_marked_tape x ps tape he avoids
  have hp := RunRows.of_map x _ rs hm
  exact ⟨rs,hr,hp,hp.protected (by simpa only [hr] using avoids)⟩


private def offset (n : ℕ) : ℕ ↪ ℕ :=
  ⟨(n+·),fun _ _ h => Nat.add_left_cancel h⟩

def markSet : List (Flagged A) → Finset ℕ
  | [] => ∅
  | p::ps =>
    (if p.1 then Finset.range p.2.length else ∅) ∪ (markSet ps).map (offset p.2.length)

theorem mem_markSet {ps : List (Flagged A)} {k : ℕ} :
    k∈markSet ps ↔ ProtectedAt ps k := by
  induction ps generalizing k with
  | nil => simp [markSet,ProtectedAt]
  | cons p ps ih =>
    rw [markSet,Finset.mem_union,Finset.mem_map]
    have hleft : k∈(if p.1 then Finset.range p.2.length else ∅) ↔
        p.1=true ∧ k<p.2.length := by
      cases h : p.1 <;> simp [h]
    rw [hleft]
    change (_ ∨ ∃ j, j∈markSet ps ∧ p.2.length+j=k) ↔
      (_ ∨ (p.2.length≤k ∧ ProtectedAt ps (k-p.2.length)))
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨j,hj,he⟩
      refine ⟨by omega,?_⟩
      rw [←he,Nat.add_sub_cancel_left]
      exact ih.mp hj
    · intro ⟨h₁,h₂⟩
      exact ⟨k-p.2.length,ih.mpr h₂,by omega⟩

theorem markSet_card (ps : List (Flagged A)) : (markSet ps).card=expandedMarks ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [markSet,Finset.card_union_of_disjoint,Finset.card_map,ih]
    · cases h : p.1 <;>
        simp [h,expandedMarks,Finset.card_range]
    · rw [Finset.disjoint_left]
      intro k h₁ h₂
      have hlt : k < p.2.length := by
        cases hs : p.1 <;> simp [hs] at h₁
        exact h₁
      obtain ⟨j,_,he⟩ := Finset.mem_map.mp h₂
      change p.2.length+j=k at he
      omega

end P13.Completion
