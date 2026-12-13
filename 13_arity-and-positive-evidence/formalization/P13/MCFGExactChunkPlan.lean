import P13.MCFGRunAssembly
import P13.MCFGPackedResidues

/-! The donor plan for one actual component is derived using its
position in the original run. This rules out reusing an identical
substring at a different offset to count the same copy twice. -/
namespace P13.MCFG.Chunk

open P11.FixedTyping P13.MCFG.Record

variable {A : Type*}

structure ExactPlan (a : PosWord A) (n D i : ℕ) (cs : List (Chunk A)) where
  cells : List (RunCell A)
  residues : List (Word A)
  donors : List (Candidate a n)
  raw : body a.val true cells=render true cs
  clipped : body a.val false cells=residues.prod
  pack : Pack D cs residues
  copies : moved cells=(donors.map fun x => x.cut.moved).sum
  ordered : donors.Pairwise fun x y => x.start + x.length ≤ y.start
  bounds_of_mem : ∀ x∈donors, i ≤ x.start ∧ x.start + x.length ≤ i + (render false cs).length

private theorem split_slice (xs l r : List A) (i : ℕ)
    (eq : (xs.drop i).take (l.length+r.length)=l++r) :
    (xs.drop i).take l.length=l ∧ (xs.drop (i+l.length)).take r.length=r := by
  constructor
  · have he := congrArg (List.take l.length) eq
    simpa only [List.take_take,min_eq_left (Nat.le_add_right ..),List.take_left] using he
  · have he := congrArg (List.drop l.length) eq
    simpa only [List.drop_take,Nat.add_sub_cancel_left,List.drop_drop,List.drop_left] using he

private theorem render_cons (revised : Bool) (x : Chunk A) (xs : List (Chunk A)) :
    render revised (x::xs)=x.word revised*render revised xs := rfl

private theorem start_tail (a : PosWord A) (n i : ℕ) (x : Chunk A) (cs : List (Chunk A))
    (h : ((a.val^n).toList.drop i).take (render false (x::cs)).length=
           (render false (x::cs)).toList) :
    let w := x.word false
    ((a.val^n).toList.drop i).take w.length=w.toList ∧
    ((a.val^n).toList.drop (i+w.length)).take (render false cs).length=(render false cs).toList := by
  rw [render_cons,FreeMonoid.length_mul,FreeMonoid.toList_mul] at h
  exact split_slice _ _ _ _ h

theorem exists_exact_plan (a : PosWord A) (n D : ℕ) (hD : a.val.length ≤ D)
    (cs : List (Chunk A)) (i : ℕ)
    (afterMarks : 4 * a.val.length ≤ i)
    (beforeLast : i + (render false cs).length ≤ (n-1)*a.val.length)
    (slice : ((a.val^n).toList.drop i).take (render false cs).length=(render false cs).toList)
    (positiveOld : ∀ w, .original w∈cs → w≠[]) :
    Nonempty (ExactPlan a n D i cs) := by
  induction cs generalizing i with
  | nil =>
    exact ⟨⟨[],[],[],rfl,rfl,.nil,rfl,.nil,by simp⟩⟩
  | cons x cs ih =>
    let w := x.word false
    have hlen : (render false (x::cs)).length=w.length+(render false cs).length :=
      FreeMonoid.length_mul ..
    have bounds : i+w.length+(render false cs).length ≤ (n-1)*a.val.length := by
      rw [hlen] at beforeLast
      omega
    have hs := start_tail a n i x cs slice
    obtain ⟨P⟩ := ih (i+w.length) (by omega) bounds hs.2
      (fun z hz => positiveOld z (List.mem_cons_of_mem _ hz))
    cases x with
    | original l =>
      have hw : w.length=l.length := rfl
      rw [hw] at bounds hlen
      obtain ⟨c⟩ := clip_exists a n i l.length
      let x : Candidate a n := ⟨i,l.length,c,afterMarks,by
        change i+l.length ≤ (n-1)*a.val.length
        omega⟩
      have he : ((a.val^n).toList.drop i).take l.length=l := hs.1
      let y : PosWord A := ⟨FreeMonoid.ofList c.kept,fun hh =>
        c.kept_nonempty (by rw [he]; exact positiveOld l List.mem_cons_self)
          (FreeMonoid.ofList.injective hh)⟩
      have hy : y.val.length ≤ 3*D := c.kept_length.trans (Nat.mul_le_mul_left _ hD)
      refine ⟨⟨c.cell::P.cells,y.val::P.residues,x::P.donors,?_,?_,.old hy P.pack,?_,?_,?_⟩⟩
      · change c.cell.word a.val true * body a.val true P.cells=
          FreeMonoid.ofList l*render true cs
        rw [P.raw,c.cell_raw,he]
      · change c.cell.word a.val false*body a.val false P.cells=y.val*P.residues.prod
        rw [P.clipped,c.cell_kept]
      · change c.cell.moved+moved P.cells=c.moved+(P.donors.map fun x => x.cut.moved).sum
        rw [P.copies,c.cell_moved]
      · exact List.pairwise_cons.mpr ⟨fun z hz => (P.bounds_of_mem z hz).1,P.ordered⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · constructor
          · exact le_rfl
          · change i+l.length ≤ i+(render false (Chunk.original l::cs)).length
            rw [hlen]; omega
        · have hr := P.bounds_of_mem z hz
          rw [hlen]; omega
    | replacement k u v =>
      refine ⟨⟨.plain v.val::P.cells,v.val::P.residues,P.donors,?_,?_,.keep P.pack,
        ?_,P.ordered,?_⟩⟩
      · change v.val * body a.val true P.cells=v.val*render true cs
        rw [P.raw]
      · change v.val * body a.val false P.cells=v.val*P.residues.prod
        rw [P.clipped]
      · change 0+moved P.cells=_
        rw [Nat.zero_add,P.copies]
      · intro z hz
        have hr := P.bounds_of_mem z hz
        rw [hlen]; omega


/-- Transfer plans of ordered, possibly non-adjacent components
are grouped by original run. Plain gaps may contain any fixed
letters without contributing to the budget. -/
structure DonorBand (a : PosWord A) (n l r : ℕ) where
  cells : List (RunCell A)
  donors : List (Candidate a n)
  copies : moved cells=(donors.map fun x => x.cut.moved).sum
  ordered : donors.Pairwise fun x y => x.start+x.length ≤ y.start
  bounds_of_mem : ∀ x∈donors, l ≤ x.start ∧ x.start+x.length ≤ r

def ExactPlan.band {a : PosWord A} {n D i : ℕ} {cs : List (Chunk A)}
    (P : ExactPlan a n D i cs) : DonorBand a n i (i+(render false cs).length) :=
  ⟨P.cells,P.donors,P.copies,P.ordered,P.bounds_of_mem⟩

def DonorBand.plain (a : PosWord A) (n l r : ℕ) (w : Word A) : DonorBand a n l r :=
  ⟨[.plain w],[],rfl,.nil,by simp⟩

def DonorBand.join {a : PosWord A} {n l r l' r' : ℕ}
    (P : DonorBand a n l r) (Q : DonorBand a n l' r')
    (hL : l ≤ l') (hR : r ≤ r') (hSep : r ≤ l') : DonorBand a n l r' where
  cells := P.cells++Q.cells
  donors := P.donors++Q.donors
  copies := by simp only [moved,List.map_append,List.sum_append,←P.copies,←Q.copies]
  ordered := List.pairwise_append.mpr ⟨P.ordered,Q.ordered,fun x hx y hy =>
    ((P.bounds_of_mem x hx).2.trans hSep).trans (Q.bounds_of_mem y hy).1⟩
  bounds_of_mem := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ⟨(P.bounds_of_mem x h).1,(P.bounds_of_mem x h).2.trans hR⟩
    · exact ⟨hL.trans (Q.bounds_of_mem x h).1,(Q.bounds_of_mem x h).2⟩

theorem DonorBand.gathered_head {a : PosWord A} {n l r : ℕ}
    (P : DonorBand a n l r) (hn : 5 ≤ n) :
    ∃ t : ℕ, 4 ≤ t ∧ a.val^n=a.val^(moved P.cells+1)*a.val^t := by
  rw [P.copies]
  exact Candidate.gathered_head_occurs hn P.ordered


theorem DonorBand.spell_join {a : PosWord A} {n l r l' r' : ℕ}
    (P : DonorBand a n l r) (Q : DonorBand a n l' r')
    (hL : l ≤ l') (hR : r ≤ r') (hSep : r ≤ l') (raw : Bool) :
    body a.val raw (P.join Q hL hR hSep).cells =
      body a.val raw P.cells * body a.val raw Q.cells := by
  simp only [DonorBand.join,body,List.map_append,List.prod_append]

theorem exact_plan_for_spans (a : PosWord A) (n D : ℕ) (hD : a.val.length ≤ D)
    (xs : List (Span A)) (i : ℕ)
    (afterMarks : 4*a.val.length ≤ i)
    (beforeLast : i+(Span.render false xs).length ≤ (n-1)*a.val.length)
    (slice : ((a.val^n).toList.drop i).take (Span.render false xs).length=
         (Span.render false xs).toList) :
    Nonempty (ExactPlan a n D i (group xs)) := by
  apply exists_exact_plan a n D hD _ i afterMarks
  · simpa only [render_group] using beforeLast
  · simpa only [render_group] using slice
  · exact group_no_empty xs

end P13.MCFG.Chunk
