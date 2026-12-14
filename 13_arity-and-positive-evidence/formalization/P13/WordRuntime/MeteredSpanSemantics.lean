import P13.WordRuntime.MeteredSpanRules

/-! The counted list chart decides membership of the counted spelled
grammar. Its semantics does not depend on duplicate removal or on
a finite enumeration of all possible word labels. -/
namespace P11.WordWork.Span

open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P11.Saturation
open P11.WordWork.Factors
open FreeMonoid

variable {A : Type*} [DecidableEq A]
variable (G : SpelledRules A) (w : List A)

private def R := Chart.clauses (combined G w).value

omit [DecidableEq A] in
private theorem slice_concat (i k j : Boundary w) (hik : i≤k) (hkj : k≤j) :
    slice w i k ++ slice w k j = slice w i j := by
  have hik' : i.val≤k.val := hik
  have hkj' : k.val≤j.val := hkj
  have h := List.take_append_drop (k.val-i.val) (slice w i j)
  simp only [slice,List.take_take,List.drop_take,List.drop_drop] at h ⊢
  rw [Nat.min_eq_left (by omega : k.val-i.val≤j.val-i.val),
    show j.val-i.val-(k.val-i.val)=j.val-k.val by omega,
    show i.val+(k.val-i.val)=k.val by omega] at h
  exact h

private theorem derives_sound {c : Cell w} (h : Derivable (R G w) c) :
    ∃ p : G.raw.Parse c.1, p.yield=slice w c.2.1 c.2.2 := by
  induction h with
  | rule q hq _ ih =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    have hs := (combined_mem G w r).mp hr
    cases hs with
    | empty hx => exact ⟨.empty hx,by simp [Chart.asClause,Parse.yield,slice]⟩
    | letter hx _ hs => exact ⟨.leaf hx,hs.symm⟩
    | @single X Y i j hx _ =>
      obtain ⟨u,hu⟩ := ih (Y,i,j) (by simp [Chart.asClause])
      exact ⟨.unit hx u,hu⟩
    | @pair X Y Z i k j hx h₁ h₂ =>
      obtain ⟨u,hu⟩ := ih (Y,i,k) (by simp [Chart.asClause])
      obtain ⟨v,hv⟩ := ih (Z,k,j) (by simp [Chart.asClause])
      exact ⟨.fork hx u v,by simp only [Chart.asClause,Parse.yield,hu,hv,
        slice_concat w i k j h₁ h₂]⟩

private theorem step {r : Chart.Rule (Cell w)} (h : Shape G w r)
    (hs : ∀ x ∈ r.2, Derivable (R G w) x) : Derivable (R G w) r.1 := by
  apply Derivable.rule (Chart.asClause r)
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,(combined_mem G w r).mpr h,rfl⟩)
  · intro x hx
    exact hs x (List.mem_toFinset.mp hx)

private def leftBound {u v z : List A} {w : List A} (h : w=u++v++z) : Boundary w :=
  ⟨u.length, by rw [h]; simp; omega⟩

private def rightBound {u v z : List A} {w : List A} (h : w=u++v++z) : Boundary w :=
  ⟨u.length+v.length, by rw [h]; simp; omega⟩

omit [DecidableEq A] in
private theorem slice_exact {u v z : List A} {w : List A} (h : w=u++v++z) :
    slice w (leftBound h) (rightBound h) = v := by
  simp only [slice,leftBound,rightBound,Nat.add_sub_cancel_left]
  rw [h,List.append_assoc,List.drop_left,List.take_left]

private theorem derives_complete {X : List A} (p : G.raw.Parse X) (u z : List A)
    (h : w=u++p.yield++z) :
    Derivable (R G w) (X,leftBound h,rightBound h) := by
  induction p generalizing u z with
  | @empty X hX =>
    let i := leftBound h
    have he : rightBound h = i := rfl
    rw [he]
    exact step G w (Shape.empty (i := i) hX) (by simp)
  | @leaf X a hX =>
    exact step G w (Shape.letter (i := leftBound h) (j := rightBound h) hX rfl (slice_exact h))
      (by simp)
  | @unit X Y hr p ih =>
    have hs : leftBound h ≤ rightBound h := by
      change u.length ≤ u.length+p.yield.length
      omega
    apply step G w (Shape.single hr hs)
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ih u z h
  | @fork X Y Z hr p q ihp ihq =>
    have hp : w=u++p.yield++(q.yield++z) := by simpa only [Parse.yield,List.append_assoc] using h
    have hq : w=(u++p.yield)++q.yield++z := by simpa only [Parse.yield,List.append_assoc] using h
    let i := leftBound h
    let k := rightBound hp
    let j := rightBound h
    have hik : i≤k := by change u.length≤u.length+p.yield.length; omega
    have hkj : k≤j := by
      change u.length+p.yield.length≤u.length+(p.yield++q.yield).length
      simp only [List.length_append]
      omega
    apply step G w (Shape.pair hr hik hkj)
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact ihp u (q.yield++z) hp
    · have hk : leftBound hq = k := by apply Fin.ext; simp [leftBound,rightBound,k]
      have hj : rightBound hq = j := by
        apply Fin.ext
        simp [rightBound,j,Parse.yield,Nat.add_assoc]
      simpa only [hk,hj] using ihq (u++p.yield) z hq

def cellEq {w : List A} (x y : Cell w) : Work Bool :=
  both (eqWord x.1 y.1) (both (eqAtom x.2.1 y.2.1) (eqAtom x.2.2 y.2.2))

theorem cellEq_spec {w : List A} (x y : Cell w) : (cellEq x y).value=true ↔ x=y := by
  simp [cellEq,both,eqAtom,eqWord_spec,Prod.mk.injEq,Prod.ext_iff]

def pool : Work (List (Cell w)) :=
  (posPairs w).thenDo (cross G.names)

private def last (w : List A) : Boundary w := ⟨w.length,Nat.lt_succ_self _⟩

def finals : Work (List (Cell w)) :=
  map (fun x => Work.ret (x,0,last w)) G.initial

omit [DecidableEq A] in
theorem pool_mem (x : Cell w) : x ∈ (pool G w).value ↔ x.1 ∈ G.names := by
  rcases x with ⟨X,i,j⟩
  change (X,i,j) ∈ (cross G.names (posPairs w).value).value ↔ _
  simp only [cross_mem,in_posPairs,and_true]

def accept : Work Bool :=
  let U := pool G w
  let rs := combined G w
  let fs := finals G w
  let q := Chart.solve cellEq U.value rs.value fs.value
  ⟨q.value,U.steps+rs.steps+fs.steps+q.steps+3⟩

theorem accept_spec (hheads : ∀ r ∈ (combined G w).value, r.1.1 ∈ G.names) :
    (accept G w).value=true ↔ ofList w ∈ G.raw.lang := by
  change (Chart.solve cellEq (pool G w).value (combined G w).value (finals G w).value).value=true ↔ _
  rw [Chart.solve_spec cellEq cellEq_spec _ _ _
    (fun r hr => (pool_mem G w r.1).mpr (hheads r hr))]
  constructor
  · rintro ⟨c,hc,hdl⟩
    simp only [finals,map_value,Work.ret,List.mem_map] at hc
    obtain ⟨x,hx,rfl⟩ := hc
    obtain ⟨p,hp⟩ := derives_sound G w hdl
    exact ⟨x,hx,p,by simp [hp,slice,last]⟩
  · rintro ⟨X,hX,p,hp⟩
    have h : w=[]++p.yield++[] := by simpa using (ofList.injective hp).symm
    have hL : leftBound h = 0 := Fin.ext rfl
    have hR : rightBound h = last w := Fin.ext (by simp [rightBound,last,ofList.injective hp])
    refine ⟨(X,0,last w), ?_, by simpa only [hL,hR] using derives_complete G w p [] [] h⟩
    simp only [finals,map_value,Work.ret,List.mem_map]
    exact ⟨X,hX,rfl⟩

end P11.WordWork.Span
