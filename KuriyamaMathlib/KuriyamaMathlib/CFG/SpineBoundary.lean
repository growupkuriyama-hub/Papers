import KuriyamaMathlib.CFG.PurePrefixSpine

/-! Descend the original bounded marker spine past an arbitrary
left prefix, losing at most one edge's weight from the following
pure block. The output retains the same inner spine and exact
left/right context, permitting successive block-localized pumps. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem spine_prefix_cut_or_cross (front l x tail : Word α)
    (he : l ++ x = front ++ tail) :
    (∃ rest, front = l ++ rest ∧ x = rest ++ tail) ∨
    (∃ z, l = front ++ z ∧ z ++ x = tail) := by
  induction front generalizing l with
  | nil =>
    exact Or.inr ⟨l, by simp, by simpa using he⟩
  | cons a front ih =>
    cases l with
    | nil => exact Or.inl ⟨a::front, by simp, by simpa using he⟩
    | cons b l =>
      have he' : b :: (l ++ x) = a :: (front ++ tail) := by
        simpa only [List.cons_append] using he
      obtain ⟨hab, ht⟩ := List.cons.inj he'
      subst b
      rcases ih l ht with ⟨rest,hf,hx⟩ | ⟨z,hl,hx⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append, hf], hx⟩
      · exact Or.inr ⟨z, by simp only [List.cons_append, hl], hx⟩

theorem spine_pure_eq_replicate (s : α) (w : Word α)
    (h : PureWord s w) : w = List.replicate w.length s := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he := h a (by simp)
    subst a
    have hw := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons s) hw

/-- Once the prefix is consumed, the next block has lost no more
than cap letters. The local context is extracted from the very same
spine, not from a new derivation of the same word. -/
theorem bounded_spine_drop_prefix (R : MixedRules N α) (m s : α)
    (weight : α → Nat) (hs : weight s = 1) (cap : Nat)
    {A : N} {x y : Word α}
    (h : BoundedMarkerSpine R m weight cap A x y) :
    ∀ (front tail : Word α) (k : Nat),
      x = front ++ (List.replicate k s ++ tail) →
      cap < k →
      ∃ (B : N) (lost : Nat) (q y' : Word α),
        lost ≤ cap ∧ lost < k ∧
        LocalContext R A B (front ++ List.replicate lost s) q ∧
        BoundedMarkerSpine R m weight cap B
          (List.replicate (k-lost) s ++ tail) y' ∧
        y = y' ++ q := by
  induction h with
  | stop A pre post l r hr hl hy hb =>
    intro front tail k he hk
    rw [he] at hb
    simp only [wordWeight_append, replicate_weight weight s hs] at hb
    omega
  | step A B pre post l r x y hr hl hy hb inner ih =>
    intro front tail k he hk
    have hedge : LocalContext R A B l r := by
      have hh := ReachingContext.child A B [] [] l r pre post
        (ReachingContext.root A (by simp : A∈({A}:Set N))) hr hl hy
      simpa [LocalContext] using hh
    rcases spine_prefix_cut_or_cross front l x (List.replicate k s ++ tail) he with
      ⟨rest,hfront,hx⟩ | ⟨z,hleft,hx⟩
    · obtain ⟨C,j,q,y',hj,hjk,hlocal,hinner,hy'⟩ := ih rest tail k hx hk
      refine ⟨C,j,q++r,y',hj,hjk,?_,hinner,?_⟩
      · have hc := reachingContext_compose R {A} hedge hlocal
        simpa only [LocalContext, hfront, List.append_assoc] using hc
      · rw [hy']
        simp only [List.append_assoc]
    · have hzcap : wordWeight weight z ≤ cap := by
        rw [hleft, wordWeight_append] at hb
        omega
      obtain ⟨hzpure,hinner⟩ :=
        pure_prefix_cut weight s hs z x tail k hx (by omega)
      have hzlen := pureWord_weight weight s hs z hzpure
      have hzrep := spine_pure_eq_replicate s z hzpure
      refine ⟨B,z.length,r,y,by omega,by omega,?_,?_,rfl⟩
      · rw [← hzrep, ← hleft]
        exact hedge
      · rw [← hinner]
        exact inner


/-- Extract two ordered pure-block loops from one bounded marker spine.
The intermediate context descends through the residue of the first
block and at most cap letters of the second block. The second pump
is taken from the retained original inner spine. -/
theorem two_pure_prefix_spine_pumps [Fintype N]
    (R : MixedRules N α) (I : Set N) (m s t : α)
    (weight : α → Nat) (hs : weight s = 1) (ht : weight t = 1)
    (cap : Nat) (A : N) (n k : Nat) (tail v : Word α)
    (hA : A∈I)
    (h : BoundedMarkerSpine R m weight cap A
      (List.replicate n s ++ (List.replicate k t ++ tail)) v)
    (hn : (Fintype.card N+1)*cap < n)
    (hk : (Fintype.card N+1)*cap + cap < k) :
    ∃ (E : N) (p q l r : Word α) (rem : Nat) (y : Word α) (B : N) (lost : Nat) (qB yB : Word α),
      ReachingContext R I E p q ∧ LocalContext R E E l r ∧
      0 < wordWeight weight l ∧ PureWord s p ∧ PureWord s l ∧
      0 < rem ∧ lost ≤ cap ∧
      LocalContext R E B (List.replicate rem s ++ List.replicate lost t) qB ∧
      PurePrefixSpinePump R {B} m t weight cap
        (List.replicate (k-lost) t ++ tail) yB tail ∧
      List.replicate n s ++ (List.replicate k t ++ tail) =
        p ++ l ++ (List.replicate rem s ++ (List.replicate k t ++ tail)) ∧
      v = y ++ r ++ q ∧ y = yB ++ qB := by
  obtain ⟨E,p,q,l,r,x,y,hreach,hloop,hpos,hp,hl,hspine,
    ⟨rem,hrem,hx⟩,hu,hv⟩ :=
    pure_prefix_spine_pump R I m s weight hs cap A n
      (List.replicate k t ++ tail) v hA h hn
  obtain ⟨B,lost,qB,yB,hlost,_,hlocal,hinner,hy⟩ :=
    bounded_spine_drop_prefix R m t weight ht cap hspine
      (List.replicate rem s) tail k hx (by omega)
  have hsecond := pure_prefix_spine_pump R ({B}:Set N) m t weight ht cap B
    (k-lost) tail yB (by simp) hinner (by omega)
  refine ⟨E,p,q,l,r,rem,y,B,lost,qB,yB,hreach,hloop,hpos,hp,hl,
    hrem,hlost,hlocal,hsecond,?_,hv,hy⟩
  rw [← hx]
  exact hu

end KuriyamaMathlib
