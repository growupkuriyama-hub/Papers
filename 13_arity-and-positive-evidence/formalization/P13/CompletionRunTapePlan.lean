import P13.CompletionOrderedHeads
import P13.MCFGExactChunkPlan

/-! Compile the actual token row of a run interior to an ordered
donor band. Literals advance by one old position. Every component
advances by its original length, independently of its revised size. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG P13.MCFG.Record P13.MCFG.Chunk

variable {A : Type*} {d : ℕ}

inductive Retained (A : Type*) (d : ℕ) where
  | letter (a : A)
  | component (i : Fin d) (positive : PosWord A)

def Retained.token : Retained A d → Token A d
  | .letter a => .letter a
  | .component i _ => .hole i

def Retained.word : Retained A d → Word A
  | .letter a => FreeMonoid.of a
  | .component _ v => v.val

structure SpanFilling (x y : Tuple A d) where
  spans : Fin d → List (Span A)
  old : ∀ j, Span.render false (spans j)=(x j).val
  new : ∀ j, Span.render true (spans j)=(y j).val

def Retained.bounded (D : ℕ) {x y : Tuple A d} (F : SpanFilling x y) :
    Retained A d → Prop
  | .letter _ => True
  | .component j v =>
    v.val.length  ≤  spanMass (F.spans j)+3*D*(spanMass (F.spans j)+1)

structure RunTapePlan (a : PosWord A) (n D i : ℕ) {x y : Tuple A d}
    (F : SpanFilling x y) (row : List (Token A d)) where
  band : DonorBand a n i (i+(spelling x row).length)
  retained : List (Retained A d)
  raw : body a.val true band.cells=spelling y row
  clipped : body a.val false band.cells=(retained.map Retained.word).prod
  tokens : retained.map Retained.token=row
  budget : ∀ p∈retained, p.bounded D F

private theorem head_slice (xs pre tail : List A) (i : ℕ)
    (he : (xs.drop i).take (pre.length+tail.length)=pre++tail) :
    (xs.drop i).take pre.length=pre ∧ (xs.drop (i+pre.length)).take tail.length=tail := by
  constructor
  · have h := congrArg (List.take pre.length) he
    simpa only [List.take_take,min_eq_left (Nat.le_add_right ..),List.take_left] using h
  · have h := congrArg (List.drop pre.length) he
    simpa only [List.drop_take,Nat.add_sub_cancel_left,List.drop_drop,List.drop_left] using h

private theorem length_token_cons (x : Tuple A d) (z : Token A d) (row : List (Token A d)) :
    (spelling x (z::row)).length=(z.at x).length+(spelling x row).length :=
  FreeMonoid.length_mul ..

private theorem spelling_token_cons (x : Tuple A d) (z : Token A d) (row : List (Token A d)) :
    spelling x (z::row)=z.at x*spelling x row := rfl

private theorem positive_prod {cs : List (Chunk A)} {rs : List (Word A)} {D : ℕ}
    (p : Pack D cs rs) (hcs : cs≠[]) : rs.prod≠1 := by
  cases p with
  | nil => exact (hcs rfl).elim
  | @old _ r _ _ hp h =>
    intro he
    have hlen := congrArg FreeMonoid.length he
    rw [List.prod_cons,FreeMonoid.length_mul,FreeMonoid.length_one] at hlen
    exact r.property (FreeMonoid.length_eq_zero.mp (by omega))
  | @keep _ _ v _ _ h =>
    intro he
    have hlen := congrArg FreeMonoid.length he
    rw [List.prod_cons,FreeMonoid.length_mul,FreeMonoid.length_one] at hlen
    exact v.property (FreeMonoid.length_eq_zero.mp (by omega))

private theorem band_cast_cells {a : PosWord A} {n l r q : ℕ} (h : r=q)
    (P : DonorBand a n l r) : (h ▸ P : DonorBand a n l q).cells=P.cells := by
  cases h
  rfl

/-- One local scan of an unmarked run interior. The resulting
literal/component template is exactly its original token row, so
packed residues never swallow a component boundary. -/
theorem run_tape_plan (a : PosWord A) (n D : ℕ) (hD : a.val.length ≤ D)
    {x y : Tuple A d} (F : SpanFilling x y) (row : List (Token A d)) (i : ℕ)
    (hl : 4 * a.val.length ≤ i)
    (hr : i+(spelling x row).length ≤ (n-1)*a.val.length)
    (hs : ((a.val^n).toList.drop i).take (spelling x row).length=(spelling x row).toList) :
    Nonempty (RunTapePlan a n D i F row) := by
  induction row generalizing i with
  | nil =>
    exact ⟨⟨⟨[],[],rfl,.nil,by simp⟩,[],rfl,rfl,rfl,by simp⟩⟩
  | cons z zs ih =>
    let old := z.at x
    have hLen := length_token_cons x z zs
    rw [hLen] at hr
    change i+(old.length+(spelling x zs).length) ≤ (n-1)*a.val.length at hr
    have hf : ((a.val^n).toList.drop i).take (old.length+(spelling x zs).length)=
        old.toList++(spelling x zs).toList := by
      rw [←hLen,hs,spelling_token_cons,FreeMonoid.toList_mul]
    have hCut := head_slice _ _ _ _ hf
    obtain ⟨R⟩ := ih (i+old.length) (by omega) (by omega) hCut.2
    have hbound : i+old.length+(spelling x zs).length=i+(spelling x (z::zs)).length := by
      dsimp only [old]
      rw [hLen]
      omega
    have headEnd : i+old.length ≤ (n-1)*a.val.length := by omega
    obtain ⟨B,ret,hraw,hclip,htok,hret⟩ :
        ∃ B : DonorBand a n i (i+old.length), ∃ ret : Retained A d,
          body a.val true B.cells=z.at y ∧ body a.val false B.cells=ret.word ∧
          ret.token=z ∧ ret.bounded D F := by
      cases z with
      | letter c =>
        exact ⟨DonorBand.plain a n i _ (FreeMonoid.of c),.letter c,
          by simp [DonorBand.plain,body,RunCell.word,Token.at],
          by simp [DonorBand.plain,body,RunCell.word,Retained.word],rfl,trivial⟩
      | hole j =>
        have he : old=(x j).val := rfl
        obtain ⟨P⟩ := exact_plan_for_spans a n D hD (F.spans j) i hl
          (by rw [F.old,←he]; exact headEnd) (by rw [F.old,←he]; exact hCut.1)
        have hn : group (F.spans j)≠[] := by
          intro hz
          have hw := render_group false (F.spans j)
          rw [hz,F.old] at hw
          exact (x j).property hw.symm
        let r : PosWord A := ⟨P.residues.prod,positive_prod P.pack hn⟩
        have hEq : i+(render false (group (F.spans j))).length=i+old.length := by
          rw [render_group,F.old,he]
        refine ⟨hEq ▸ P.band,.component j r,?_,?_,rfl,?_⟩
        · rw [band_cast_cells]
          change body a.val true P.cells=_
          rw [P.raw,render_group,F.new]
          rfl
        · rw [band_cast_cells]
          change body a.val false P.cells=_
          rw [P.clipped]
          rfl
        · change P.residues.prod.length  ≤  spanMass (F.spans j)+3*D*(spanMass (F.spans j)+1)
          have hp := P.pack.length_bound
          rw [mass_group] at hp
          exact hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (oldCount_bound _)) _)
    have hL : i ≤ i+old.length := Nat.le_add_right _ _
    have hR : i+old.length ≤ i+old.length+(spelling x zs).length := Nat.le_add_right _ _
    let J := B.join R.band hL hR (le_refl _)
    have hCells : (hbound ▸ J : DonorBand a n i (i+(spelling x (z::zs)).length)).cells=J.cells := band_cast_cells hbound J
    refine ⟨⟨hbound ▸ J,ret::R.retained,?_,?_,?_,?_⟩⟩
    · rw [hCells]
      dsimp only [J]
      rw [DonorBand.spell_join,hraw,R.raw]
      rfl
    · rw [hCells]
      dsimp only [J]
      rw [DonorBand.spell_join,hclip,R.clipped]
      rfl
    · simp only [List.map_cons,htok,R.tokens]
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact hret
      · exact R.budget p hp


def SpanFilling.fromAligned {N : Type*} {G : Grammar A N} {X : N}
    {t : Tree G X} {o : Overlay G X} (al : Overlay.Aligned G t o)
    (P : ShortPlan G) (path : List ℕ) : SpanFilling t.eval (o.material P).eval :=
  ⟨al.compile P path,al.render_original P path,al.render_material P path⟩

/-- With the four-copy prefix and final copy already isolated
by the marked tape split, the scan needs only the exact original
spelling of the interior. -/
theorem interior_tape_plan (a : PosWord A) (e D : ℕ) (hD : a.val.length ≤ D)
    {x y : Tuple A d} (F : SpanFilling x y) (row : List (Token A d))
    (he : spelling x row=a.val^(e+1)) :
    Nonempty (RunTapePlan a (e+6) D (4*a.val.length) F row) := by
  open P11.FixedTyping.LowerCodeWords in
  apply run_tape_plan a (e+6) D hD F row _ (le_refl _)
  · rw [he,len_pow,show e+6-1=e+5 by omega,Nat.mul_comm (e+5)]
    simp only [Nat.mul_add]
    rw [Nat.mul_comm 4]
    omega
  · rw [he,show a.val^(e+6)=a.val^4*(a.val^(e+1)*a.val) by
      calc
        a.val^(e+6)=a.val^4*(a.val^(e+1)*a.val^1) := by rw [←pow_add,←pow_add]; congr 1; omega
        _ = _ := by rw [pow_one]]
    rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul]
    have hp : (a.val^4).toList.length=4*a.val.length := (len_pow _ _).trans (Nat.mul_comm _ _)
    rw [List.drop_left' hp]
    exact List.take_left

theorem RunTapePlan.head_fits {a : PosWord A} {e D i : ℕ} {x y : Tuple A d}
    {F : SpanFilling x y} {row : List (Token A d)} (P : RunTapePlan a (e+6) D i F row) :
    moved P.band.cells ≤ e+1 := by
  rw [P.band.copies]
  have hn := Candidate.movable_le P.band.ordered
  omega


theorem RunTapePlan.residue_for {a : PosWord A} {n D i : ℕ} {x y : Tuple A d}
    {F : SpanFilling x y} {row : List (Token A d)} (P : RunTapePlan a n D i F row)
    {j : Fin d} (h : Token.hole j∈row) :
    ∃ v : PosWord A, Retained.component j v∈P.retained ∧
      v.val.length ≤ spanMass (F.spans j)+3*D*(spanMass (F.spans j)+1) := by
  rw [←P.tokens] at h
  obtain ⟨r,hr,ht⟩ := List.mem_map.mp h
  cases r with
  | letter a => cases ht
  | component k v =>
    have hk := Token.hole.inj ht
    subst k
    exact ⟨v,hr,P.budget _ hr⟩

/-- The actual scan produces the certified collectable words,
not just the bounded residual lengths. Both margins stay fixed. -/
theorem RunTapePlan.collects {S : Type*} [Semigroup S] {s : PosWord A →ₙ* S}
    {L : Set (Word A)} (hL : SubTwo L s) {a : PosWord A} {n D i : ℕ}
    {x y : Tuple A d} {F : SpanFilling x y} {row : List (Token A d)}
    (P : RunTapePlan a n D i F row) (ha : s a*s a=s a)
    (hocc : ∃ p q : Word A, p*a.val^4*q∈L) :
    Mirrors L (a.val*a.val^3*spelling y row*a.val)
      (a.val^(moved P.band.cells+1)*a.val^3*(P.retained.map Retained.word).prod*a.val) := by
  have hp := (RunRow.mk a P.band.cells).gather hL ha hocc
  simpa only [RunRow.render,if_true,if_false,Bool.false_eq_true,zero_add,pow_one,
    P.raw,P.clipped] using hp

end P13.Completion
