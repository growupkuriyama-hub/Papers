import P11.CFGAlignedFocus
import P11.CFGRawOutsideTransport

/-! Read a marked occurrence directly in the single block product.
A short remainder can be read by the same transducer, without a
suffix-augmented copy of the input CFG. The product entry is an empty
buffer; its exit need not be an empty buffer. -/
namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG LetterTransducer FreeMonoid
variable {N A S : Type*} [Semigroup S] {G : BinaryCFG N A}

/-- Credits track unread buffered letters. The total spelling of the
emitted blocks cannot exceed the input length plus the old credit,
even on a run that switches into suffix mode. -/
private def credit (p : Phase A) : ℕ :=
  match p with
  | .body b => b.length
  | _ => 0

private theorem output_spelling_bound {D : ℕ} {pre tail : List A}
    {a b : Phase A} {xs : List A} {bs : List (Block A D)} (h : Runs pre tail D a xs bs b) :
    D*bs.length ≤ credit a + xs.length := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    change Step D tail _ _ _ _ at step
    cases step with
    | prefixMore => simpa [emit,credit] using ih.trans (Nat.le_succ _)
    | prefixLast => simpa [emit,credit] using ih.trans (Nat.le_succ _)
    | load buf a h =>
      simp [emit,credit] at ih ⊢
      omega
    | complete buf a h =>
      simp [emit,credit,Nat.mul_add] at ih ⊢
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at h
      omega
    | switch => simpa [emit,credit] using ih.trans (Nat.le_succ _)
    | erase => simpa [emit,credit] using ih.trans (Nat.le_succ _)

theorem short_run_from_empty_buffer_silent {D : ℕ} {pre tail : List A}
    {b : Phase A} {xs : List A} {bs : List (Block A D)}
    (h : Runs pre tail D (.body []) xs bs b) (hshort : xs.length < D) : bs = [] := by
  have hlen := output_spelling_bound h
  cases bs with
  | nil => rfl
  | cons x xs =>
    simp only [credit,List.length_nil,Nat.zero_add,List.length_cons,Nat.mul_add,Nat.mul_one] at hlen
    omega

/-- If the central occurrence is aligned except for its last short
suffix, its actual product parse still emits exactly its whole
blocks. The old right context handles the rest of the accepting run. -/
theorem aligned_focus_with_remainder {D : ℕ} (hD : 0 < D) (pre tail rem : List A)
    (l mid r : List (Block A D)) {X Y : N} (c : ParseContext G X Y) (p : G.Parse X)
    (hl : c.prefixWord = pre++expand l) (hm : p.yield = expand mid++rem)
    (hr : rem++c.suffixWord = expand r++tail) (hs : rem.length < D)
    (hn : mid ≠ []) (hY : Y ∈ G.initial) :
    let H := sliceGrammar G D pre tail
    let e := emptyBuffer D pre tail hD
    ∃ (t : State D pre tail) (h : H.Reach (X,e,t)),
      ∃ q : (trimReach H).Parse ⟨(X,e,t),h⟩, q.yield = mid := by
  dsimp only
  let F := transducer D pre tail
  let e := emptyBuffer D pre tail hD
  let init : State D pre tail := ⟨start pre,start_live D pre tail hD⟩
  let fin : State D pre tail := ⟨stop tail,stop_live D pre tail hD⟩
  have body (w : List (Block A D)) :
      Runs pre tail D (.body []) (expand w) w (.body []) :=
    make_body_run hD _ [] [] w hD hD (by simp)
  have pref : Runs pre tail D (start pre) pre [] (.body []) := by
    cases pre with
    | nil => exact .nil _
    | cons a xs => exact make_prefix_run (a::xs) (by simp)
  have hpre : Runs pre tail D (start pre) c.prefixWord l (.body []) := by
    rw [hl]
    simpa using pref.append (body l)
  have hsuf : Runs pre tail D (.body []) (rem++c.suffixWord) r (stop tail) := by
    rw [hr]
    cases tail with
    | nil => simpa [stop] using body r
    | cons a xs =>
      exact make_body_to_suffix (b:=[]) (r:=[]) hD hD (by simp) (by simp) (by simp)
  have aligned {u v : State D pre tail} {w : List A} {o : List (Block A D)}
      (h : Runs pre tail D u.val w o v.val) : F.Run u w o v := by
    obtain ⟨_,h'⟩ := restore_run hD h u.property
    exact h'
  have lrun : F.Run init c.prefixWord l e := aligned hpre
  obtain ⟨t,ys,zs,rfl,yrun,zrun⟩ := Run.split rem c.suffixWord
    (show F.Run e _ _ fin from aligned hsuf)
  have hyp : ys = [] := short_run_from_empty_buffer_silent (forget_run yrun) hs
  subst ys
  have mrun : F.Run e p.yield mid t := by
    rw [hm]
    simpa only [List.append_nil] using (aligned (u:=e) (v:=e) (body mid)).append yrun
  obtain ⟨d,_,_⟩ := Product.lift_context c lrun zrun
  obtain ⟨q,hq⟩ := Product.parse_complete p mrun hn
  have reach : (sliceGrammar G D pre tail).Reach (X,e,t) :=
    ⟨(Y,init,fin),⟨hY,rfl,rfl⟩,⟨d⟩⟩
  exact ⟨t,reach,q.restrictReach reach,by simpa using hq⟩

def DirectSliceRepBound (G : BinaryCFG N A) (s : PosWord A →ₙ* S)
    (K : MinimalIdeal S) {D : ℕ} (hD : 0 < D) (C : ℕ) : Prop :=
  ∀ pre tail : List A, pre.length < D → tail.length < D →
    let H := sliceGrammar G D pre tail
    let t := extendTyping (sliceTyping s hD)
    ∀ X (p : (trimReach H).Parse X), ¬liftedIdeal K (t (ofList p.yield)) →
      ∃ w : List (Block A D), w ≠ [] ∧ t (ofList w)=t (ofList p.yield) ∧
        w.length ≤ C ∧ WordDist H.lang (ofList p.yield) (ofList w)

theorem raw_outside_of_direct_slice_bound (s : PosWord A →ₙ* S) (K : MinimalIdeal S)
    {D C : ℕ} (hD : 0 < D) (hB : DirectSliceRepBound G s K hD C)
    (sub : PositiveWordSubst G.lang s) {X Y : N} (c : ParseContext G X Y)
    (hY : Y ∈ G.initial) (p : G.Parse X)
    (hout : ¬liftedIdeal K (extendTyping s (ofList p.yield))) :
    ∃ w : List A, w ≠ [] ∧ extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      w.length ≤ D*C+D ∧ WordDist G.lang (ofList p.yield) (ofList w) := by
  let a := p.yield.length-p.yield.length%D
  let v := p.yield.take a
  let rem := p.yield.drop a
  have ha : a≤p.yield.length := Nat.sub_le ..
  have hp : p.yield=v++rem := (List.take_append_drop a p.yield).symm
  have hvlen : v.length=a := by simp [v,Nat.min_eq_left ha]
  have hrlen : rem.length<D := by
    have hmod := Nat.mod_lt p.yield.length hD
    have hle := Nat.mod_le p.yield.length D
    simp only [rem,List.length_drop,a]
    omega
  have hvmod : D∣v.length := by
    rw [hvlen]
    exact ⟨p.yield.length/D,by
      have h := Nat.mod_add_div p.yield.length D
      dsimp [a]
      omega⟩
  by_cases hv : v=[]
  · refine ⟨p.yield,p.yield_ne_nil,rfl,?_,fun _ _ => Iff.rfl⟩
    have hl : p.yield.length=rem.length := by rw [hp,hv,List.nil_append]
    omega
  obtain ⟨pre,tail,l,mid,r,hpre,htail,hl,hm,hr⟩ :=
    aligned_context_ends hD c.prefixWord v (rem++c.suffixWord) hvmod
  have hmid : mid≠[] := by
    intro he
    exact hv (by simpa [he] using hm)
  obtain ⟨_,_,focus,hfocus⟩ := aligned_focus_with_remainder hD pre tail rem l mid r c p hl
    (by rw [hp,hm]) hr hrlen hmid hY
  let ee := extendTyping s
  let ex := expandHom A D
  let rr := ofList rem
  let old := ofList mid
  have hV : ex old * rr=ofList p.yield := by
    change ofList (expand mid)*ofList rem=ofList p.yield
    rw [← hm,← ofList_append,← hp]
  have hfout : ¬liftedIdeal K (extendTyping (sliceTyping s hD) (ofList focus.yield)) := by
    rw [hfocus,extend_sliceTyping]
    intro hi
    apply hout
    rw [← hV,map_mul]
    exact (liftedIdeal_mul K).mul_right hi
  obtain ⟨u,hu,he,hUL,hdist⟩ := hB pre tail hpre htail _ focus hfout
  rw [hfocus] at he hdist
  have rEq : ex (ofList r)*ofList tail=rr*ofList c.suffixWord := by
    change ofList (expand r)*ofList tail=ofList rem*ofList c.suffixWord
    rw [← ofList_append,← ofList_append,← hr]
  have accept : (ofList pre*ex (ofList l))*(ex old*rr)*ofList c.suffixWord ∈ G.lang := by
    rw [hV]
    change (ofList pre*ofList (expand l))*ofList p.yield*ofList c.suffixWord ∈ G.lang
    rw [← ofList_append,← hl]
    exact c.plug_mem_lang hY p
  have hOldPos : old≠1 := by
    intro h
    exact hmid (ofList.injective h)
  have hNewPos : ofList u≠1 := by
    intro h
    exact hu (ofList.injective h)
  have hf := slice_to_raw_distribution hD s sub pre tail (ofList l) (ofList r)
    old (ofList u) rr (ofList c.suffixWord) hOldPos hNewPos rEq accept hdist he.symm
  rw [hV] at hf
  refine ⟨expand u++rem,?_,?_,?_,?_⟩
  · intro he'
    have hlen := congrArg List.length he'
    simp only [List.length_append,expand_length,List.length_nil] at hlen
    exact hu (List.length_eq_zero_iff.mp ((Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hlen).1).resolve_right hD.ne'))
  · rw [ofList_append,← hV,map_mul,map_mul]
    change ee (ex (ofList u))*ee rr=ee (ex old)*ee rr
    rw [← extend_sliceTyping hD s (ofList u),← extend_sliceTyping hD s old]
    rw [he]
  · simp only [List.length_append,expand_length]
    exact (Nat.add_le_add (Nat.mul_le_mul_right D hUL) hrlen.le).trans_eq (by rw [Nat.mul_comm C D])
  · exact hf

end P11.FixedTyping.AlignedBlocks
