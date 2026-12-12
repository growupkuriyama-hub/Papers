import P11.CFGPartBounds
import P11.LocalPeriodSiteGroup

/-! Use a single literal partition to shorten the interiors of all
cells, while retaining the first and last copies of every cell and
the two surrounding exteriors. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG CutFrontier

variable {A N : Type*} {G : BinaryCFG N A} {X : N}

theorem maskWords_append (pick : ℕ → Bool) {orig alt : List (List A)}
    (h : orig.length=alt.length) (u v : List (List A)) (i : ℕ) :
    maskWords pick (orig++u) (alt++v) i =
      maskWords pick orig alt i ++ maskWords pick u v (i+orig.length) := by
  induction orig generalizing alt i with
  | nil =>
    have h₀ : alt=[] := by simpa using h.symm
    simp [h₀,maskWords]
  | cons x orig ih =>
    cases alt with
    | nil => simp at h
    | cons y alt =>
      simp only [List.length_cons,Nat.add_left_inj] at h
      simp only [List.cons_append, maskWords, ih h, List.length_cons, List.append_assoc]
      rw [show i+1+orig.length=i+(orig.length+1) by omega]

abbrev Triple (A : Type*) := List A × List A × List A

def Triple.asPieces (x : Triple A) : List (List A) := [x.1,x.2.1,x.2.2]

private theorem as_triples (n : ℕ) (xs : List (List A)) (h : xs.length=3*n) :
    ∃ t : List (Triple A), t.length=n ∧ t.flatMap Triple.asPieces=xs := by
  induction n generalizing xs with
  | zero =>
    have h' : xs=[] := by simpa using h
    exact ⟨[],rfl,h'.symm⟩
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons a as =>
      cases as with
      | nil => simp at h; omega
      | cons b bs =>
        cases bs with
        | nil => simp at h; omega
        | cons c cs =>
          have h' : cs.length=3*n := by simp only [List.length_cons,Nat.mul_succ] at h; omega
          obtain ⟨ts,ht,he⟩ := ih cs h'
          exact ⟨(a,b,c)::ts,by simp [ht],by simp [Triple.asPieces,he]⟩

def cellPick (pick : ℕ → Bool) (i : ℕ) : Bool :=
  (i%3 == 2) && pick (i/3)

private theorem cellPick_steps (f : ℕ → Bool) (i : ℕ) :
    cellPick f (1+3*i)=false ∧ cellPick f (2+3*i)=f i ∧ cellPick f (3+3*i)=false := by
  simp [cellPick,Nat.add_mul_div_left 2 i (by decide : 0<(3:ℕ))]

def cellWords (part mid : List A) (pick : ℕ → Bool) :
    List (List A) → ℕ → List A
  | [], _ => []
  | m::ms, i => part ++ (if pick i then m else mid) ++ part ++ cellWords part mid pick ms (i+1)

private theorem mask_triples (part mid : List A) (pick : ℕ → Bool)
    (ts : List (Triple A)) (i : ℕ) :
    maskWords (cellPick pick) (List.replicate ts.length [part,mid,part]).flatten
      (ts.flatMap Triple.asPieces) (1+3*i) = cellWords part mid pick (ts.map (fun x => x.2.1)) i := by
  induction ts generalizing i with
  | nil => rfl
  | cons x ts ih =>
    obtain ⟨a,b,c⟩ := x
    obtain ⟨h₁,h₂,h₃⟩ := cellPick_steps pick i
    simp only [List.length_cons,List.replicate_succ,List.flatten_cons,List.flatMap_cons,
      Triple.asPieces,List.cons_append,List.nil_append,List.map_cons,cellWords,maskWords,h₁]
    rw [show 1+3*i+1=2+3*i by omega,h₂,show 2+3*i+1=3+3*i by omega,h₃]
    rw [show 3+3*i+1=1+3*(i+1) by omega,ih]
    simp only [Bool.false_eq_true,if_false,List.append_assoc]

private theorem length_original_cells (part mid : List A) (n : ℕ) :
    (List.replicate n [part,mid,part]).flatten.length=3*n := by
  simp [List.length_flatten,List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm]

/-- From an actual derivation with a tiled interior, obtain all
shortening alternatives at once. The old outer words and the copies
on both sides of every cell remain literally unchanged. -/
theorem replay_cell_middles (short : ShortChoice G T)
    (p : Parse G X) (pre part mid post : List A) (n : ℕ)
    (h : p.yield=pre++(List.replicate n (part++mid++part)).flatten++post) :
    ∃ mids : List (List A), mids.length=n ∧
      (∀ m ∈ mids, m.length≤(2*p.height+1)*T) ∧
      ∀ pick : ℕ → Bool, ∃ q : Parse G X, q.yield=pre++cellWords part mid pick mids 0++post := by
  let ref := (List.replicate n [part,mid,part]).flatten
  have hflat : ref.flatten=(List.replicate n (part++mid++part)).flatten := by
    dsimp only [ref]
    clear h
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,List.flatten_cons,ih,List.append_assoc]
  have hRef : ([pre]++ref++[post]).flatten=p.yield := by
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,hflat,h]
  obtain ⟨alt,hAltLen,hAltBound,hReplay⟩ := replay_reference_parts short p _ hRef
  have hAltLen' : alt.length=3*n+2 := by
    simp [ref,length_original_cells] at hAltLen
    omega
  cases alt with
  | nil => simp at hAltLen'
  | cons e rem =>
    simp only [List.length_cons] at hAltLen'
    let tri := rem.take (3*n)
    let tail := rem.drop (3*n)
    have hL : (tri : List (List A)).length=3*n := by simp [tri,List.length_take]; omega
    have hR : (tail : List (List A)).length=1 := by simp [tail,List.length_drop]; omega
    obtain ⟨ts,hTs,hTsEq⟩ := as_triples n tri hL
    let mids := ts.map (fun t => t.2.1)
    refine ⟨mids,by simp [mids,hTs],?_,?_⟩
    · intro m hm
      obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
      apply hAltBound
      apply List.mem_cons_of_mem
      have hM : m∈tri := by
        rw [← he,← hTsEq]
        exact List.mem_flatMap.mpr ⟨t,ht,by simp [Triple.asPieces]⟩
      exact List.mem_of_mem_take hM
    · intro pick
      obtain ⟨q,hq⟩ := hReplay (cellPick pick)
      have hh : rem=tri++tail := (List.take_append_drop _ _).symm
      rw [show e::rem=[e]++tri++tail by simp [hh,List.append_assoc]] at hq
      have hr : ref.length=tri.length := by
        rw [hL]
        exact length_original_cells part mid n
      rw [maskWords_append (cellPick pick) (orig:=[pre]++ref) (alt:=[e]++tri)
        (by simp [hr]) [post] tail 0] at hq
      rw [maskWords_append (cellPick pick) (orig:=[pre]) (alt:=[e])
        (by simp) ref tri 0] at hq
      simp only [List.length_append,List.length_singleton,Nat.zero_add] at hq
      have hs : maskWords (cellPick pick) [pre] [e] 0=pre := by simp [maskWords,cellPick]
      have hm : maskWords (cellPick pick) ref tri 1=cellWords part mid pick mids 0 := by
        simpa only [Nat.mul_zero,Nat.add_zero,hTs,hTsEq,mids,ref] using mask_triples part mid pick ts 0
      have hpost : cellPick pick (1+ref.length)=false := by
        rw [show ref.length=3*n from length_original_cells part mid n]
        exact (cellPick_steps pick n).1
      have ht : maskWords (cellPick pick) [post] tail (1+ref.length)=post := by
        obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp hR
        simp [hw,maskWords,hpost]
      rw [hs,hm,ht] at hq
      exact ⟨q,hq⟩

end P11.FixedTyping.LocalPeriod
