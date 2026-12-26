import P13.EditionDec24
import P13.LowerFiveSource
import P13.DeleteOutputType
import P11.GuardedBlocks

/-! Sections 1, 2 and 3. The same language under two typings. -/
namespace P13.Examples.Brackets
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.Lower P13.Lower.SourceParser
open P13.WordOperator P13.TupleContext

local instance sourceFinite : Fintype Source :=
  Fintype.ofList [.leaf,.full,.closeFull,.reduced,.closeReduced] (by intro a; cases a <;> simp)
local instance wordEq : DecidableEq (Word Source) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
local instance zeroSemigroup : Semigroup Bool where
  mul := or
  mul_assoc := Bool.or_assoc

def typing (mark : Source → Bool) : PosWord Source →ₙ* Bool where
  toFun x := x.val.toList.any mark
  map_mul' x y := by
    change (x.val*y.val).toList.any _ = _
    rw [FreeMonoid.toList_mul,List.any_append]
    rfl

def sB := typing fun a => a != .leaf
def sU := typing fun a => a == .reduced || a == .closeReduced
def W (i : ℕ) : Set (Word Source) := {w | SrcWord i w.toList}
def star (i : ℕ) := FreeMonoid.ofList (fullWord i)
def smaller (i : ℕ) := W i \ {star i}

theorem one_hole (i : ℕ) (s : PosWord Source →ₙ* Bool) : SubOne (W i) s := by
  rintro x y _ ⟨l,r,hx,hy⟩ p q
  simp only [W,Set.mem_setOf_eq,FreeMonoid.toList_mul] at hx hy ⊢
  exact (source_substitution hx hy).1 _ _

private theorem unmarked (i : ℕ) {w : Word Source} (hw : w∈W i) :
    extendTyping sU w = (false : WithOne Bool) ↔ w=star i := by
  have h : SrcWord i w.toList := hw
  have hn : w≠1 := by
    intro he
    exact h.nonempty (by rw [he]; rfl)
  let x : PosWord Source := ⟨w,hn⟩
  have he : extendTyping sU w=(sU x : WithOne Bool) := extendTyping_pos sU x
  rw [he,WithOne.coe_inj]
  change w.toList.any (fun a => a == .reduced || a == .closeReduced) = false ↔ _
  have hf (n : ℕ) : (fullWord n).any (fun a => a == .reduced || a == .closeReduced)=false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [fullWord,List.any_append,ih]
  constructor
  · intro hb
    have hnr : Source.reduced ∉ w.toList := by
      intro hm
      have ht : w.toList.any (fun a => a == .reduced || a == .closeReduced)=true :=
        List.any_eq_true.mpr ⟨.reduced,hm,rfl⟩
      exact Bool.false_ne_true (hb.symm.trans ht)
    exact FreeMonoid.toList.injective ((no_reduced_iff h).mp hnr)
  · rintro rfl
    exact hf i

theorem delete_U (i : ℕ) : SubOne (smaller i) sU := by
  have he : smaller i=DeleteOutputType.deleted (extendTyping sU) (W i) (false : WithOne Bool) := by
    ext w
    change (w∈W i ∧ w≠star i) ↔ (w∈W i ∧ extendTyping sU w≠(false : WithOne Bool))
    exact and_congr_right fun h => not_congr (unmarked i h).symm
  rw [he]
  intro x y ht hc
  exact DeleteOutputType.positiveSubst sU _ false (one_hole i sU) ht hc

theorem forced_star (i : ℕ) {H : Type} {op : Set (Word Source) → H}
    {lang : H → Set (Word Source)} {C D : Set (Word Source)}
    (hc : CharSample op lang (W i) C) (hd : CharSample op lang (smaller i) D) :
    star i∈C ∧ (star i).length=3*2^i-2 := by
  have hm : star i∈W i := fullWord_mem i
  have hne : (W i \ smaller i).Nonempty := ⟨star i,hm,fun h => h.2 rfl⟩
  have sub : smaller i ⊆ W i := Set.diff_subset
  obtain ⟨x,hx,hw,hn⟩ := characteristic_exclusion sub hne hc hd
  have he : x=star i := by_contra fun h => hn ⟨hw,h⟩
  exact ⟨he ▸ hx,fullWord_length i⟩

def wrap (w : Word Source) : Word Source :=
  FreeMonoid.of .reduced*w*FreeMonoid.of .closeReduced

def unary (x : PosWord Source) := letter Source.reduced*x*letter Source.closeReduced
def binary (x y : PosWord Source) := letter Source.full*(x*y)*letter Source.closeFull
def u : ℕ → PosWord Source
  | 0 => letter .leaf
  | i+1 => unary (u i)
def b (i : ℕ) := binary (u i) (u i)

def sample : ℕ → Finset (Word Source)
  | 0 => {(u 0).val}
  | i+1 => insert (b i).val ((sample i).image wrap)

theorem u_mem (i : ℕ) : (u i).val∈sample i := by
  induction i with
  | zero => exact Finset.mem_singleton_self _
  | succ i ih => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,ih,rfl⟩)

theorem sample_subset (i : ℕ) : (sample i : Set (Word Source)) ⊆ W i := by
  induction i with
  | zero =>
    intro w hw
    obtain rfl := Finset.mem_singleton.mp (show w∈({(u 0).val} : Finset _) from hw)
    exact SrcWord.leaf
  | succ i ih =>
    intro w hw
    change w∈sample (i+1) at hw
    rw [sample] at hw
    rcases Finset.mem_insert.mp hw with rfl|h
    · have hh : SrcWord i (u i).val.toList := ih (u_mem i)
      change SrcWord (i+1) (b i).val.toList
      simpa only [b,binary,PosWord.val_mul,FreeMonoid.toList_mul,letter_toList,List.append_assoc]
        using SrcWord.full hh hh
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact SrcWord.reduce (ih hx)

private theorem inject_wrap : Function.Injective wrap := by
  intro x y h
  exact mul_left_cancel (mul_right_cancel h)

private theorem fresh (i : ℕ) : (b i).val ∉ (sample i).image wrap := by
  intro h
  obtain ⟨x,_,he⟩ := Finset.mem_image.mp h
  have bad := congrArg (fun w : Word Source => w.toList.head?) he
  exact absurd (show some Source.reduced=some Source.full from bad) (by decide)

theorem sample_card (i : ℕ) : (sample i).card=i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sample,Finset.card_insert_of_not_mem (fresh i),Finset.card_image_of_injective _ inject_wrap,ih]

theorem u_length (i : ℕ) : (u i).val.length=2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [u,unary,PosWord.val_mul,FreeMonoid.length_mul,ih,show (letter Source.reduced).val.length=1 by rfl,
      show (letter Source.closeReduced).val.length=1 by rfl]
    omega

theorem b_length (i : ℕ) : (b i).val.length=4*(i+1) := by
  simp only [b,binary,PosWord.val_mul,FreeMonoid.length_mul,u_length,
    show (letter Source.full).val.length=1 by rfl,show (letter Source.closeFull).val.length=1 by rfl]
  omega

theorem sample_cost (i : ℕ) : (∑ w ∈ sample i, (w.length+1))=3*i^2+4*i+2 := by
  induction i with
  | zero => simp [sample,u_length]
  | succ i ih =>
    rw [sample,Finset.sum_insert (fresh i),Finset.sum_image inject_wrap.injOn,b_length]
    have hw (w : Word Source) : (wrap w).length+1=(w.length+1)+2 := by
      simp only [wrap,FreeMonoid.length_mul,FreeMonoid.length_of]
      omega
    simp only [hw,Finset.sum_add_distrib,ih,Finset.sum_const,smul_eq_mul,sample_card]
    ring

theorem sample_length {i : ℕ} (hi : 0 < i) {w : Word Source} (hw : w∈sample i) :
    w.length≤4*i := by
  induction i generalizing w with
  | zero => omega
  | succ i ih =>
    rw [sample] at hw
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact (b_length i).le
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    simp only [wrap,FreeMonoid.length_mul,FreeMonoid.length_of]
    cases i with
    | zero =>
      rw [sample,Finset.mem_singleton] at hx
      rw [hx,u_length]
      decide
    | succ i =>
      have hl := ih (by omega) hx
      omega

theorem star_absent {i : ℕ} (hi : 2 ≤ i) : star i∉sample i := by
  have big : 4*i+2<3*2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  intro h
  have hl := sample_length (by omega) h
  have he : (star i).length=3*2^i-2 := fullWord_length i
  omega

private theorem bracket {K : Finset (Word Source)} (a z : Source) {x y : PosWord Source}
    (ho : Observed K ((letter a).val*x.val*(letter z).val)) (d : Derives sB K x y) :
    Derives sB K (letter a*x*letter z) (letter a*y*letter z) :=
  .split ho (.split ho.left (.letter a rfl ho.left.left) d) (.letter z rfl ho.right)

private theorem complete {K : Finset (Word Source)} {i : ℕ} {v : List Source}
    (hv : SrcWord i v) (l r : Word Source) (hk : ∀ w∈sample i, l*w*r∈K) :
    ∃ y : PosWord Source, y.val.toList=v ∧ Derives sB K (u i) y := by
  induction hv generalizing l r with
  | leaf => exact ⟨u 0,rfl,.letter .leaf rfl ⟨l,r,hk _ (u_mem 0)⟩⟩
  | @reduce i v hv ih =>
    have sub (w : Word Source) (hw : w∈sample i) :
        l*FreeMonoid.of .reduced*w*(FreeMonoid.of .closeReduced*r)∈K := by
      have hm : wrap w∈sample (i+1) := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hw,rfl⟩)
      simpa only [wrap,mul_assoc] using hk _ hm
    obtain ⟨y,hy,d⟩ := ih _ _ sub
    refine ⟨unary y,?_,bracket _ _ ⟨l,r,hk _ (u_mem (i+1))⟩ d⟩
    simp only [unary,PosWord.val_mul,FreeMonoid.toList_mul,letter_toList,hy]
  | @full i v w hv hw ih jh =>
    have sub (x : Word Source) (hx : x∈sample i) :
        l*FreeMonoid.of .reduced*x*(FreeMonoid.of .closeReduced*r)∈K := by
      have hm : wrap x∈sample (i+1) := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩)
      simpa only [wrap,mul_assoc] using hk _ hm
    obtain ⟨y,hy,dy⟩ := ih _ _ sub
    obtain ⟨z,hz,dz⟩ := jh _ _ sub
    have hb : l*(b i).val*r∈K := hk _ (Finset.mem_insert_self _ _)
    have ho : Observed K ((letter Source.full).val*((u i).val*(u i).val)*(letter Source.closeFull).val) :=
      ⟨l,r,hb⟩
    refine ⟨binary y z,?_,.link (z:=b i) l r rfl (hk _ (u_mem (i+1))) hb ?_⟩
    · simp only [binary,PosWord.val_mul,FreeMonoid.toList_mul,letter_toList,hy,hz,List.append_assoc]
    · exact bracket .full .closeFull ho (.split ho.left.right dy dz)

theorem characteristic_B (i : ℕ) {K : Finset (Word Source)} (hf : sample i⊆K)
    (hk : (K : Set (Word Source))⊆W i) : {w | Generates sB K w}=W i := by
  have hs : SubUpTo sB (W i) 1 := by
    intro d hd hd'
    obtain rfl : d=1 := by omega
    exact (subAt_one_iff _ _).mpr (one_hole i _)
  refine Set.Subset.antisymm (EditionDec24.word_operator_sound sB Nat.zero_lt_one hs hk).2 ?_
  intro w hw
  obtain ⟨y,hy,d⟩ := complete (K:=K) (show SrcWord i w.toList from hw) 1 1
    (fun x hx => by simpa only [one_mul,mul_one] using hf hx)
  exact .inl ⟨u i,y,hf (u_mem i),FreeMonoid.toList.injective hy,d⟩

open P13.MCFG.TupleLearning P13.MCFG.TupleLearning.NativeLearner P13.MCFG.TupleLearning.Candidates

theorem characteristic_tuple_B (i : ℕ) :
    OperatorTexts.Characteristic (ordinaryCode (f:=1) (by decide) sB 2) codeLanguage (W i) (sample i) :=
  ⟨sample_subset i,fun K hf hk => (EditionDec24.word_language sB K).trans (characteristic_B i hf hk)⟩

private theorem product_mem {i : ℕ} {x y : Word Source} (hx : x∈W i) (hy : y∈W i) :
    FreeMonoid.of .full*x*y*FreeMonoid.of .closeFull ∈ W (i+1) := by
  change SrcWord (i+1) _
  simp only [FreeMonoid.toList_mul]
  exact SrcWord.full (show SrcWord i x.toList from hx) (show SrcWord i y.toList from hy)

theorem delete_B_fails (i : ℕ) : ¬ SubOne (smaller (i+2)) sB := by
  let x : PosWord Source := ⟨star (i+1),by
    intro h
    exact (fullWord_mem (i+1)).nonempty (congrArg FreeMonoid.toList h)⟩
  let y := u (i+1)
  have hx : x.val∈W (i+1) := fullWord_mem _
  have hy : y.val∈W (i+1) := sample_subset _ (u_mem _)
  let a := FreeMonoid.of Source.full
  let z := FreeMonoid.of Source.closeFull
  have eq : a*x.val*x.val*z=star (i+2) := rfl
  have marked : Source.reduced ∈ y.val.toList := by
    change Source.reduced ∈ ([Source.reduced]++(u i).val.toList++[Source.closeReduced])
    simp
  have pair (p q : Word Source) (hp : p∈W (i+1)) (hq : q∈W (i+1))
      (hn : Source.reduced∈p.toList ∨ Source.reduced∈q.toList) :
      a*p*(q*z)∈smaller (i+2) := by
    rw [←mul_assoc]
    refine ⟨product_mem hp hq,?_⟩
    change a*p*q*z≠star (i+2)
    intro he
    have hm : Source.reduced∈(a*p*q*z).toList := by
      simp only [FreeMonoid.toList_mul,List.mem_append]
      exact .inl (hn.imp_left Or.inr)
    rw [he] at hm
    exact fullWord_no_reduced _ hm
  intro hs
  have h := hs (x:=x) (y:=y) rfl ⟨a,y.val*z,pair _ _ hx hy (.inr marked),
    pair _ _ hy hy (.inl marked)⟩ a (x.val*z)
  have bad := (h.mpr (pair _ _ hy hx (.inl marked))).2
  exact bad (show a*x.val*(x.val*z)=star (i+2) by rw [←mul_assoc,eq])


private def surround (c : TwoContext Source) : TwoContext Source :=
  ⟨FreeMonoid.of .reduced*c.left,c.gap,c.right*FreeMonoid.of .closeReduced⟩

private theorem surround_iff (i : ℕ) (c : TwoContext Source) (x y : PosWord Source) :
    (surround c).fill x y∈W (i+1) ↔ c.fill x y∈W i := by
  have he : (surround c).fill x y=wrap (c.fill x y) := by
    simp only [surround,TwoContext.fill,wrap,mul_assoc]
  rw [he]
  let w := (c.fill x y).toList
  change SrcWord (i+1) _ ↔ SrcWord i w
  simp only [wrap,FreeMonoid.toList_mul]
  change SrcWord (i+1) ([.reduced]++w++[.closeReduced]) ↔ SrcWord i w
  refine ⟨?_,SrcWord.reduce⟩
  intro h
  generalize hE : [Source.reduced]++w++[Source.closeReduced]=z at h
  cases h with
  | reduce hv =>
    simp at hE
    rwa [hE]
  | full hv hw => simp at hE

theorem two_holes_fail (n : ℕ) : ¬ SubTwo (W (n+2)) sU := by
  let a := letter Source.leaf
  let l := letter Source.full
  let r := letter Source.closeFull
  let c : TwoContext Source := ⟨FreeMonoid.of .reduced,a,FreeMonoid.of .closeReduced⟩
  let d : TwoContext Source := ⟨1,(u 1*l)*a,r.val⟩
  have aux (k : ℕ) : ∃ c d : TwoContext Source,
      c.fill l (a*r)∈W (k+2) ∧ c.fill (l*a) r∈W (k+2) ∧
      d.fill l (a*r)∈W (k+2) ∧ d.fill (l*a) r∉W (k+2) := by
    induction k with
    | zero =>
      refine ⟨c,d,SrcWord.reduce (.full .leaf .leaf),SrcWord.reduce (.full .leaf .leaf),
        ?_,?_⟩
      · have hd := SrcWord.full (.reduce .leaf) (.full .leaf .leaf)
        exact hd
      intro h
      have bad := source_language.mpr (show SrcWord 2 (d.fill (l*a) r).toList from h)
      exact absurd bad (by unfold d l a r; decide)
    | succ k ih =>
      obtain ⟨p,q,h1,h2,h3,h4⟩ := ih
      exact ⟨surround p,surround q,(surround_iff _ _ _ _).mpr h1,
        (surround_iff _ _ _ _).mpr h2,(surround_iff _ _ _ _).mpr h3,
        fun h => h4 ((surround_iff _ _ _ _).mp h)⟩
  obtain ⟨p,q,h1,h2,h3,h4⟩ := aux n
  intro hs
  exact h4 ((hs (x₁:=l) (x₂:=a*r) (y₁:=l*a) (y₂:=r) rfl rfl ⟨p,h1,h2⟩ q).mp h3)


private theorem ideal (I : MinimalIdeal Bool) : I.carrier={true} := by
  apply Set.Subset.antisymm
  · apply I.least
    · exact ⟨true,rfl⟩
    · intro x y hy
      change y=true at hy
      subst y
      cases x <;> rfl
    · intro x y hx
      change x=true at hx
      subst x
      rfl
  · obtain ⟨x,hx⟩ := I.nonempty
    intro b hb
    change b=true at hb
    subst b
    exact I.mul_mem_left (x:=true) hx

private theorem leaves (w : List Source) (h : w.any (fun a => a != .leaf)=false) :
    w=List.replicate w.length .leaf := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · change w.any (fun b => b != .leaf)=false at h
      rw [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons Source.leaf) (ih h)
    all_goals cases h

theorem two_typings (I : MinimalIdeal Bool) :
    Function.Surjective sB ∧ Function.Surjective sU ∧
    FibreCondition I sB ∧ ¬ FibreCondition I sU := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b
    cases b
    · exact ⟨letter .leaf,rfl⟩
    · exact ⟨letter .full,rfl⟩
  · intro b
    cases b
    · exact ⟨letter .leaf,rfl⟩
    · exact ⟨letter .reduced,rfl⟩
  · intro e _ he x y hx hy
    rw [ideal] at he
    have heq : e=false := by cases e <;> first | rfl | exact False.elim (he rfl)
    rw [heq] at hx hy
    apply FreeMonoid.toList.injective
    rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul]
    have hx' := leaves x.val.toList hx
    have hy' := leaves y.val.toList hy
    conv_lhs => rw [hx',hy',←List.replicate_add]
    conv_rhs => rw [hy',hx',←List.replicate_add,Nat.add_comm]
  · intro hc
    have hn : false ∉ I.carrier := by rw [ideal]; simp
    have he := hc false rfl hn (letter .leaf) (letter .full) rfl rfl
    exact (by decide : ([Source.leaf,.full] : List Source)≠[.full,.leaf])
      (congrArg FreeMonoid.toList he)

end P13.Examples.Brackets
