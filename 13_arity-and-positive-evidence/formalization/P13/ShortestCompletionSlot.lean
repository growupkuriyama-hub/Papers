import P13.OneHoleSlotBound
import P13.CompletionSlotNFA

/-! Both local notions of minimality follow from a shortest
realization of the full pattern. The slot is one specific
occurrence and does not need to be uniquely parseable. -/
namespace P13.Completion
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OneHole

variable {A T N : Type*} [Semigroup T] {G : BinaryCFG N A}

theorem Realizes.concat {t : PosWord A →ₙ* T} {p q : List (Atom A T)} {u v : Word A}
    (h : Realizes t p u) (h' : Realizes t q v) : Realizes t (p++q) (u*v) := by
  induction h with
  | nil => simpa using h'
  | letter a h ih => simpa only [List.cons_append,mul_assoc] using Realizes.letter a ih
  | slot B w hx h ih => simpa only [List.cons_append,mul_assoc] using Realizes.slot B w hx ih

theorem Realizes.split {t : PosWord A →ₙ* T} {p q : List (Atom A T)} {w : Word A}
    (h : Realizes t (p++q) w) :
    ∃ u v, w=u*v ∧ Realizes t p u ∧ Realizes t q v := by
  induction p generalizing w with
  | nil => exact ⟨1,w,(one_mul w).symm,.nil,h⟩
  | cons a p ih =>
    cases h with
    | letter a h =>
      obtain ⟨u,v,hu,hp,hq⟩ := ih h
      exact ⟨FreeMonoid.of a*u,v,by rw [hu,mul_assoc],.letter a hp,hq⟩
    | slot B z hz h =>
      obtain ⟨u,v,hu,hp,hq⟩ := ih h
      exact ⟨z.val*u,v,by rw [hu,mul_assoc],.slot B z hz hp,hq⟩

theorem pass_iff_type_mem (t : PosWord A →ₙ* T) (P : Set T) (w : Word A) :
    passes t P w ↔ extendTyping t w ∈ (fun z : T => (z : WithOne T)) '' P := by
  constructor
  · rintro ⟨v,rfl,hv⟩
    exact ⟨t v,hv,(extendTyping_pos t v).symm⟩
  · intro h
    have hne : w≠1 := by
      rintro rfl
      rw [map_one] at h
      obtain ⟨x,_,hx⟩ := h
      exact WithOne.coe_ne_one hx
    let v : PosWord A := ⟨w,hne⟩
    have hv : extendTyping t w=(t v : WithOne T) := extendTyping_pos t v
    rw [hv] at h
    obtain ⟨x,hx,he⟩ := h
    exact ⟨v,rfl,WithOne.coe_inj.mp he ▸ hx⟩

theorem realize_slot_replacement {t : PosWord A →ₙ* T} {front tail : List (Atom A T)}
    {pre post w : Word A} {test : Set T}
    (hF : Realizes t front pre) (hT : Realizes t tail post) (hW : passes t test w) :
    Realizes t (front++Atom.slot test::tail) (pre*w*post) := by
  obtain ⟨v,rfl,hv⟩ := hW
  simpa only [mul_assoc] using hF.concat (Realizes.slot test v hv hT)

theorem slot_factor_eq {X : N} (p : Parse G X) {pre w post : Word A}
    (hWord : FreeMonoid.ofList p.yield=pre*w*post) :
    FreeMonoid.ofList (ParseChange.unchanged p pre.length (pre.length+w.length)).factor=w := by
  apply FreeMonoid.toList.injective
  have h := congrArg FreeMonoid.toList hWord
  simp only [FreeMonoid.toList_ofList,FreeMonoid.toList_mul] at h
  change (ParseChange.unchanged p pre.length (pre.length+w.length)).factor=w.toList
  rw [ParseChange.unchanged_factor,Nat.add_sub_cancel_left,h]
  change LocalPeriod.slice (pre.toList++w.toList++post.toList) pre.toList.length w.toList.length=_
  rw [List.append_assoc,LocalPeriod.slice,List.drop_left,List.take_left]

/-- Word and graft minima for one fixed slot of the original and
actual successful binary derivation. -/
theorem shortest_completion_slot {X : N} (p : Parse G X) (hX : X∈G.initial)
    {τ : ℕ} (short : ShortChoice G τ) (t : PosWord A →ₙ* T) {front tail : List (Atom A T)}
    {pre w post : Word A} {test : Set T}
    (hWord : FreeMonoid.ofList p.yield=pre*w*post)
    (hF : Realizes t front pre) (hT : Realizes t tail post) (hW : passes t test w)
    (hMin : ∀ q∈G.lang, Realizes t (front++Atom.slot test::tail) q → p.yield.length≤q.length) :
    let l := pre.length
    let r := pre.length+w.length
    r≤p.yield.length ∧
    extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
      ∈ (fun z : T => (z : WithOne T)) '' test ∧
    (∀ d : ParseChange p l r,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' test →
      r-l≤d.factor.length) ∧ SlotMinimum t G.lang w := by
  let l := pre.length
  let r := pre.length+w.length
  have hL := congrArg FreeMonoid.length hWord
  simp only [FreeMonoid.length_mul] at hL
  have hFit : r≤p.yield.length := by
    change p.yield.length=r+post.length at hL
    omega
  have hFactor := slot_factor_eq p hWord
  refine ⟨hFit,by rw [hFactor]; exact (pass_iff_type_mem t test w).mp hW,?_,?_⟩
  · intro d hd
    let w' := FreeMonoid.ofList d.factor
    have hPass : passes t test w' := (pass_iff_type_mem t test w').mpr hd
    have hShare := d.factor_mem_shared (by exact Nat.le_add_right _ _) hX short
    have hh := congrArg FreeMonoid.toList hWord
    simp only [FreeMonoid.toList_ofList,FreeMonoid.toList_mul] at hh
    have hPre : p.yield.take l=pre.toList := by
      rw [hh,List.append_assoc]
      exact List.take_left
    have hPost : p.yield.drop r=post.toList := by
      rw [hh]
      change (pre.toList++w.toList++post.toList).drop (pre.toList.length+w.toList.length)=_
      rw [←List.length_append,List.drop_left]
    rw [hPre,hPost,FreeMonoid.ofList_toList,FreeMonoid.ofList_toList] at hShare
    have hLength := hMin _ hShare (realize_slot_replacement hF hT hPass)
    simp only [FreeMonoid.length_mul] at hLength
    change r-l≤w'.length
    change p.yield.length≤l+w'.length+post.length at hLength
    change p.yield.length=l+w.length+post.length at hL
    omega
  · intro v hd ht
    have hLang : pre*v*post∈G.lang := (hd pre post).mp (hWord ▸ p.mem_lang hX)
    have hLength := hMin _ hLang (realize_slot_replacement hF hT (passes_of_same_type t ht.symm hW))
    simp only [FreeMonoid.length_mul] at hLength
    change p.yield.length≤l+v.length+post.length at hLength
    change p.yield.length=l+w.length+post.length at hL
    omega

end P13.Completion
