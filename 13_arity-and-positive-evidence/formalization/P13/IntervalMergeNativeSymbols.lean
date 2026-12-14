import P13.IntervalMergeEvaluation
import P13.MCFGPureUnary
import Mathlib.Data.List.FinRange

/-! Bridge from the run scanner's raw component numbers to the
native dependent indices `Fin (fan i)`. No invalid component can
survive the exact range check. -/
namespace P13.IntervalMerge.Native
open P11.FixedTyping P13.MCFG
variable {A : Type*} {r : ℕ} {fan : Fin r→ℕ}

def encodeVar (v : Var fan) : Fin r×ℕ := (v.1,v.2.val)

def encode : Symbol A fan → Atom A (Fin r) ℕ
  | .inl a => .inl a
  | .inr v => .inr (encodeVar v)

theorem encodeVar_inj : Function.Injective (encodeVar (fan:=fan)) := by
  intro ⟨j,n⟩ ⟨k,m⟩ h
  have he : j=k := congrArg Prod.fst h
  subst k
  have hn : n=m := Fin.ext (congrArg Prod.snd h)
  subst m
  rfl

theorem encode_inj : Function.Injective (encode (A:=A) (fan:=fan)) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr b => cases h
  | inr a =>
    cases b with
    | inl b => cases h
    | inr b => exact congrArg Sum.inr (encodeVar_inj (Sum.inr.inj h))

def decode (hFan : ∀ j,0<fan j) : Atom A (Fin r) ℕ → Symbol A fan
  | .inl a => .inl a
  | .inr (j,k) => .inr ⟨j,⟨k%(fan j),Nat.mod_lt k (hFan j)⟩⟩

def valid (fan : Fin r→ℕ) : Atom A (Fin r) ℕ→Prop
  | .inl _ => True
  | .inr (j,k) => k<fan j

theorem encode_decode (hFan : ∀ j,0<fan j) (a : Atom A (Fin r) ℕ) (h : valid fan a) :
    encode (decode hFan a)=a := by
  rcases a with a|⟨j,k⟩
  · rfl
  · change .inr (j,k%fan j) = (.inr (j,k) : Atom A (Fin r) ℕ)
    rw [Nat.mod_eq_of_lt h]

theorem map_encode_decode (hFan : ∀ j,0<fan j) (xs : List (Atom A (Fin r) ℕ))
    (h : ∀ a∈xs,valid fan a) :
    (xs.map (decode hFan)).map encode=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,encode_decode hFan x (h x List.mem_cons_self)]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem select_encode (j : Fin r) (xs : List (Symbol A fan)) :
    atomIndices j (xs.map encode)=((readVars xs).filter fun v => decide (v.1=j)).map (fun v => v.2.val) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with a|⟨i,x⟩
    · exact ih
    · by_cases he : i=j
      · subst i
        simp only [encode,encodeVar,List.map_cons,atomIndices,List.filterMap_cons,selectAtom,
          decide_true,if_true,readVars,List.filter_cons,List.map_cons] at ih ⊢
        rw [ih]
      · have hne : j≠i := Ne.symm he
        simpa only [encode,encodeVar,List.map_cons,atomIndices,List.filterMap_cons,selectAtom,
          if_neg hne,readVars,List.filter_cons,decide_eq_false_iff_not.mpr he,Bool.false_eq_true,if_false] using ih

theorem ordered_encoding {d : ℕ} (u : Rule A d fan) (h : u.Ordered) (j : Fin r) :
    atomIndices j ((List.ofFn u.body).flatten.map encode)=List.range (fan j) := by
  rw [select_encode,h j,List.map_ofFn,List.ofFn_eq_map]
  exact List.map_coe_finRange _

theorem decode_ordered (hFan : ∀ j,0<fan j) {xs : List (Atom A (Fin r) ℕ)}
    (hx : ∀ a∈xs,valid fan a)
    (h : ∀ j,atomIndices j xs=List.range (fan j)) (j : Fin r) :
    ((readVars (xs.map (decode hFan))).filter fun v => decide (v.1=j)) =
      List.ofFn (fun i : Fin (fan j) => (⟨j,i⟩ : Var fan)) := by
  have hR := select_encode j (xs.map (decode hFan))
  rw [map_encode_decode hFan xs hx,h j] at hR
  have hQ (v : Var fan) (hv : v∈(readVars (xs.map (decode hFan))).filter (fun v => decide (v.1=j))) :
      v.1=j := by simpa using (List.mem_filter.mp hv).2
  have hZ (vs : List (Var fan)) (hs : ∀ v∈vs,v.1=j) :
      vs.map encodeVar=(vs.map (fun v => v.2.val)).map (fun k => (j,k)) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have he := hs v List.mem_cons_self
      change (v.1,v.2.val)::vs.map encodeVar=(j,v.2.val)::_
      exact congrArg₂ List.cons (Prod.ext he rfl) (ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)))
  apply List.map_injective_iff.mpr encodeVar_inj
  rw [hZ _ hQ,←hR,List.map_ofFn]
  simp only [Function.comp_def,encodeVar]
  rw [List.ofFn_eq_map,←List.map_coe_finRange (fan j),List.map_map]
  rfl

theorem range_implies_valid {xs : List (Atom A (Fin r) ℕ)}
    (h : ∀ j,atomIndices j xs=List.range (fan j)) : ∀ a∈xs,valid fan a := by
  intro a ha
  rcases a with a|⟨j,k⟩
  · trivial
  · have he : k∈atomIndices j xs := List.mem_filterMap.mpr ⟨.inr (j,k),ha,by simp [selectAtom]⟩
    rw [h j] at he
    exact List.mem_range.mp he

theorem allChild_filter_enumerate (fan : Fin r→ℕ) (j : Fin r) :
    (enumerate fan).filter (fun v => decide (v.1=j)) =
      List.ofFn (fun i : Fin (fan j) => (⟨j,i⟩ : Var fan)) := by
  let xs : List (Fin r) := List.finRange r
  have ha : xs.Nodup := List.nodup_finRange r
  have hj : j∈xs := List.mem_finRange j
  have e (ys : List (Fin r)) (hN : ys.Nodup) :
      ((ys.map (fun i => List.ofFn fun k : Fin (fan i) => (⟨i,k⟩ : Var fan))).flatten).filter
        (fun v => decide (v.1=j)) =
        if j∈ys then List.ofFn (fun k : Fin (fan j) => (⟨j,k⟩ : Var fan)) else [] := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      have ⟨hi,hT⟩ := List.nodup_cons.mp hN
      simp only [List.map_cons,List.flatten_cons,List.filter_append,ih hT]
      have hFilter : (List.ofFn (fun k : Fin (fan i) => (⟨i,k⟩ : Var fan))).filter
          (fun v => decide (v.1=j)) =
          if i=j then List.ofFn (fun k : Fin (fan i) => (⟨i,k⟩ : Var fan)) else [] := by
        by_cases h : i=j
        · subst i
          simp only [if_true]
          exact List.filter_eq_self.mpr (by intro v hv; obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hv; simp)
        · simp only [if_neg h]
          exact List.filter_eq_nil_iff.mpr (by intro v hv; obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hv; simp [h])
      rw [hFilter]
      by_cases he : i=j
      · subst i
        simp [hi]
      · simp [he,Ne.symm he]
  have hh := e xs ha
  rw [if_pos hj] at hh
  unfold enumerate
  rw [List.ofFn_eq_map]
  exact hh

theorem ordered_linear {xs : List (Var fan)}
    (h : ∀ j : Fin r,xs.filter (fun v => decide (v.1=j)) =
      List.ofFn (fun k : Fin (fan j) => (⟨j,k⟩ : Var fan))) :
    xs.Perm (enumerate fan) := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  rw [←List.count_filter (p:=fun v : Var fan => decide (v.1=a.1)) (l:=xs) (by simp),
    ←List.count_filter (p:=fun v : Var fan => decide (v.1=a.1)) (l:=enumerate fan) (by simp),
    h a.1,allChild_filter_enumerate]

end P13.IntervalMerge.Native
