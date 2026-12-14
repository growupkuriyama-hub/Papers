import P13.MeteredCompiledRawRoster

/-! Finite hypothesis labels carry words. Do not count their equality as
one operation: compare sort ids and letters separately. Rule equality
also exposes the finite variable coordinates and each row cell. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork
open P13.MCFG.QueryChart
variable {A : Type*} [DecidableEq A] {f : ℕ}

local instance taggedWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

variable (B : Finset (Word A))

def labelKey : Label B f→Option (ℕ×List (List A))
  | .inl _ => none
  | .inr ⟨i,x⟩ => some (i.val,List.ofFn (fun j => (x.val j).val.toList))

theorem labelKey_inj : Function.Injective (labelKey B (f:=f)) := by
  intro a b h
  cases a with
  | inl i =>
    cases i
    cases b with
    | inl j => cases j; rfl
    | inr j => contradiction
  | inr a =>
    cases b with
    | inl j => contradiction
    | inr b =>
      obtain ⟨i,x⟩ := a
      obtain ⟨j,y⟩ := b
      have he := Option.some.inj h
      have hi : i=j := Fin.ext (congrArg Prod.fst he)
      subst j
      have hh : List.ofFn (fun k => (x.val k).val.toList)=List.ofFn (fun k => (y.val k).val.toList) :=
        congrArg Prod.snd he
      have hxy : x=y := Subtype.ext (funext fun k => Subtype.ext
        (FreeMonoid.toList.injective (congrFun (List.ofFn_inj.mp hh) k)))
      subst y
      rfl

def compareLabelKey : Option (ℕ×List (List A))→Option (ℕ×List (List A))→Work Bool
  | none,none => .ret true
  | some (i,x),some (j,y) => both (eqAtom i j) (eqList eqWord x y)
  | _,_ => .ret false

theorem compareLabelKey_exact (x y : Option (ℕ×List (List A))) :
    (compareLabelKey x y).value=true ↔ x=y := by
  cases x <;> cases y <;> simp [compareLabelKey,Work.ret,both,eqAtom,eqList_exact _ eqWord_spec,Prod.ext_iff]

def labelDebit (a : Label B f) : ℕ :=
  1+fan B a*(fan B a+3)

def compareLabel (a b : Label B f) : Work Bool :=
  let q := compareLabelKey (labelKey B a) (labelKey B b)
  ⟨q.value,q.steps+labelDebit B a+labelDebit B b⟩

theorem compareLabel_exact (a b : Label B f) : (compareLabel B a b).value=true ↔ a=b :=
  (compareLabelKey_exact _ _).trans (labelKey_inj B).eq_iff

def labelBudget (f L : ℕ) := 3+f*(L+2)+2*(1+f*(f+3))

theorem compareLabel_steps (a b : Label B f) (hf : 0<f) (L : ℕ)
    (hL : ∀ w∈B,w.length≤L) :
    (compareLabel B a b).steps≤labelBudget f L := by
  have hD (a : Label B f) : labelDebit B a≤1+f*(f+3) := by
    have hh := fan_le B hf a
    exact Nat.add_le_add_left (Nat.mul_le_mul hh (Nat.add_le_add_right hh 3)) 1
  have hQ : (compareLabelKey (labelKey B a) (labelKey B b)).steps≤3+f*(L+2) := by
    cases a with
    | inl z => cases b <;> change 1≤_ <;> omega
    | inr u =>
      cases b with
      | inl _ => change 1≤_; omega
      | inr v =>
        let xs := List.ofFn (fun i => (u.2.val i).val.toList)
        let ys := List.ofFn (fun i => (v.2.val i).val.toList)
        have hx (a : List A) (h : a∈xs) : a.length≤L := by
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
          exact hL _ ((P13.MCFG.TupleLearning.Candidates.tuple_exact B _).mp u.2.property i)
        have ht := eqList_steps eqWord (xs:=xs) (ys:=ys) (L+1) (fun a ha b _ =>
          (eqWord_steps a b).trans (Nat.add_le_add_right (hx a ha) 1))
        have hn : xs.length≤f := by rw [List.length_ofFn]; exact u.1.isLt
        have hP := Nat.mul_le_mul_right (L+2) hn
        change _≤1+xs.length*(L+2) at ht
        change 1+(eqList eqWord xs ys).steps+1≤_
        omega
  change (compareLabelKey (labelKey B a) (labelKey B b)).steps+labelDebit B a+labelDebit B b≤_
  unfold labelBudget
  have ha := hD a
  have hb := hD b
  omega

abbrev Atom (A : Type*) := A ⊕ (ℕ×ℕ)

def atomKey {r : ℕ} {fan : Fin r→ℕ} : Symbol A fan→Atom A
  | .inl a => .inl a
  | .inr ⟨i,j⟩ => .inr (i.val,j.val)

omit [DecidableEq A] in
theorem atomKey_inj {r : ℕ} {fan : Fin r→ℕ} : Function.Injective (atomKey (A:=A) (fan:=fan)) := by
  intro x y h
  cases x with
  | inl a => cases y <;> simp_all [atomKey]
  | inr p =>
    cases y with
    | inl a => contradiction
    | inr q =>
      obtain ⟨i,j⟩ := p
      obtain ⟨k,l⟩ := q
      have he := Sum.inr.inj h
      have hik : i=k := Fin.ext (congrArg Prod.fst he)
      subst k
      have hjl : j=l := Fin.ext (congrArg Prod.snd he)
      subst l
      rfl

def shapeKey (t : TaggedRule B f) :
    ℕ×List (Label B f)×List (List (Atom A)) :=
  (t.2.rank,List.ofFn t.2.child,List.ofFn (fun i => (t.2.template.body i).map atomKey))

theorem tagged_key_inj : Function.Injective (fun t : TaggedRule B f => (t.1,shapeKey B t)) := by
  intro ⟨X,⟨r,x,p⟩⟩ ⟨Y,⟨s,y,q⟩⟩ he
  have hXY := congrArg Prod.fst he
  change X=Y at hXY
  subst Y
  have h := congrArg Prod.snd he
  change (r,List.ofFn x,List.ofFn (fun i => (p.body i).map atomKey))=
    (s,List.ofFn y,List.ofFn (fun i => (q.body i).map atomKey)) at h
  have hs := congrArg Prod.fst h
  change r=s at hs
  subst s
  have hCh := congrArg (fun a => a.2.1) h
  change List.ofFn x=List.ofFn y at hCh
  have hy := List.ofFn_inj.mp hCh
  subst y
  have hBo := congrArg (fun a => a.2.2) h
  have hB : p.body=q.body := funext (fun i =>
    (List.map_injective_iff.mpr atomKey_inj) (congrFun (List.ofFn_inj.mp hBo) i))
  cases p
  cases q
  cases hB
  rfl

def compareTagged (a b : TaggedRule B f) : Work Bool :=
  let ka := shapeKey B a
  let kb := shapeKey B b
  let head := compareLabel B a.1 b.1
  let rank := eqAtom ka.1 kb.1
  let children := eqList (compareLabel B) ka.2.1 kb.2.1
  let rows := eqList (eqList eqAtom) ka.2.2 kb.2.2
  let out := both head (both rank (both children rows))
  ⟨out.value,out.steps+(ka.1+kb.1)+(ka.2.2.map List.length).sum+(kb.2.2.map List.length).sum+4⟩

theorem compareTagged_exact (a b : TaggedRule B f) :
    (compareTagged B a b).value=true ↔ a=b := by
  rw [←(tagged_key_inj B).eq_iff]
  simp only [compareTagged,both,Bool.and_eq_true,compareLabel_exact,eqAtom,decide_eq_true_eq,
    eqList_exact _ (compareLabel_exact B),
    eqList_exact _ (eqList_exact (T:=Atom A) eqAtom (fun _ _ => Iff.of_eq decide_eq_true_eq)),Prod.ext_iff]

def symbolCount (t : TaggedRule B f) : ℕ :=
  (List.ofFn t.2.template.body).flatten.length

theorem shapeKey_lengths (t : TaggedRule B f) :
    (shapeKey B t).2.1.length=t.2.rank ∧
      (shapeKey B t).2.2.length=fan B t.1 ∧
      ((shapeKey B t).2.2.map List.length).sum=symbolCount B t := by
  unfold shapeKey symbolCount
  simp only [List.length_ofFn,List.length_flatten,List.map_ofFn,Function.comp_def,List.length_map,
    and_self]

omit [DecidableEq A] in
private theorem row_of_total {T : Type*} (ss : List (List T)) (x : List T) (h : x∈ss) :
    x.length≤(ss.map List.length).sum := by
  induction ss with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.mem_cons,List.map_cons,List.sum_cons] at *
    rcases h with rfl|h
    · exact Nat.le_add_right ..
    · exact (ih h).trans (Nat.le_add_left ..)

def taggedBudget (f L R G : ℕ) :=
  labelBudget f L+10+R*(labelBudget f L+1)+f*(2+2*G)+2*R+2*G

theorem compareTagged_steps (a b : TaggedRule B f) (hf : 0<f) (L R G : ℕ)
    (hL : ∀ w∈B,w.length≤L) (ha : a.2.rank≤R) (hb : b.2.rank≤R)
    (hA : symbolCount B a≤G) (hB : symbolCount B b≤G) :
    (compareTagged B a b).steps≤taggedBudget f L R G := by
  let ka := shapeKey B a
  let kb := shapeKey B b
  obtain ⟨hal,haw,has⟩ := shapeKey_lengths B a
  obtain ⟨_,_,hbs⟩ := shapeKey_lengths B b
  have hHead := compareLabel_steps B a.1 b.1 hf L hL
  have hCh := eqList_steps (compareLabel B) (xs:=ka.2.1) (ys:=kb.2.1) (labelBudget f L)
    (fun x _ y _ => compareLabel_steps B x y hf L hL)
  have hChildren : (eqList (compareLabel B) ka.2.1 kb.2.1).steps≤1+R*(labelBudget f L+1) :=
    hCh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hal.trans_le ha)) 1)
  have hRows := eqList_steps (eqList eqAtom) (xs:=ka.2.2) (ys:=kb.2.2) (1+2*G) (by
    intro x hx y _
    have h := eqList_steps (T:=Atom A) eqAtom (xs:=x) (ys:=y) 1 (fun _ _ _ _ => le_rfl)
    have hX : x.length≤G := (row_of_total _ _ hx).trans (has.trans_le hA)
    exact h.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hX) 1).trans_eq (by ring)))
  have hF : ka.2.2.length≤f := haw.trans_le (fan_le B hf a.1)
  have hRows' : (eqList (eqList eqAtom) ka.2.2 kb.2.2).steps≤1+f*(2+2*G) := by
    calc
      _ ≤ 1+f*(1+2*G+1) := hRows.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hF) 1)
      _ = _ := by ring
  unfold compareTagged both eqAtom taggedBudget
  change (compareLabel B a.1 b.1).steps+
    (1+((eqList (compareLabel B) ka.2.1 kb.2.1).steps+
     (eqList (eqList eqAtom) ka.2.2 kb.2.2).steps+1)+1)+1+
    (a.2.rank+b.2.rank)+((ka.2.2.map List.length).sum)+((kb.2.2.map List.length).sum)+4≤_
  change ((ka.2.2.map List.length).sum)=_ at has
  change ((kb.2.2.map List.length).sum)=_ at hbs
  rw [has,hbs]
  omega

end P13.MCFG.TupleLearning.NativeLearner.Metered
