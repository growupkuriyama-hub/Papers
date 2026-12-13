import P13.PowerTransfer
import P13.SelectedMove

/-! The current left-to-right collecting scan of Paper 13, Theorem 3.5. -/
namespace P13.Collect

set_option maxRecDepth 4096

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

structure Entry (A : Type*) where
  cut : LoopCut A
  extra : ℕ

def Entry.key (e : Entry A) : Word A := e.cut.z 1
def Entry.render (e : Entry A) : Word A := e.cut.z (e.extra+1)
def Entry.next (e : Entry A) : Entry A := ⟨e.cut,e.extra+1⟩

def render (es : List (Entry A)) : Word A := (es.map Entry.render).prod

@[simp] theorem render_nil : render ([] : List (Entry A)) = 1 := rfl

@[simp] theorem render_cons (e : Entry A) (es : List (Entry A)) :
    render (e::es) = e.render * render es := rfl

theorem render_append (p q : List (Entry A)) :
    render (p++q) = render p * render q := by
  simp [render, List.prod_append]

def bump [DecidableEq A] (w : Word A) :
    List (Entry A) → Option (List (Entry A) × Word A)
  | [] => none
  | e::tail =>
    if w.toList = e.key.toList then
      some (e.next::tail, e.cut.z 0)
    else
      (bump w tail).map fun (es,r) => (e::es,r)

theorem bump_some [DecidableEq A] {w : Word A} {es out : List (Entry A)}
    {r : Word A} (h : bump w es = some (out,r)) :
    ∃ p e q, es = p++e::q ∧ w = e.key ∧ out=p++e.next::q ∧ r=e.cut.z 0 := by
  induction es generalizing out r with
  | nil => simp [bump] at h
  | cons e tl ih =>
    by_cases hx : w.toList = e.key.toList
    · simp only [bump, if_pos hx, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[],e,tl,rfl,FreeMonoid.toList.injective hx,h.1.symm,h.2.symm⟩
    · simp only [bump, if_neg hx] at h
      cases ht : bump w tl with
      | none => simp [ht] at h
      | some z =>
        obtain ⟨zs,rz⟩ := z
        rw [ht] at h
        change some (e::zs,rz) = some (out,r) at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨p,f,q,hq,hf,ho,hr⟩ := ih ht
        exact ⟨e::p,f,q,by simp only [hq,List.cons_append],hf,
          by rw [←h.1,ho,List.cons_append],h.2.symm.trans hr⟩

theorem bump_none [DecidableEq A] {w : Word A} {es : List (Entry A)}
    (h : bump w es = none) : w ∉ es.map Entry.key := by
  induction es with
  | nil => simp
  | cons e tl ih =>
    by_cases hx : w.toList = e.key.toList
    · simp [bump,hx] at h
    · simp [bump,hx] at h
      have he : w ≠ e.key := fun hr => hx (congrArg FreeMonoid.toList hr)
      simp [he,ih h]

private def headBlock (c : ℕ) (rest : Word A) : Word A :=
  FreeMonoid.ofList (rest.toList.take c)

private def tailBlock (c : ℕ) (rest : Word A) : Word A :=
  FreeMonoid.ofList (rest.toList.drop c)

def step [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (es : List (Entry A)) (rest : Word A) :
    Option (List (Entry A) × Word A) :=
  let key := headBlock (blockLength A S) rest
  let tail := tailBlock (blockLength A S) rest
  if rest.length < blockLength A S then none else
    match bump key es with
    | some (out,r) => some (out,r*tail)
    | none => (selectCut s key.toList).map fun cut => (es++[⟨cut,0⟩],tail)

def scanCore (next : List (Entry A) → Word A → Option (List (Entry A) × Word A)) :
    ℕ → List (Entry A) → Word A → List (Entry A) × Word A
  | 0, es, rest => (es,rest)
  | k+1, es, rest =>
    match next es rest with
    | none => (es,rest)
    | some (out,tail) => scanCore next k out tail

def scan [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) := scanCore (step s)

def normalize [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (w : Word A) : Word A :=
  let (es,tail) := scan s w.length [] w
  render es * tail

private theorem head_tail (c : ℕ) (w : Word A) :
    headBlock c w * tailBlock c w = w := by
  apply FreeMonoid.toList.injective
  simpa only [headBlock, tailBlock, FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using
    List.take_append_drop c w.toList

private theorem head_length {c : ℕ} {w : Word A}
    (h : c ≤ w.length) : (headBlock c w).length = c := by
  change (w.toList.take c).length = c
  exact List.length_take_of_le h

private theorem tail_length (c : ℕ) (w : Word A) :
    (tailBlock c w).length = w.length - c := by
  change (w.toList.drop c).length = w.toList.length - c
  exact List.length_drop

private theorem z_zero_lt_one (D : LoopCut A) : (D.z 0).length < (D.z 1).length := by
  have ha : 0 < D.anchor.val.length := Nat.pos_of_ne_zero
    (fun h => D.anchor.property (FreeMonoid.length_eq_zero.mp h))
  simp only [LoopCut.z, LoopCut.u, pow_one, pow_zero, mul_one, FreeMonoid.length_mul]
  omega

theorem step_exists [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (es : List (Entry A)) {rest : Word A}
    (hl : blockLength A S ≤ rest.length) :
    ∃ p, step s es rest = some p := by
  unfold step
  rw [if_neg (Nat.not_lt.mpr hl)]
  cases hb : bump (headBlock (blockLength A S) rest) es with
  | none =>
    have hkey : 3+Fintype.card A*Fintype.card S^2 ≤ (headBlock (blockLength A S) rest).toList.length :=
      (head_length hl).ge
    obtain ⟨D,hD⟩ := selectCut_exists s _ hkey
    rw [hD]
    exact ⟨_,rfl⟩
  | some p =>
    obtain ⟨out,r⟩ := p
    exact ⟨(out,r * tailBlock (blockLength A S) rest),rfl⟩

theorem step_tail_lt [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) {es es' : List (Entry A)} {rest rest' : Word A}
    (h : step s es rest = some (es',rest')) : rest'.length < rest.length := by
  by_cases hs : rest.length < blockLength A S
  · simp [step,hs] at h
  unfold step at h
  simp only [if_neg hs] at h
  have hb : 0 < blockLength A S := by unfold blockLength; omega
  cases ht : bump (headBlock (blockLength A S) rest) es with
  | none =>
    rw [ht] at h
    cases hk : selectCut s (headBlock (blockLength A S) rest).toList with
    | none => simp [hk] at h
    | some D =>
      rw [hk] at h
      change some (es++[⟨D,0⟩],tailBlock (blockLength A S) rest) = some (es',rest') at h
      have he : tailBlock (blockLength A S) rest = rest' := congrArg Prod.snd (Option.some.inj h)
      rw [←he,tail_length]
      omega
  | some p =>
    obtain ⟨out,r⟩ := p
    rw [ht] at h
    have he : r * tailBlock (blockLength A S) rest = rest' := congrArg Prod.snd (Option.some.inj h)
    obtain ⟨p,e,q,_,hk,_,hr⟩ := bump_some ht
    have hc : r.length < blockLength A S := by
      rw [hr, ← head_length (Nat.le_of_not_gt hs), hk]
      exact z_zero_lt_one e.cut
    rw [←he,FreeMonoid.length_mul,tail_length]
    omega

/-- All the conclusions preserved by each individual scan step. -/
structure Preserves [BEq A] (s : PosWord A →ₙ* S) (x y : Word A) : Prop where
  length_eq : x.length = y.length
  counts_eq : ∀ a, x.toList.count a = y.toList.count a
  type_eq : extendTyping s x = extendTyping s y
  dist : ∀ L, SubTwo L s → WordDist L x y

namespace Preserves
variable [BEq A] {s : PosWord A →ₙ* S} {x y z : Word A}

theorem refl (s : PosWord A →ₙ* S) (x : Word A) : Preserves s x x :=
  ⟨rfl,fun _ => rfl,rfl,fun _ _ => WordDist.refl _⟩

theorem trans (h : Preserves s x y) (h' : Preserves s y z) : Preserves s x z :=
  ⟨h.length_eq.trans h'.length_eq,fun a => (h.counts_eq a).trans (h'.counts_eq a),
    h.type_eq.trans h'.type_eq,fun L hL => (h.dist L hL).trans (h'.dist L hL)⟩

theorem wrap (h : Preserves s x y) (p q : Word A) : Preserves s (p*x*q) (p*y*q) := by
  refine ⟨?_,fun a => ?_,?_,fun L hL => ((h.dist L hL).append_left p).append_right q⟩
  · simp only [FreeMonoid.length_mul,h.length_eq]
  · simp only [FreeMonoid.toList_mul,List.count_append,h.counts_eq]
  · simp only [map_mul,h.type_eq]

end Preserves

def Invariant (s : PosWord A →ₙ* S) (c : ℕ) (es : List (Entry A)) : Prop :=
  (es.map Entry.key).Nodup ∧ ∀ e ∈ es, e.key.length=c ∧ e.cut.Agrees s

theorem step_correct [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) {es es' : List (Entry A)} {rest rest' : Word A}
    (hI : Invariant s (blockLength A S) es) (h : step s es rest = some (es',rest')) :
    Invariant s (blockLength A S) es' ∧ Preserves s (render es*rest) (render es'*rest') := by
  by_cases hs : rest.length < blockLength A S
  · simp [step,hs] at h
  unfold step at h
  simp only [if_neg hs] at h
  let c := blockLength A S
  let key := headBlock c rest
  let tail := tailBlock c rest
  have hsplit : key * tail = rest := head_tail c rest
  have hlen : key.length = c := head_length (Nat.le_of_not_gt hs)
  change (match bump key es with
    | some (out,r) => some (out,r*tail)
    | none => (selectCut s key.toList).map fun cut => (es++[⟨cut,0⟩],tail)) =
    some (es',rest') at h
  cases hb : bump key es with
  | none =>
    rw [hb] at h
    cases hk : selectCut s key.toList with
    | none => simp [hk] at h
    | some D =>
      rw [hk] at h
      change some (es++[⟨D,0⟩],tail) = some (es',rest') at h
      have he := Option.some.inj h
      have he1 : es++[⟨D,0⟩] = es' := congrArg Prod.fst he
      have he2 : tail = rest' := congrArg Prod.snd he
      rw [←he1,←he2]
      obtain ⟨_,hkey,hagree⟩ := selectCut_sound s hk
      rw [FreeMonoid.ofList_toList] at hkey
      refine ⟨⟨?_,?_⟩,?_⟩
      · change ((es++[Entry.mk D 0]).map Entry.key).Nodup
        rw [List.map_append]
        change (es.map Entry.key++[D.z 1]).Nodup
        rw [hkey]
        exact List.nodup_append.mpr ⟨hI.1, List.nodup_singleton _,
          by
            intro u hu hv
            have hkeyEq : u = key := List.mem_singleton.mp hv
            exact bump_none hb (hkeyEq ▸ hu)⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hI.2 e he
        · rw [List.mem_singleton.mp he]
          exact ⟨by change (D.z 1).length=c; rw [hkey,hlen],hagree⟩
      · have hw : render (es++[⟨D,0⟩])*tail = render es*rest := by
          simp only [render_append,render_cons,render_nil,mul_one,Entry.render,zero_add,
            hkey,mul_assoc,hsplit]
        rw [hw]
        exact .refl _ _
  | some ep =>
    obtain ⟨out,r⟩ := ep
    rw [hb] at h
    change some (out,r*tail) = some (es',rest') at h
    have he := Option.some.inj h
    cases he
    obtain ⟨p,e,q,rfl,hk,rfl,rfl⟩ := bump_some hb
    have hmem : e ∈ p++e::q := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
    have hE := (hI.2 e hmem).2
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa only [List.map_append,List.map_cons,Entry.next,Entry.key] using hI.1
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hI.2 _ (List.mem_append.mpr (Or.inl hf))
      · rcases List.mem_cons.mp hf with hf | hf
        · subst f
          simpa only [Entry.key,Entry.next] using hI.2 e hmem
        · exact hI.2 _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hf)))
    · have left : render (p++e::q)*rest =
          render p*(e.cut.z (e.extra+1)*render q*e.cut.z 1)*tail := by
        rw [←hsplit]
        simp only [render_append,render_cons,Entry.render,hk,Entry.key,mul_assoc]
      have right : render (p++e.next::q)*(e.cut.z 0*tail) =
          render p*(e.cut.z (e.extra+2)*render q*e.cut.z 0)*tail := by
        simp only [render_append,render_cons,Entry.render,Entry.next,mul_assoc]
      rw [left,right]
      exact (Preserves.mk
        (e.cut.transfer_power_length e.extra (render q))
        (e.cut.transfer_power_counts e.extra (render q))
        (e.cut.transfer_power_type s hE e.extra (render q))
        (fun _ hL => e.cut.transfer_power s hE e.extra (render q) hL)).wrap (render p) tail

private theorem core_correct [BEq A] (s : PosWord A →ₙ* S) (c : ℕ) (hc : 0<c)
    (next : List (Entry A) → Word A → Option (List (Entry A) × Word A))
    (stop : ∀ {es w}, next es w=none → w.length<c)
    (dec : ∀ {es w es' w'}, next es w=some (es',w') → w'.length<w.length)
    (good : ∀ {es w es' w'}, Invariant s c es → next es w=some (es',w') →
      Invariant s c es' ∧ Preserves s (render es*w) (render es'*w'))
    (fuel : ℕ) (es : List (Entry A)) (w : Word A)
    (hw : w.length≤fuel) (hI : Invariant s c es) :
    let out := scanCore next fuel es w
    out.2.length < c ∧ Invariant s c out.1 ∧
      Preserves s (render es*w) (render out.1*out.2) := by
  induction fuel generalizing es w with
  | zero =>
    exact ⟨by change w.length<c; omega,hI,.refl _ _⟩
  | succ fuel ih =>
    simp only [scanCore]
    cases hstep : next es w with
    | none => exact ⟨stop hstep,hI,.refl _ _⟩
    | some o =>
      obtain ⟨es',w'⟩ := o
      obtain ⟨hI',hP⟩ := good hI hstep
      have hw' : w'.length ≤ fuel := by have := dec hstep; omega
      obtain ⟨hShort,hJ,hQ⟩ := ih es' w' hw' hI'
      exact ⟨hShort,hJ,hP.trans hQ⟩

theorem scan_correct [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (fuel : ℕ) (es : List (Entry A)) (w : Word A)
    (hw : w.length≤fuel) (hI : Invariant s (blockLength A S) es) :
    let out := scan s fuel es w
    out.2.length < blockLength A S ∧ Invariant s (blockLength A S) out.1 ∧
      Preserves s (render es*w) (render out.1*out.2) := by
  have hc : 0 < blockLength A S := by unfold blockLength; omega
  have stop {ps x} (h : step s ps x=none) : x.length < blockLength A S := by
    by_contra! hh
    obtain ⟨p,hp⟩ := step_exists s ps hh
    rw [h] at hp
    cases hp
  exact core_correct s _ hc (step s) (fun h => stop h)
    (fun h => step_tail_lt s h) (fun hi h => step_correct s hi h) fuel es w hw hI

theorem normalize_sound [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (w : Word A) : Preserves s w (normalize s w) := by
  have hin : Invariant s (blockLength A S) [] := ⟨List.nodup_nil, by simp⟩
  simpa only [normalize,render_nil,one_mul] using
    (scan_correct s w.length [] w (Nat.le_refl _) hin).2.2

end P13.Collect
