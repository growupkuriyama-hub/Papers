import P11.MinimumAnchorWords
import P11.CFGLiteralShortest

/-! A frontier is computed on the actual expanded-literal derivation.
Only long subtrees at the selected depth are editable; the other
parts are frozen, including branches that end above that depth. -/

namespace P11.FixedTyping.MinimumAnchorWords

open FreeMonoid
open AlignedBlocks (liftedIdeal)

inductive Fragment (A : Type*)
  | fixed (old : List A)
  | choice (part : Part A)

variable {A : Type*}

def Fragment.old : Fragment A → List A
  | .fixed w => w
  | .choice p => p.old

def Fragment.accepts : Fragment A → List A → Prop
  | .fixed w, x => x=w
  | .choice p, x => Permits p x

def Fragment.editable : Fragment A → Nat
  | .fixed _ => 0
  | .choice _ => 1

def Fragment.valid {S : Type*} [Semigroup S] (K : MinimalIdeal S)
    (s : FreeMonoid A →* WithOne S) : Fragment A → Prop
  | .fixed _ => True
  | .choice p => liftedIdeal K (s (ofList p.old)) ∧ p.short.length<p.old.length

def attach (p : Part A) (fixed : List A) : Part A := ⟨p.old++fixed,p.short++fixed⟩

def normalize : List (Fragment A) → List A × List (Part A)
  | [] => ([],[])
  | .fixed w::xs => let t := normalize xs; (w++t.1,t.2)
  | .choice p::xs => let t := normalize xs; ([],attach p t.1::t.2)

theorem norm_count (xs : List (Fragment A)) :
    (normalize xs).2.length=(xs.map Fragment.editable).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [normalize,Fragment.editable,ih,Nat.add_comm]

theorem norm_old (xs : List (Fragment A)) :
    (xs.map Fragment.old).flatten=(normalize xs).1++((normalize xs).2.map Part.old).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [normalize,Fragment.old,attach,ih,List.append_assoc]

theorem norm_valid {S : Type*} [Semigroup S] (K : MinimalIdeal S)
    (s : FreeMonoid A →* WithOne S) (xs : List (Fragment A))
    (h : ∀ x ∈ xs, x.valid K s) :
    ∀ p ∈ (normalize xs).2, liftedIdeal K (s (ofList p.old)) ∧ p.short.length<p.old.length := by
  induction xs with
  | nil => simp [normalize]
  | cons x xs ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hh := h x (by simp)
    cases x with
    | fixed w => exact ht
    | choice p =>
      intro q hq
      change q ∈ attach p (normalize xs).1 :: (normalize xs).2 at hq
      obtain rfl | he := List.mem_cons.mp hq
      · exact ⟨by
          change liftedIdeal K (s (ofList (p.old++(normalize xs).1)))
          rw [ofList_append,map_mul]
          exact (AlignedBlocks.liftedIdeal_mul K).mul_right hh.1,
          by simpa [attach] using hh.2⟩
      · exact ht q he

theorem norm_realize (xs : List (Fragment A)) (ys : List (List A))
    (h : List.Forall₂ Permits (normalize xs).2 ys) :
    ∃ ws : List (List A), List.Forall₂ Fragment.accepts xs ws ∧
      ws.flatten=(normalize xs).1++ys.flatten := by
  induction xs generalizing ys with
  | nil => cases h; exact ⟨[],.nil,rfl⟩
  | cons x xs ih =>
    cases x with
    | fixed w =>
      obtain ⟨ws,hws,hw⟩ := ih ys h
      exact ⟨w::ws,.cons rfl hws,by simp [normalize,hw,List.append_assoc]⟩
    | choice p =>
      change List.Forall₂ Permits (attach p (normalize xs).1::(normalize xs).2) ys at h
      cases h with
      | cons hy htail =>
        obtain ⟨ws,hws,hw⟩ := ih _ htail
        obtain h | h := hy
        · exact ⟨p.old::ws,.cons (Or.inl rfl) hws,by simp [normalize,attach,h,hw,List.append_assoc]⟩
        · exact ⟨p.short::ws,.cons (Or.inr rfl) hws,by simp [normalize,attach,h,hw,List.append_assoc]⟩

theorem fragments_shorten {S : Type*} [Semigroup S] [Finite S] (K : MinimalIdeal S)
    (s : FreeMonoid A →* WithOne S) (xs : List (Fragment A))
    (h : ∀ x ∈ xs, x.valid K s)
    (hn : 2*(Nat.card K.carrier)^2+1≤(xs.map Fragment.editable).sum) :
    ∃ ws : List (List A), List.Forall₂ Fragment.accepts xs ws ∧
      ws.flatten.length<(xs.map Fragment.old).flatten.length ∧
      s (ofList ws.flatten)=s (ofList (xs.map Fragment.old).flatten) := by
  rw [← norm_count] at hn
  have hi := norm_valid K s xs h
  obtain ⟨ys,hy,hl,he⟩ := word_shorten K s (normalize xs).2 hn
    (fun p hp => (hi p hp).1) (fun p hp => (hi p hp).2)
  obtain ⟨ws,hws,hw⟩ := norm_realize xs ys hy
  refine ⟨ws,hws,?_,?_⟩
  · rw [hw,norm_old,List.length_append,List.length_append]
    exact Nat.add_lt_add_left hl _
  · rw [hw,norm_old,ofList_append,ofList_append,map_mul,map_mul,he]

theorem split_rel {A B : Type*} {r : A → B → Prop} (xs ys : List A) {zs : List B}
    (h : List.Forall₂ r (xs++ys) zs) :
    ∃ ls rs, zs=ls++rs ∧ List.Forall₂ r xs ls ∧ List.Forall₂ r ys rs := by
  induction xs generalizing zs with
  | nil => exact ⟨[],zs,rfl,.nil,h⟩
  | cons a xs ih =>
    cases h with
    | cons hb hs =>
      obtain ⟨ls,rs,e,l,r'⟩ := ih hs
      exact ⟨_::ls,rs,by simp [e],.cons hb l,r'⟩

end P11.FixedTyping.MinimumAnchorWords

namespace P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv

open MinimumAnchorWords
open FreeMonoid
open AlignedBlocks (liftedIdeal)

variable {N A : Type*} {G : BinaryCFG N A} {R : Rules N A}

abbrev Short (G : BinaryCFG N A) (R : Rules N A) (T : Nat) :=
  ∀ {X}, Deriv G R X → {q : Deriv G R X // q.yield.length≤T}

def frontier {T : ℕ} (short : Short G R T) :
    {X : N} → Deriv G R X → ℕ → List (Fragment A)
  | _, p, 0 =>
    if T<p.yield.length then [.choice ⟨p.yield,(short p).val.yield⟩] else [.fixed p.yield]
  | _, p@(.leaf _), _+1 => [.fixed p.yield]
  | _, p@(.lit _ _), _+1 => [.fixed p.yield]
  | _, .unit _ p, d+1 => frontier short p d
  | _, .fork _ p q, d+1 => frontier short p d++frontier short q d

theorem frontier_old {X : N} {T : ℕ} (short : Short G R T) (p : Deriv G R X) (d : ℕ) :
    ((p.frontier short d).map Fragment.old).flatten=p.yield := by
  induction p generalizing d <;> cases d <;>
    simp [frontier,Fragment.old,yield,List.flatten_append, *] <;>
    (split <;> simp [Fragment.old])

theorem frontier_replay {X : N} {T : ℕ} (short : Short G R T) (p : Deriv G R X) (d : ℕ)
    {ys : List (List A)} (h : List.Forall₂ Fragment.accepts (p.frontier short d) ys) :
    ∃ q : Deriv G R X, q.yield=ys.flatten := by
  have fixed {X : N} (p : Deriv G R X) {ys : List (List A)}
      (h : List.Forall₂ Fragment.accepts [.fixed p.yield] ys) :
      ∃ q : Deriv G R X, q.yield=ys.flatten := by
    cases h with
    | cons hz htail =>
      cases htail
      exact ⟨p,by simpa using hz.symm⟩
  have base {X : N} (p : Deriv G R X) {ys : List (List A)}
      (h : List.Forall₂ Fragment.accepts (p.frontier short 0) ys) :
      ∃ q : Deriv G R X, q.yield=ys.flatten := by
    simp only [frontier] at h
    split at h
    · cases h with
      | cons hz ht =>
        cases ht
        rcases hz with h | h
        · exact ⟨p,by simpa using h.symm⟩
        · exact ⟨(short p).val,by simpa using h.symm⟩
    · exact fixed p h
  induction p generalizing d ys with
  | leaf rule =>
    cases d
    · exact base (.leaf rule) h
    · exact fixed (.leaf rule) h
  | lit rule hn =>
    cases d
    · exact base (.lit rule hn) h
    · exact fixed (.lit rule hn) h
  | unit r p ih =>
    cases d with
    | zero => exact base (.unit r p) h
    | succ k =>
      obtain ⟨q,hq⟩ := ih k h
      exact ⟨.unit r q,hq⟩
  | fork r p q ihp ihq =>
    cases d with
    | zero => exact base (.fork r p q) h
    | succ k =>
      obtain ⟨l,t,he,hl,ht⟩ := split_rel (p.frontier short k) (q.frontier short k) h
      obtain ⟨u,hu⟩ := ihp k hl
      obtain ⟨v,hv⟩ := ihq k ht
      exact ⟨.fork r u v,by simp [yield,he,hu,hv]⟩

end P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv
