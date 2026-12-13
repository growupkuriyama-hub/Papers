import P11.CFGManySentinels

/-! Adding short literal alternatives to a positive binary CFG.
A new leaf is an entire nonempty literal, not a new terminal of the
object alphabet. It carries a certified distribution-equivalent old
derivation, at the same label and with the same type. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid

variable {N A M : Type*} {G : BinaryCFG N A} {X Y : N}

abbrev Rules (N A : Type*) := N → List A → Prop

inductive Deriv (G : BinaryCFG N A) (R : Rules N A) : N → Type _
  | leaf {X a} : G.terminal X a → Deriv G R X
  | lit {X w} : R X w → w ≠ [] → Deriv G R X
  | unit {X Y} : G.single X Y → Deriv G R Y → Deriv G R X
  | fork {X Y Z} : G.pair X Y Z → Deriv G R Y → Deriv G R Z → Deriv G R X

variable {R : Rules N A}

namespace Deriv

def yield : {X : N} → Deriv G R X → List A
  | _, .leaf (a := a) _ => [a]
  | _, .lit (w := w) _ _ => w
  | _, .unit _ p => p.yield
  | _, .fork _ p q => p.yield++q.yield

theorem yield_ne_nil (p : Deriv G R X) : p.yield ≠ [] := by
  induction p <;> simp_all [yield]

def height : {X : N} → Deriv G R X → ℕ
  | _, .leaf _ | _, .lit _ _ => 1
  | _, .unit _ p => p.height+1
  | _, .fork _ p q => max p.height q.height+1

def nodes : {X : N} → Deriv G R X → ℕ
  | _, .leaf _ | _, .lit _ _ => 1
  | _, .unit _ p => p.nodes+1
  | _, .fork _ p q => p.nodes+q.nodes+1

theorem height_pos (p : Deriv G R X) : 0 < p.height := by cases p <;> simp [height]

def lift : {X : N} → G.Parse X → Deriv G R X
  | _, .leaf h => .leaf h
  | _, .unit h p => .unit h (lift p)
  | _, .fork h p q => .fork h (lift p) (lift q)

@[simp] theorem lift_yield (p : G.Parse X) : (lift (R:=R) p).yield=p.yield := by
  induction p <;> simp_all [lift,yield,Parse.yield]

def Pure (a : A) (p : Deriv G R X) : Prop := AllA a p.yield

end Deriv

def language (G : BinaryCFG N A) (R : Rules N A) : Set (FreeMonoid A) :=
  {w | ∃ X ∈ G.initial, ∃ p : Deriv G R X, ofList p.yield=w}

variable [Monoid M]

/-- The pure-yield reflection is required at a literal leaf. It is not
assumed for its parent or for arbitrary extended parses. -/
def Safe (G : BinaryCFG N A) (s : FreeMonoid A →* M) (R : Rules N A) : Prop :=
  ∀ X w, R X w → w≠[] →
    ∃ p : G.Parse X,
      WordDist G.lang (ofList p.yield) (ofList w) ∧
      s (ofList p.yield)=s (ofList w) ∧
      ∀ a, AllA a w → p.Pure a

theorem Deriv.restore (s : FreeMonoid A →* M) (hR : Safe G s R) (p : Deriv G R X) :
    ∃ q : G.Parse X, WordDist G.lang (ofList q.yield) (ofList p.yield) ∧
      s (ofList q.yield)=s (ofList p.yield) ∧
      ∀ a, p.Pure a → q.Pure a := by
  induction p with
  | leaf h => exact ⟨.leaf h,WordDist.refl _,rfl,fun _ h => h⟩
  | lit h hn => exact hR _ _ h hn
  | unit h _ ih =>
    obtain ⟨q,hd,ht,hp⟩ := ih
    exact ⟨.unit h q,hd,ht,hp⟩
  | fork h p q ihp ihq =>
    obtain ⟨x,xd,xt,xp⟩ := ihp
    obtain ⟨y,yd,yt,yp⟩ := ihq
    refine ⟨.fork h x y,?_,?_,?_⟩
    · simpa only [Parse.yield,Deriv.yield,ofList_append] using wordDist_mul xd yd
    · simp only [Parse.yield,Deriv.yield,ofList_append,map_mul,xt,yt]
    · intro a ha
      change AllA a (p.yield++q.yield) at ha
      exact allA_append (xp a (fun _ hb => ha _ (List.mem_append_left _ hb)))
        (yp a (fun _ hb => ha _ (List.mem_append_right _ hb)))

theorem language_eq (s : FreeMonoid A →* M) (hR : Safe G s R) :
    language G R=G.lang := by
  ext w
  constructor
  · rintro ⟨X,hX,p,rfl⟩
    obtain ⟨q,hd,_,_⟩ := p.restore s hR
    simpa using (hd 1 1).mp (by simpa using q.mem_lang hX)
  · rintro ⟨X,hX,p,rfl⟩
    exact ⟨X,hX,.lift p,Deriv.lift_yield p⟩

theorem typed_yield_iff (s : FreeMonoid A →* M) (hR : Safe G s R) (m : M) :
    (∃ p : Deriv G R X, s (ofList p.yield)=m) ↔
      ∃ q : G.Parse X, s (ofList q.yield)=m := by
  constructor
  · rintro ⟨p,ht⟩
    obtain ⟨q,_,he,_⟩ := p.restore s hR
    exact ⟨q,he.trans ht⟩
  · rintro ⟨q,hq⟩
    exact ⟨.lift q,by simpa using hq⟩

theorem pure_yield_iff (s : FreeMonoid A →* M) (hR : Safe G s R) (a : A) :
    (∃ p : Deriv G R X, p.Pure a) ↔ ∃ q : G.Parse X, q.Pure a := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨q,_,_,hq⟩ := p.restore s hR
    exact ⟨q,hq a hp⟩
  · rintro ⟨q,hq⟩
    exact ⟨.lift q,by simpa only [Deriv.Pure,Deriv.lift_yield] using hq⟩

/-- At most one literal is added per label and letter. The word
`a^j` is realized by a literal rule, not asserted to be an old yield. -/
def pureRules (table : N → A → Option ℕ) : Rules N A :=
  fun X w => ∃ a j, table X a=some j ∧ 0<j ∧ w=List.replicate j a

theorem ofList_replicate (a : A) (j : ℕ) :
    ofList (List.replicate j a)= (FreeMonoid.of a)^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,ofList_cons,ih,pow_succ']

theorem pureRules_safe (s : FreeMonoid A →* M) (table : N → A → Option ℕ)
    (h : ∀ X a j, table X a=some j → ∃ p : G.Parse X,
      p.Pure a ∧ WordDist G.lang (ofList p.yield) ((FreeMonoid.of a)^j) ∧
      s (ofList p.yield)=s ((FreeMonoid.of a)^j)) :
    Safe G s (pureRules table) := by
  rintro X w ⟨a,j,ht,hj,rfl⟩ _
  obtain ⟨p,hpa,hd,he⟩ := h X a j ht
  refine ⟨p,by simpa only [ofList_replicate] using hd,by simpa only [ofList_replicate] using he,?_⟩
  intro b hb
  have hab : a=b := hb a (List.mem_replicate.mpr ⟨hj.ne',rfl⟩)
  subst b
  exact hpa

theorem pureRules_has_literal (table : N → A → Option ℕ) {a : A} {j : ℕ}
    (h : table X a=some j) (hj : 0<j) :
    ∃ p : Deriv G (pureRules table) X, p.yield=List.replicate j a ∧ p.yield.length=j := by
  have hn : List.replicate j a ≠ [] := by simp [hj.ne']
  exact ⟨.lit ⟨a,j,h,hj,rfl⟩ hn,rfl,List.length_replicate⟩

end P11.FixedTyping.BinaryCFG.LiteralExtension
