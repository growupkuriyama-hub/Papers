import KuriyamaMathlib.CFG.FrameSeparation
import KuriyamaMathlib.Families.TreeSlots

/-! Paper 09 lem:marked-node. The lemma is slightly more general:
any same-height replacement restoring the unique deleted word works.
The bound follows by comparing the two restored clean words directly,
without relying on a separate length-difference computation. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
universe v z
variable {N : Type v} {M : Type z}

def singleMarkWord (j : Nat) : Word Letter :=
  [unaryOpen] ++ cleanWord j ++ [unaryClose]

theorem singleMarkWord_mem (j : Nat) : singleMarkWord j ∈ fullLanguage (j+1) :=
  ⟨Tree.unary (cleanTree j),rfl⟩

theorem singleMarkWord_length (j : Nat) :
    (singleMarkWord j).length = 3*2^j := by
  have h := cleanWord_length_add_two j
  simp only [singleMarkWord,List.length_append,List.length_singleton]
  omega

theorem marked_node_context_bound (R : MixedRules N Letter) (I : Set N)
    (obs : Word Letter → M) (τ : N → M) (C : N → Set (Context Letter))
    (n j ell : Nat)
    (hL : grammarLanguage R I = deletedLanguage n)
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (hLen : ∀ A c, c ∈ C A → c.1.length+c.2.length ≤ ell)
    (mul : M → M → M) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hType : obs (singleMarkWord j) = obs (cleanWord (j+1)))
    (A : N) (p q l r : Word Letter)
    (hreach : ReachingContext R I A p q)
    (hx : l++singleMarkWord j++r ∈ LeastClosedLanguage R A)
    (hrestore : p++(l++cleanWord (j+1)++r)++q = cleanWord n) :
    p.length+q.length ≤ ell := by
  let x := l++singleMarkWord j++r
  let y := l++cleanWord (j+1)++r
  have ht : obs x = obs y := by
    dsimp [x,y]
    simp only [happend,hType]
  have hy : p++y++q ∉ grammarLanguage R I := by
    rw [hL]
    change p++(l++cleanWord (j+1)++r)++q ∉ deletedLanguage n
    rw [hrestore]
    intro h
    exact h.2 rfl
  obtain ⟨c,hc,hcx,hcy⟩ := reachable_frame_separates R I obs τ C hC A p q x y hreach hx ht hy
  rw [hL] at hcx hcy
  have hfull : c.1++y++c.2 ∈ fullLanguage n := by
    have h := fullLanguage_replace n (j+1) (c.1++l) (r++c.2)
      (singleMarkWord j) (cleanWord (j+1)) (singleMarkWord_mem j) (cleanWord_mem (j+1))
      (by simpa only [x,List.append_assoc] using hcx.1)
    simpa only [y,List.append_assoc] using h
  have hcEq : c.1++y++c.2 = cleanWord n := by
    by_contra hne
    exact hcy ⟨hfull,hne⟩
  have he : p++y++q = c.1++y++c.2 := hrestore.trans hcEq.symm
  have h := congrArg List.length he
  simp only [List.length_append] at h
  have hb := hLen A c hc
  omega

theorem marked_node_yield_bound (R : MixedRules N Letter) (I : Set N)
    (obs : Word Letter → M) (τ : N → M) (C : N → Set (Context Letter))
    (n j ell : Nat) (hL : grammarLanguage R I = deletedLanguage n)
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (hLen : ∀ A c, c ∈ C A → c.1.length+c.2.length ≤ ell)
    (mul : M → M → M) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hType : obs (singleMarkWord j) = obs (cleanWord (j+1)))
    (A : N) (p q l r : Word Letter) (hreach : ReachingContext R I A p q)
    (hx : l++singleMarkWord j++r ∈ LeastClosedLanguage R A)
    (hrestore : p++(l++cleanWord (j+1)++r)++q = cleanWord n) :
    (cleanWord n).length ≤ (l++singleMarkWord j++r).length + ell +
      (cleanWord j).length := by
  have hb := marked_node_context_bound R I obs τ C n j ell hL hC hLen mul happend
    hType A p q l r hreach hx hrestore
  have he := congrArg List.length hrestore
  simp only [List.length_append,singleMarkWord_length] at he ⊢
  have h1 := cleanWord_length_add_two j
  have h2 := cleanWord_length_add_two (j+1)
  rw [pow_succ] at h2
  omega

end KuriyamaMathlib.BracketedDoubling
