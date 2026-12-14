import KuriyamaMathlib.Paper09.FrameCollision
import KuriyamaMathlib.Paper09.ExactPresentations

/-! Finite injection proving the frame-total lower bound. The parameter j
here is one less than the marked height in the manuscript; depth d gives
n=j+1+d. A code consists of a production/position, an internal offset,
and the outer suffix length. No injection hypothesis is assumed. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open scoped BigOperators
universe v z
variable {N : Type v} {M : Type z}

def binaryPaths : Nat → Finset (List Bool)
  | 0 => {[]}
  | d+1 => ((binaryPaths d).image (List.cons false)) ∪
    ((binaryPaths d).image (List.cons true))

theorem binaryPaths_length (d : Nat) (p : List Bool) (hp : p ∈ binaryPaths d) :
    p.length=d := by
  induction d generalizing p with
  | zero =>
    have he : p=[] := Finset.mem_singleton.mp hp
    simp [he]
  | succ d ih =>
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simp [ih q hq]
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simp [ih q hq]

theorem binaryPaths_card (d : Nat) : (binaryPaths d).card=2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let L := (binaryPaths d).image (List.cons false)
    let R := (binaryPaths d).image (List.cons true)
    have hdis : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hp
      obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hq
      have hh := (List.cons.inj (hx.trans hy.symm)).1
      cases hh
    change (L ∪ R).card=_
    rw [Finset.card_union_of_disjoint hdis]
    have hl : L.card=(binaryPaths d).card :=
      Finset.card_image_of_injective _ (fun a b h => (List.cons.inj h).2)
    have hr : R.card=(binaryPaths d).card :=
      Finset.card_image_of_injective _ (fun a b h => (List.cons.inj h).2)
    rw [hl,hr,ih,pow_succ]
    omega

abbrev FrameCode (P : Finset (N × List (MixedSymbol N Letter))) (m ell : Nat) :=
  (Σ p : {p // p ∈ P}, Fin p.val.2.length) × Fin m × Fin (ell+1)

theorem frameCode_card (P : Finset (N × List (MixedSymbol N Letter))) (m ell : Nat) :
    Fintype.card (FrameCode P m ell) =
      (∑ p ∈ P, p.2.length)*m*(ell+1) := by
  classical
  have hs : (∑ x ∈ P.attach, x.val.2.length) = ∑ p ∈ P, p.2.length := by
    exact Finset.sum_attach P (fun p => p.2.length)
  simp [FrameCode,Fintype.card_prod,Fintype.card_sigma,hs,Nat.mul_assoc]

theorem frame_production_lower_bound (R : MixedRules N Letter) (I : Set N)
    (obs : Word Letter → M) (τ : N → M) (C : N → Set (Context Letter))
    (j d ell : Nat)
    (hL : grammarLanguage R I = deletedLanguage (j+1+d))
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (hLen : ∀ A c, c ∈ C A → c.1.length+c.2.length ≤ ell)
    (mul : M → M → M) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hType : obs (singleMarkWord j) = obs (cleanWord (j+1)))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    2^d ≤ (∑ p ∈ P, p.2.length)*(3*2^j-1)*(ell+1) := by
  classical
  let B := {p : List Bool // p ∈ binaryPaths d}
  have hdepth : ∀ p : B, p.val.length=d := fun p => binaryPaths_length d p.val p.property
  have hmark : 2 ≤ (singleMarkWord j).length := by
    rw [singleMarkWord_length]
    have hp : 0 < (2:Nat)^j := pow_pos (by decide) _
    omega
  have hex : ∀ p : B, Nonempty (CrossingWitness R I
      (pathFrame (j+1) p.val).1 (singleMarkWord j) (pathFrame (j+1) p.val).2) := by
    intro p
    apply CrossingRule.nonempty_witness
    apply crossingRule_exists R I _ _ _ hmark
    rw [hL]
    have hm := markedPathWord_mem j p.val
    simpa only [hdepth p,markedPathWord] using hm
  let W := fun p : B => Classical.choice (hex p)
  have hsuffix : ∀ p : B, (W p).q.length ≤ ell := by
    intro p
    let w := W p
    have hr := pathFrame_restore (j+1) p.val
    have heq : ((pathFrame (j+1) p.val).1 ++ cleanWord (j+1)) ++
        (pathFrame (j+1) p.val).2 = ((w.p++w.l)++cleanWord (j+1))++(w.r++w.q) :=
      congrArg₂ List.append (congrArg (fun x => x++cleanWord (j+1)) w.prefixEq) w.suffixEq
    have hr' := heq.symm.trans hr
    have hr'' : ((w.p++w.l)++cleanWord (j+1))++(w.r++w.q) = cleanWord (j+1+d) :=
      hr'.trans (congrArg cleanWord (congrArg (fun k => j+1+k) (hdepth p)))
    have hb := marked_node_context_bound R I obs τ C (j+1+d) j ell hL hC hLen
      mul happend hType w.A w.p w.q w.l w.r w.reach w.node_yield
      (by simpa only [List.append_assoc] using hr'')
    change w.q.length ≤ ell
    omega
  have hpre : ∀ p : B, 0 < (W p).pre.length := fun p =>
    List.length_pos_iff.mpr (W p).preNe
  have hoff : ∀ p : B, (W p).v₁.length-1 < 3*2^j-1 := by
    intro p
    let w := W p
    have h := congrArg List.length w.middleEq
    rw [singleMarkWord_length,List.length_append] at h
    have h₁ := List.length_pos_iff.mpr w.leftNe
    have h₂ := List.length_pos_iff.mpr w.rightNe
    change w.v₁.length-1 < 3*2^j-1
    omega
  let f : B → FrameCode P (3*2^j-1) ell := fun p =>
    let w := W p
    (⟨⟨(w.A,w.pre++w.post),hP _ _ w.rule⟩,
        ⟨w.pre.length-1,by
          have hh : 0 < w.pre.length := hpre p
          change w.pre.length-1 < (w.pre++w.post).length
          simp only [List.length_append]
          omega⟩⟩,
      ⟨w.v₁.length-1,hoff p⟩,⟨w.q.length,by have h : w.q.length ≤ ell := hsuffix p; omega⟩)
  have hinj : Function.Injective f := by
    intro p q h
    have hprod := congrArg (fun c : FrameCode P (3*2^j-1) ell => c.1.1.val) h
    have he := congrArg (fun c : FrameCode P (3*2^j-1) ell => c.1.2.val) h
    have hd := congrArg (fun c : FrameCode P (3*2^j-1) ell => c.2.1.val) h
    have hs := congrArg (fun c : FrameCode P (3*2^j-1) ell => c.2.2.val) h
    change ((W p).A,(W p).pre++(W p).post) =
      ((W q).A,(W q).pre++(W q).post) at hprod
    change (W p).pre.length-1=(W q).pre.length-1 at he
    change (W p).v₁.length-1=(W q).v₁.length-1 at hd
    change (W p).q.length=(W q).q.length at hs
    have he' : (W p).pre.length=(W q).pre.length := by
      have h₁ := hpre p
      have h₂ := hpre q
      omega
    have hd' : (W p).v₁.length=(W q).v₁.length := by
      have h₁ := List.length_pos_iff.mpr (W p).leftNe
      have h₂ := List.length_pos_iff.mpr (W q).leftNe
      omega
    apply Subtype.ext
    exact markedPath_crossing_collision R I j d p.val q.val (hdepth p) (hdepth q)
      hL (W p) (W q) (congrArg Prod.fst hprod) (congrArg Prod.snd hprod) he' hd' hs
  have h := Fintype.card_le_of_injective f hinj
  have hB : Fintype.card B=2^d := by
    change Fintype.card {p // p ∈ binaryPaths d}=_
    rw [Fintype.card_coe,binaryPaths_card]
  rw [hB,frameCode_card] at h
  exact h

end KuriyamaMathlib.BracketedDoubling
