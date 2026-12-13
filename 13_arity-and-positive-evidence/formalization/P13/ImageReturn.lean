import P13.Arity
import Mathlib.Combinatorics.Pigeonhole

/-! Constant-image returns for the faithful right action on a finite
semigroup with a fresh identity. The interval conclusion is an
equality in the semigroup, not just equality of image cardinalities. -/
namespace P13.ImageReturn
open P11.FixedTyping

variable {S : Type*} [Semigroup S]

/-- The positive prefix product, ending with the last copy of x. -/
def anchor (x : S) (ws : List (WithOne S)) : S :=
  match ((ws.map fun w => (x : WithOne S)*w).prod : Option S) with
  | none => x
  | some a => a*x

theorem coe_anchor (x : S) (ws : List (WithOne S)) :
    (anchor (S:=S) x ws : WithOne S)=(ws.map fun w => (x : WithOne S)*w).prod*(x : WithOne S) := by
  unfold anchor
  generalize (ws.map fun w => (x : WithOne S)*w).prod = a
  cases a <;> rfl

def image (a : WithOne S) : Set (WithOne S) := Set.range (fun w => w*a)

theorem image_mul_subset (a b : WithOne S) : image (a*b) ⊆ image b := by
  rintro _ ⟨z,rfl⟩
  exact ⟨z*a,mul_assoc _ _ _⟩

theorem image_anchor_subset (x : S) (ws : List (WithOne S)) :
    image (anchor (S:=S) x ws : WithOne S) ⊆ image (x : WithOne S) := by
  rw [coe_anchor]
  exact image_mul_subset _ _

private theorem fixed_image {p r x : WithOne S} (he : p*r=p) (him : image p=image x) : x*r=x := by
  have hx : x∈image x := ⟨1,one_mul _⟩
  obtain ⟨q,hq⟩ := him.symm ▸ hx
  rw [←hq,mul_assoc,he]

/-- Equal endpoint anchors of an interval with the starting image
unchanged imply that the bare interval itself returns to x. -/
theorem anchored_append_return {x : S} {us vs : List (WithOne S)}
    (hvs : vs≠[]) (he : anchor x (us++vs)=anchor x us)
    (him : image (anchor (S:=S) x us : WithOne S)=image (x : WithOne S)) : anchor x vs=x := by
  cases vs with
  | nil => exact (hvs rfl).elim
  | cons w vs =>
    let rhs := w*(vs.map fun z => (x : WithOne S)*z).prod*(x : WithOne S)
    have hp := congrArg (fun a : S => (a : WithOne S)) he
    simp only [coe_anchor,List.map_append,List.prod_append,List.map_cons,List.prod_cons] at hp
    have hret : (anchor (S:=S) x us : WithOne S)*rhs=(anchor (S:=S) x us : WithOne S) := by
      rw [coe_anchor]
      simpa only [rhs,mul_assoc] using hp
    apply WithOne.coe_inj.mp
    rw [coe_anchor,List.map_cons,List.prod_cons]
    simpa only [rhs,mul_assoc] using fixed_image hret him

private theorem triple_order {a b c : ℕ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (p : ℕ → Prop) (ha : p a) (hb : p b) (hc : p c) :
    ∃ i j k, i<j ∧ j<k ∧ p i ∧ p j ∧ p k := by
  by_cases h : a<b
  · by_cases hh : b<c
    · exact ⟨a,b,c,h,hh,ha,hb,hc⟩
    · by_cases hhh : a<c
      · exact ⟨a,c,b,hhh,by omega,ha,hc,hb⟩
      · exact ⟨c,a,b,by omega,h,hc,ha,hb⟩
  · by_cases hh : a<c
    · exact ⟨b,a,c,by omega,hh,hb,ha,hc⟩
    · by_cases hhh : b<c
      · exact ⟨b,c,a,hhh,by omega,hb,hc,ha⟩
      · exact ⟨c,b,a,by omega,by omega,hc,hb,ha⟩

private theorem three_anchors [Fintype S] (x : S) (ws : List (WithOne S))
    (hL : 2*Fintype.card S≤ws.length) :
    ∃ a b c, a<b ∧ b<c ∧ c≤ws.length ∧
      anchor x (ws.take a)=anchor x (ws.take b) ∧ anchor x (ws.take b)=anchor x (ws.take c) := by
  classical
  let val (i : Fin (ws.length+1)) := anchor x (ws.take i.val)
  have hc : Fintype.card S*2 < Fintype.card (Fin (ws.length+1)) := by
    rw [Fintype.card_fin,Nat.mul_comm]; omega
  obtain ⟨q,hq⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card val hc
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hq
  have lift (i : Fin (ws.length+1)) (hi : i∈Finset.univ.filter (fun j => val j=q)) :
      i.val≤ws.length ∧ anchor x (ws.take i.val)=q :=
    ⟨by have := i.isLt; omega,(Finset.mem_filter.mp hi).2⟩
  obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := triple_order
    (fun h => hab (Fin.ext h)) (fun h => hac (Fin.ext h)) (fun h => hbc (Fin.ext h))
    (fun i => i≤ws.length ∧ anchor x (ws.take i)=q) (lift a ha) (lift b hb) (lift c hc)
  exact ⟨i,j,k,hij,hjk,hk.1,hi.2.trans hj.2.symm,hj.2.trans hk.2.symm⟩

/-- Lemma 5.2, with zero-indexed endpoints. If right action images
retain their original cardinality, two consecutive bare intervals
have exactly the original type x. The list of intervening right
factors may include the fresh identity. -/
theorem returns_at_constant_image [Fintype S] (x : S) (ws : List (WithOne S))
    (hlen : 2*Fintype.card S≤ws.length)
    (hsize : ∀ j≤ws.length, (image (anchor (S:=S) x (ws.take j) : WithOne S)).ncard =
      (image (x : WithOne S)).ncard) :
    ∃ a b c, a<b ∧ b<c ∧ c≤ws.length ∧
      anchor x ((ws.take b).drop a)=x ∧ anchor x ((ws.take c).drop b)=x := by
  classical
  letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  obtain ⟨a,b,c,hab,hbc,hc,he,he'⟩ := three_anchors x ws hlen
  have hb := hbc.le.trans hc
  have return_between {i j : ℕ} (hij : i<j) (hj : j≤ws.length)
      (hEq : anchor x (ws.take i)=anchor x (ws.take j)) :
      anchor x ((ws.take j).drop i)=x := by
    have hf : (image (x : WithOne S)).Finite := Set.toFinite _
    have hC : image (anchor (S:=S) x (ws.take i) : WithOne S)=image (x : WithOne S) :=
      Set.eq_of_subset_of_ncard_le (image_anchor_subset x _) (hsize i (hij.le.trans hj)).ge hf
    have hd : ((ws.take j).drop i)≠[] := by
      intro h
      have hL := congrArg List.length h
      simp only [List.length_drop,List.length_take,Nat.min_eq_left hj,List.length_nil] at hL
      omega
    apply anchored_append_return (us:=ws.take i) hd _ hC
    calc
      anchor x (ws.take i ++ (ws.take j).drop i) =
          anchor x ((ws.take j).take i ++ (ws.take j).drop i) := by
        rw [List.take_take,Nat.min_eq_left hij.le]
      _ = anchor x (ws.take j) := by rw [List.take_append_drop]
      _ = _ := hEq.symm
  exact ⟨a,b,c,hab,hbc,hc,return_between hab hb he,return_between hbc hc he'⟩


/-- A right multiplication cannot increase image size; a left
multiplication cannot increase it either, by an inclusion. -/
theorem image_ncard_mul_le [Finite S] (a b : WithOne S) :
    (image (a*b)).ncard≤(image a).ncard ∧ (image (a*b)).ncard≤(image b).ncard := by
  letI := Fintype.ofFinite S
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  have hi : image (a*b)=(fun x => x*b) '' image a := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q*a,⟨q,rfl⟩,mul_assoc _ _ _⟩
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩
      exact ⟨q,(mul_assoc _ _ _).symm⟩
  exact ⟨by rw [hi]; exact Set.ncard_image_le (Set.toFinite _),
    Set.ncard_le_ncard (image_mul_subset a b) (Set.toFinite _)⟩

/-- Every minimal-ideal type has minimum image cardinality. -/
theorem minimal_image_le [Finite S] (K : MinimalIdeal S) {x : S}
    (hx : x∈K.carrier) (y : S) :
    (image (x : WithOne S)).ncard≤(image (y : WithOne S)).ncard := by
  obtain ⟨a,b,he⟩ := K.mem_principal y hx
  rw [he]
  exact (image_ncard_mul_le (a*(y : WithOne S)) b).1.trans (image_ncard_mul_le a (y : WithOne S)).2

theorem returns_in_minimal_ideal [Fintype S] (K : MinimalIdeal S) {x : S}
    (hx : x∈K.carrier) (ws : List (WithOne S)) (hlen : 2*Fintype.card S≤ws.length) :
    ∃ a b c, a<b ∧ b<c ∧ c≤ws.length ∧
      anchor x ((ws.take b).drop a)=x ∧ anchor x ((ws.take c).drop b)=x := by
  letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  apply returns_at_constant_image x ws hlen
  intro j _
  exact le_antisymm (Set.ncard_le_ncard (image_anchor_subset x _) (Set.toFinite _))
    (minimal_image_le K hx (anchor x (ws.take j)))

end P13.ImageReturn
