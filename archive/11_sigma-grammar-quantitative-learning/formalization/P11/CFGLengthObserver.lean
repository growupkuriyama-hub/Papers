import P11.CFGTransducerProduct
import P11.CFGPureHeight
import Mathlib.Data.Nat.ModEq

/-! Impose a finite state test and a raw length residue without
discarding any input positions. The unary output makes shortest
positive derivations amenable to the verified pure height lemma. -/

namespace P11.FixedTyping.LetterTransducer

variable {N Q A B : Type*} {G : BinaryCFG N A}

def meter (F : LetterTransducer Q A B) (D : ℕ) : LetterTransducer (Q × Fin D) A Unit where
  step s a o t := o = some () ∧ (∃ b, F.step s.1 a b t.1) ∧ t.2.val = (s.2.val+1)%D
  initial := {s | s.1 ∈ F.initial ∧ s.2.val=0}
  final := {s | s.1 ∈ F.final}

theorem meter_lift {F : LetterTransducer Q A B} {D : ℕ} (hD : 0<D)
    {s t : Q} {w : List A} {out : List B} (h : F.Run s w out t) (i : Fin D) :
    (meter F D).Run (s,i) w (List.replicate w.length ())
      (t,⟨(i.val+w.length)%D,Nat.mod_lt _ hD⟩) := by
  induction h generalizing i with
  | nil =>
    have h : (⟨(i.val+([] : List A).length)%D,Nat.mod_lt _ hD⟩ : Fin D)=i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    rw [h]
    exact .nil _
  | @cons s m t a o xs ys hstep _ ih =>
    let k : Fin D := ⟨(i.val+1)%D,Nat.mod_lt _ hD⟩
    have hex : ((k.val+xs.length)%D)=(i.val+(a::xs).length)%D := by
      dsimp [k]
      rw [Nat.mod_add_mod]
      congr 1
      omega
    have hstep' : (meter F D).step (s,i) a (some ()) (m,k) :=
      ⟨rfl,⟨o,hstep⟩,rfl⟩
    have hrun := Run.cons hstep' (ih k)
    have heq : (⟨(k.val+xs.length)%D,Nat.mod_lt _ hD⟩ : Fin D)=
      ⟨(i.val+(a::xs).length)%D,Nat.mod_lt _ hD⟩ := Fin.ext hex
    rw [heq] at hrun
    exact hrun

theorem meter_project {F : LetterTransducer Q A B} {D : ℕ}
    {s t : Q × Fin D} {w : List A} {out : List Unit}
    (h : (meter F D).Run s w out t) :
    out=List.replicate w.length () ∧ t.2.val=(s.2.val+w.length)%D ∧
      ∃ v, F.Run s.1 w v t.1 := by
  induction h with
  | nil s =>
    exact ⟨rfl,by simp [Nat.mod_eq_of_lt s.2.isLt],[],.nil _⟩
  | @cons s m t a o xs ys hs _ ih =>
    obtain ⟨rfl,⟨o,ho⟩,hmod⟩ := hs
    obtain ⟨rfl,hmod',v,hr⟩ := ih
    refine ⟨rfl,?_,⟨emit o v,.cons ho hr⟩⟩
    rw [hmod',hmod,Nat.mod_add_mod]
    congr 1
    simp only [List.length_cons]
    omega

namespace Product

/-- Product derivations for a transducer that emits on every step
project to equally tall genuine raw parses. A rule with a dropped
child is impossible on this interface. -/
theorem meter_parse_sound {F : LetterTransducer Q A B} {D : ℕ} {c : Cell N (Q × Fin D)}
    (p : (grammar G (meter F D)).Parse c) :
    ∃ raw : G.Parse c.1, raw.height=p.height ∧
      (meter F D).Run c.2.1 raw.yield p.yield c.2.2 := by
  have no_drop (s t : Q × Fin D) (xs : List A) (hn : xs≠[])
      (h : (meter F D).Run s xs [] t) : False := by
    have he := congrArg List.length (meter_project h).1
    simp only [List.length_nil,List.length_replicate] at he
    exact hn (List.length_eq_zero_iff.mp he.symm)
  induction p with
  | leaf h =>
    obtain ⟨a,ha,hs⟩ := h
    exact ⟨.leaf ha,rfl,.cons hs (.nil _)⟩
  | unit h q ih =>
    obtain ⟨u,hu,hr⟩ := ih
    cases h with
    | raw hraw => exact ⟨.unit hraw u,by simp [BinaryCFG.Parse.height,hu],hr⟩
    | keepLeft _ hd =>
      obtain ⟨d,hd⟩ := hd
      exact (no_drop _ _ _ d.yield_ne_nil hd).elim
    | keepRight _ hd =>
      obtain ⟨d,hd⟩ := hd
      exact (no_drop _ _ _ d.yield_ne_nil hd).elim
  | fork h p q ihp ihq =>
    obtain ⟨u,hu,hr⟩ := ihp
    obtain ⟨v,hv,ht⟩ := ihq
    cases h with
    | raw hraw =>
      exact ⟨.fork hraw u v,by simp [BinaryCFG.Parse.height,hu,hv],hr.append ht⟩

end Product

/-- For any fixed pair of transducer states and fixed raw residue,
a shortest admissible input has a witness with polynomial height.
There is no restriction on its terminal types. -/
theorem shortest_meter_height [Fintype N] [Fintype Q]
    (F : LetterTransducer Q A B) {D : ℕ} (hD : 0<D)
    {X : N} {s t : Q} {k : Fin D}
    (h : ∃ p : G.Parse X, (∃ out, F.Run s p.yield out t) ∧ p.yield.length % D = k.val) :
    ∃ p : G.Parse X, (∃ out, F.Run s p.yield out t) ∧ p.yield.length % D = k.val ∧
      p.height ≤ Fintype.card N*(Fintype.card Q*D)^2 ∧
      ∀ q : G.Parse X, (∃ out, F.Run s q.yield out t) →
        q.yield.length % D = k.val → p.yield.length ≤ q.yield.length := by
  let start : Fin D := ⟨0,hD⟩
  let C : Cell N (Q × Fin D) := (X,(s,start),(t,k))
  have emit_exists (p : G.Parse X) (h : ∃ out, F.Run s p.yield out t)
      (hmod : p.yield.length%D=k.val) :
      ∃ v : (Product.grammar G (meter F D)).Parse C, v.yield.length=p.yield.length := by
    obtain ⟨out,hr⟩ := h
    have hh := meter_lift hD hr start
    have he : (⟨(start.val+p.yield.length)%D,Nat.mod_lt _ hD⟩ : Fin D)=k :=
      Fin.ext (by simpa [start] using hmod)
    rw [he] at hh
    have hp : List.replicate p.yield.length () ≠ [] := by
      intro hf
      have hl := congrArg List.length hf
      simp only [List.length_replicate,List.length_nil] at hl
      exact p.yield_ne_nil (List.length_eq_zero_iff.mp hl)
    obtain ⟨v,hv⟩ := Product.parse_complete p hh hp
    exact ⟨v,by rw [hv,List.length_replicate]⟩
  obtain ⟨p,hout,hk⟩ := h
  obtain ⟨v,hv⟩ := emit_exists p hout hk
  have hpure (x : (Product.grammar G (meter F D)).Parse C) : x.Pure () :=
    fun x _ => Subsingleton.elim x ()
  obtain ⟨v',hm⟩ := v.exists_pureBest (hpure v)
  obtain ⟨p',hheight,hr⟩ := Product.meter_parse_sound v'
  obtain ⟨he,hmod,hraw⟩ := meter_project hr
  have hbound := hm.height_le_card
  rw [Product.card_cells,Fintype.card_prod,Fintype.card_fin] at hbound
  have hlen : v'.yield.length=p'.yield.length := by rw [he,List.length_replicate]
  refine ⟨p',hraw,by simpa [C,start] using hmod.symm,hheight.trans_le hbound,?_⟩
  intro q hq hq'
  obtain ⟨z,hz⟩ := emit_exists q hq hq'
  exact hlen.symm.trans_le ((hm.shortest z (hpure z)).trans_eq hz)

end P11.FixedTyping.LetterTransducer
