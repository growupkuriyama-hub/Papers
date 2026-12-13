import P11.CFGSuffixAugment
import P11.CFGAlignedFocus
import P11.CFGAlignedOutsideBound

/-! Complete the raw-label-to-slice access and representative transport
conditional only on the input slice estimates. An empty aligned core
is already short; an empty literal remainder needs no empty parse. -/

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG FreeMonoid
variable {N A S : Type*} [Semigroup S] {G : BinaryCFG N A}

def SliceRepBound (G : BinaryCFG N A) (s : PosWord A →ₙ* S)
    (K : MinimalIdeal S) {D : ℕ} (hD : 0 < D) (C : ℕ) : Prop :=
  ∀ pre tail rem : List A, pre.length < D → tail.length < D → rem.length < D →
    let H := sliceGrammar (SuffixAugment.grammar G rem) D pre tail
    let t := extendTyping (sliceTyping s hD)
    ∀ X (p : (trimReach H).Parse X), ¬liftedIdeal K (t (ofList p.yield)) →
      ∃ w : List (Block A D), w ≠ [] ∧ t (ofList w)=t (ofList p.yield) ∧
        w.length ≤ C ∧ WordDist H.lang (ofList p.yield) (ofList w)

theorem raw_outside_of_slice_bound (s : PosWord A →ₙ* S) (K : MinimalIdeal S)
    {D C : ℕ} (hD : 0 < D) (hB : SliceRepBound G s K hD C)
    (sub : PositiveWordSubst G.lang s) {X Y : N} (c : ParseContext G X Y)
    (hY : Y ∈ G.initial) (p : G.Parse X)
    (hout : ¬liftedIdeal K (extendTyping s (ofList p.yield))) :
    ∃ w : List A, w ≠ [] ∧ extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      w.length ≤ D*C+D ∧ WordDist G.lang (ofList p.yield) (ofList w) := by
  let a := p.yield.length-p.yield.length%D
  let v := p.yield.take a
  let rem := p.yield.drop a
  have ha : a≤p.yield.length := Nat.sub_le ..
  have hp : p.yield=v++rem := (List.take_append_drop a p.yield).symm
  have hvlen : v.length=a := by simp [v,Nat.min_eq_left ha]
  have hrlen : rem.length<D := by
    have hmod := Nat.mod_lt p.yield.length hD
    have hle := Nat.mod_le p.yield.length D
    simp only [rem,List.length_drop,a]
    omega
  have hvmod : D∣v.length := by
    rw [hvlen]
    exact ⟨p.yield.length/D,by
      have h := Nat.mod_add_div p.yield.length D
      dsimp [a]
      omega⟩
  by_cases hv : v=[]
  · refine ⟨p.yield,p.yield_ne_nil,rfl,?_,fun _ _ => Iff.rfl⟩
    have hl : p.yield.length=rem.length := by rw [hp,hv,List.nil_append]
    omega
  let G' := SuffixAugment.grammar G rem
  have hG : G'.lang=G.lang := SuffixAugment.language_eq G rem
  obtain ⟨d,q,hq,hdl,hdr⟩ := SuffixAugment.expose c p hv hp
  obtain ⟨pre,tail,l,mid,r,hpre,htail,hl,hm,hr⟩ :=
    aligned_context_ends hD d.prefixWord v d.suffixWord hvmod
  have hmid : mid≠[] := by
    intro he
    exact hv (by simpa [he] using hm)
  obtain ⟨reach,focus,hfocus⟩ := aligned_focus hD pre tail l mid r d q hl
    (hq.trans hm) hr hmid ⟨Y,hY,rfl⟩
  let ee := extendTyping s
  let ex := expandHom A D
  let rr := ofList rem
  let old := ofList mid
  have hV : ex old * rr=ofList p.yield := by
    change ofList (expand mid)*ofList rem=ofList p.yield
    rw [← hm,← ofList_append,← hp]
  have hfout : ¬liftedIdeal K (extendTyping (sliceTyping s hD) (ofList focus.yield)) := by
    rw [hfocus,extend_sliceTyping]
    intro hi
    apply hout
    rw [← hV,map_mul]
    exact (liftedIdeal_mul K).mul_right hi
  obtain ⟨u,hu,he,hUL,hdist⟩ := hB pre tail rem hpre htail hrlen _ focus hfout
  rw [hfocus] at he hdist
  have rEq : ex (ofList r)*ofList tail=rr*ofList c.suffixWord := by
    change ofList (expand r)*ofList tail=ofList rem*ofList c.suffixWord
    rw [← ofList_append,← ofList_append,← hr,hdr]
  have accept : (ofList pre*ex (ofList l))*(ex old*rr)*ofList c.suffixWord ∈ G'.lang := by
    rw [hG,hV]
    change (ofList pre*ofList (expand l))*ofList p.yield*ofList c.suffixWord ∈ G.lang
    rw [← ofList_append,← hl,hdl]
    exact c.plug_mem_lang hY p
  have hOldPos : old≠1 := by
    intro h
    exact hmid (ofList.injective h)
  have hNewPos : ofList u≠1 := by
    intro h
    exact hu (ofList.injective h)
  have hsub' : PositiveWordSubst G'.lang s := hG ▸ sub
  have hf := slice_to_raw_distribution hD s hsub' pre tail (ofList l) (ofList r)
    old (ofList u) rr (ofList c.suffixWord) hOldPos hNewPos rEq accept hdist he.symm
  rw [hG,hV] at hf
  refine ⟨expand u++rem,?_,?_,?_,?_⟩
  · intro he'
    have hlen := congrArg List.length he'
    simp only [List.length_append,expand_length,List.length_nil] at hlen
    exact hu (List.length_eq_zero_iff.mp ((Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hlen).1).resolve_right hD.ne'))
  · rw [ofList_append,← hV,map_mul,map_mul]
    change ee (ex (ofList u))*ee rr=ee (ex old)*ee rr
    rw [← extend_sliceTyping hD s (ofList u),← extend_sliceTyping hD s old]
    rw [he]
  · simp only [List.length_append,expand_length]
    exact (Nat.add_le_add (Nat.mul_le_mul_right D hUL) hrlen.le).trans_eq (by rw [Nat.mul_comm C D])
  · exact hf

end P11.FixedTyping.AlignedBlocks
