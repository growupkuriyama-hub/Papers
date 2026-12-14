import P13.ExchangeFibre
import P13.DisplayedInterval
import P13.ExchangeCrossing
import Mathlib.Data.Finset.Sort

/-! Glue the three checked steps of Paper 13 Lemma 5.4. Each
eligible triple comes from an actual short display. In a fixed
outer fibre, choosing the two guarded factors for every middle
site supplies an indexed family for the crossing bound. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S] [Fintype S] {n : ℕ}

def siteQuota (S : Type*) [Fintype S] := 2*Fintype.card S+1

structure DisplayWitness (s : PosWord A →ₙ* S) (a z : PosWord A) (q : Fin n → ℕ)
    (Λ₀ : ℕ) (f : Fin (siteQuota S) ↪o Fin n) (L : Set (Word A)) where
  gaps : List (Word A)
  length_eq : gaps.length+1=siteQuota S
  short : (displayed z.val gaps).length≤Λ₀
  image_eq : ∀ j≤gaps.length,
    (ImageReturn.image (extendTyping s (displayed z.val (gaps.take j)))).ncard =
      (ImageReturn.image (s z : WithOne S)).ncard
  shares : ∀ i j : Fin (siteQuota S), i<j → ∃ l r,
    l*displayed z.val ((gaps.take j.val).drop i.val)*r∈L ∧
    l*(a.val^(q (f j)-q (f i))*z.val)*r∈L

def siteHit (L : Set (Word A)) (a z : PosWord A) (q : Fin n → ℕ) (Λ₀ : ℕ)
    (i j k : Fin n) : Prop :=
  ∃ x y : Word A, (∃ u, x=z.val*u) ∧ (∃ v, y=z.val*v) ∧
    x.length≤Λ₀ ∧ y.length≤Λ₀ ∧
    WordDist L (x*z.val) (a.val^(q j-q i)*z.val) ∧
    WordDist L (y*z.val) (a.val^(q k-q j)*z.val)

theorem DisplayWitness.hits (s : PosWord A →ₙ* S) (a z : PosWord A) (q : Fin n→ℕ)
    {f : Fin (siteQuota S) ↪o Fin n} {L : Set (Word A)} {Λ₀ : ℕ}
    (Z : DisplayWitness s a z q Λ₀ f L)
    (hSub : SubOne L s) (hMono : StrictMono q) (idem : s a*s a=s a) (haz : s a*s z=s z) :
    ∃ i j k : Fin (siteQuota S), i<j ∧ j<k ∧ siteHit L a z q Λ₀ (f i) (f j) (f k) := by
  let pos (i : ℕ) := if h : i<siteQuota S then q (f ⟨i,h⟩) else 0
  have hCount : 2*Fintype.card S≤Z.gaps.length := by
    have hc := Z.length_eq
    unfold siteQuota at hc
    omega
  have finBound {i : ℕ} (hi : i≤Z.gaps.length) : i<siteQuota S := by
    have h := Z.length_eq
    omega
  have hPos (i j : ℕ) (hij : i<j) (hj : j≤Z.gaps.length) : pos i<pos j := by
    have ha := finBound (hij.le.trans hj)
    have hb := finBound hj
    simpa only [pos,dif_pos ha,dif_pos hb] using hMono (f.strictMono (show (⟨i,ha⟩ : Fin (siteQuota S))<⟨j,hb⟩ from hij))
  have hShared (i j : ℕ) (hij : i<j) (hj : j≤Z.gaps.length) : ∃ l r : Word A,
      l*displayed z.val ((Z.gaps.take j).drop i)*r∈L ∧
        l*(a.val^(pos j-pos i)*z.val)*r∈L := by
    have ha := finBound (hij.le.trans hj)
    have hb := finBound hj
    simpa only [pos,dif_pos ha,dif_pos hb] using Z.shares ⟨i,ha⟩ ⟨j,hb⟩ hij
  obtain ⟨i,j,k,hij,hjk,hk,hd₁,hd₂⟩ :=
    active_triple s L hSub a z idem haz Z.gaps pos hPos hCount Z.image_eq hShared
  have hk' := finBound hk
  have hj' := finBound (hjk.le.trans hk)
  have hi' := finBound (hij.le.trans (hjk.le.trans hk))
  obtain ⟨x,u,hx,hxLit,hxLen⟩ := displayed_interval (z:=z.val) hij (hjk.le.trans hk)
  obtain ⟨y,v,hy,hyLit,hyLen⟩ := displayed_interval (z:=z.val) hjk hk
  rw [hxLit] at hd₁
  rw [hyLit] at hd₂
  refine ⟨⟨i,hi'⟩,⟨j,hj'⟩,⟨k,hk'⟩,hij,hjk,x,y,⟨u,hx⟩,⟨v,hy⟩,
    hxLen.trans Z.short,hyLen.trans Z.short,?_,?_⟩
  · simpa only [pos,dif_pos hi',dif_pos hj'] using hd₁
  · simpa only [pos,dif_pos hj',dif_pos hk'] using hd₂

open Finset

-- Process a finite ordered set in increasing order. OrderDual reverses the sweep.
private theorem sweep {V : Type*} [LinearOrder V] (E : V → V → Prop) (F : Finset V) :
    ∃ D ⊆ F, (∀ i∈D, ∀ j∈D, i<j → ¬E i j) ∧
      ∀ j∈F, j∉D → ∃ i∈D, i<j ∧ E i j := by
  classical
  induction F using Finset.induction_on_max with
  | h0 => exact ⟨∅,Subset.rfl,by simp,by simp⟩
  | step x F hx ih =>
    obtain ⟨D,hD,hi,hc⟩ := ih
    by_cases he : ∃ i∈D, i<x ∧ E i x
    · refine ⟨D,hD.trans (subset_insert _ _),hi,?_⟩
      intro j hj hj'
      rcases mem_insert.mp hj with rfl | h
      · exact he
      · exact hc j h hj'
    · refine ⟨insert x D,insert_subset_insert x hD,?_,?_⟩
      · intro i h₁ j h₂ h e
        rcases mem_insert.mp h₂ with rfl | hj
        · exact he ⟨i,(mem_insert.mp h₁).resolve_left h.ne,h,e⟩
        rcases mem_insert.mp h₁ with rfl | h₃
        · exact (hx j (hD hj)).asymm h
        · exact hi i h₃ j hj h e
      · intro j hj hj'
        obtain ⟨i,hi',he'⟩ := hc j ((mem_insert.mp hj).resolve_left
          (fun h => hj' (mem_insert.mpr (.inl h)))) (fun h => hj' (mem_insert_of_mem h))
        exact ⟨i,mem_insert_of_mem hi',he'⟩

private def link (L : Set (Word A)) (a z : PosWord A) (q : Fin n → ℕ) (Λ : ℕ)
    (i j : Fin n) : Prop :=
  ∃ x : Word A, (∃ u, x=z.val*u) ∧ x.length≤Λ ∧
    WordDist L (x*z.val) (a.val^(q j-q i)*z.val)

-- The prefix colours need only separate independent sites in this one display.
private theorem colour_link (s : PosWord A →ₙ* S) (a z : PosWord A) (q : Fin n→ℕ)
    {f : Fin (siteQuota S) ↪o Fin n} {L : Set (Word A)} {Λ : ℕ}
    (Z : DisplayWitness s a z q Λ f L)
    (hSub : SubOne L s) (hMono : StrictMono q) (idem : s a*s a=s a) (haz : s a*s z=s z) :
    ∃ col : Fin (siteQuota S) → S, ∀ i j, i<j → col i=col j → link L a z q Λ (f i) (f j) := by
  letI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  let gs := Z.gaps.map (extendTyping s)
  refine ⟨fun i => ImageReturn.anchor (s z) (gs.take i.val),?_⟩
  intro i j hij he
  have h : i.val<j.val := hij
  have hj : j.val≤Z.gaps.length := by have := Z.length_eq; omega
  have gi : gs.length=Z.gaps.length := List.length_map _
  have hi := Z.image_eq i.val (h.le.trans hj)
  rw [displayed_type,List.map_take] at hi
  have ret : ImageReturn.anchor (s z) ((gs.take j.val).drop i.val)=s z := by
    apply ImageReturn.anchored_append_return (us:=gs.take i.val)
    · intro hnil
      have hh := congrArg List.length hnil
      rw [List.length_drop,List.length_take,gi,Nat.min_eq_left hj,List.length_nil] at hh
      omega
    · rw [←show (gs.take j.val).take i.val=gs.take i.val by rw [List.take_take,Nat.min_eq_left h.le],
        List.take_append_drop,List.take_take,Nat.min_eq_left h.le]
      exact he.symm
    · exact Set.eq_of_subset_of_ncard_le (ImageReturn.image_anchor_subset _ _) hi.ge (Set.toFinite _)
  obtain ⟨x,w,hx,heq,hxlen⟩ := displayed_interval (z:=z.val) h hj
  refine ⟨x,⟨w,hx⟩,hxlen.trans Z.short,?_⟩
  rw [←heq]
  apply wordSubst_extendTyping hSub _ (Z.shares i j hij)
  rw [displayed_type,List.map_drop,List.map_take,ret,map_mul,map_pow,extendTyping_pos,
    extendTyping_pos]
  have hp : 0<q (f j)-q (f i) := Nat.sub_pos_of_lt (hMono (f.strictMono hij))
  generalize q (f j)-q (f i)=d at hp ⊢
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => rw [pow_one,←WithOne.coe_mul,haz]
    | succ d => rw [pow_succ',pow_succ',←mul_assoc,←WithOne.coe_mul,idem,←pow_succ',←ih (by omega)]

/-- The exchange lemma. Using natural positions does not change the
statement: shift all integer positions by the first one. D₀ can
be any bound on the span, in particular the last minus the first.
The distinct-power premise is exactly the manuscript's (a); it is
not replaced by a stronger distributional period assumption. -/
theorem exchange_bound [Fintype N] (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (q : Fin n→ℕ) (hMono : StrictMono q) (D₀ Λ₀ E : ℕ)
    (hSpan : ∀ i j, q j-q i≤D₀)
    (hPowers : ∀ j k, 0<j → j<k → k≤3*D₀ → ∀ l r : Word A,
      ¬(l*a.val^j*r∈G.lang ∧ l*a.val^k*r∈G.lang))
    (hDisplay : ∀ f : Fin (siteQuota S) ↪o Fin n, Nonempty (DisplayWitness s a z q Λ₀ f G.lang))
    (hContext : ∀ i j, i<j → ∃ l r : Word A,
      l.length+r.length≤E ∧ l*a.val^(2*(q j-q i))*z.val*r∈G.lang) :
    n≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*(5*Λ₀+E+1)^2 := by
  classical
  letI : Nonempty S := ⟨s a⟩
  let B := 3*Fintype.card N*(5*Λ₀+E+1)^2
  have hmiddle (i k : Fin n) (hik : i<k) : (middle (siteHit G.lang a z q Λ₀) i k).card≤B := by
    let mid := middle (siteHit G.lang a z q Λ₀) i k
    let e := Fintype.equivFin (↑mid)
    let b (j : Fin mid.card) : Fin n := (e.symm (Fin.cast (Fintype.card_coe mid).symm j)).val
    have hB (j : Fin mid.card) : b j∈mid := (e.symm (Fin.cast (Fintype.card_coe mid).symm j)).property
    have hb (j : Fin mid.card) :
        i<b j ∧ b j<k ∧ siteHit G.lang a z q Λ₀ i (b j) k := (Finset.mem_filter.mp (hB j)).2
    let D := q k-q i
    let δ (j : Fin mid.card) := q (b j)-q i
    have hδ (j : Fin mid.card) : 0<δ j ∧ δ j<D := by
      have hl := hMono (hb j).1
      have hh := hMono (hb j).2.1
      dsimp only [D,δ]
      omega
    have hInj : Function.Injective δ := by
      intro u v h
      have hl := hMono (hb u).1
      have hh := hMono (hb v).1
      have h' : q (b u)=q (b v) := by dsimp only [δ] at h; omega
      have hbEq := hMono.injective h'
      have heq := e.symm.injective (Subtype.ext hbEq)
      exact Fin.ext (congrArg (fun j : Fin (Fintype.card (↑mid : Type)) => j.val) heq)
    choose X Y hx hy hsX hsY ex ey using (fun j => (hb j).2.2)
    have ey' (j : Fin mid.card) : WordDist G.lang (Y j*z.val) (a.val^(D-δ j)*z.val) := by
      have hl := hMono (hb j).1
      have hh := hMono (hb j).2.1
      have eq : q k-q (b j)=D-δ j := by dsimp only [D,δ]; omega
      rw [←eq]
      exact ey j
    obtain ⟨l,r,hE,hL⟩ := hContext i k hik
    have hD : D≤D₀ := hSpan i k
    have hNo (j : ℕ) (h0 : 0<j) (hbnd : j≤3*D) (hne : j≠2*D) :
        l*a.val^j*z.val*r∉G.lang := by
      intro hc
      have hA : l*a.val^(2*D)*(z.val*r)∈G.lang := by simpa only [D,mul_assoc] using hL
      have hB : l*a.val^j*(z.val*r)∈G.lang := by simpa only [mul_assoc] using hc
      by_cases hlt : j<2*D
      · exact hPowers j (2*D) h0 hlt (by omega) l (z.val*r) ⟨hB,hA⟩
      · exact hPowers (2*D) j (by omega) (by omega) (by omega) l (z.val*r) ⟨hA,hB⟩
    by_cases hEmpty : mid.card=0
    · change mid.card≤B; omega
    · have hZ : z.val.length≤Λ₀ := by
        let j : Fin mid.card := ⟨0,Nat.pos_of_ne_zero hEmpty⟩
        obtain ⟨w,hw⟩ := hx j
        have hLen := hsX j
        rw [hw,FreeMonoid.length_mul] at hLen
        omega
      exact middle_sites_bound_of_excluded a z l r X Y δ D Λ₀ E hδ hInj hx hy ex ey'
        hsX hsY hZ hE hNo hL
  let m := Fintype.card S
  let edge := link G.lang a z q Λ₀
  by_cases hn : siteQuota S ≤ n
  case neg => omega
  have alpha (D : Finset (Fin n)) (hi : ∀ i∈D, ∀ j∈D, i<j → ¬edge i j) : D.card≤m := by
    by_contra! h
    obtain ⟨U,hU,hsize⟩ := exists_subset_card_eq h
    obtain ⟨F,hu,_,hF⟩ := exists_subsuperset_card_eq (subset_univ U)
      (show U.card≤siteQuota S by unfold siteQuota; unfold m at hsize; omega)
      (by simpa using hn : siteQuota S ≤ (univ : Finset (Fin n)).card)
    let f := F.orderEmbOfFin hF
    obtain ⟨Z⟩ := hDisplay f
    obtain ⟨col,hcol⟩ := colour_link s a z q Z hSub hMono idem haz
    have lift (i : U) : ∃ j, f j=i.val := by
      change i.val ∈ Set.range (F.orderEmbOfFin hF)
      rw [F.range_orderEmbOfFin hF]
      exact hu i.property
    choose g hg using lift
    have distinct (i j : U) (hij : g i<g j) (he : col (g i)=col (g j)) : False := by
      have h₁ := f.strictMono hij
      have h₂ := hcol _ _ hij he
      rw [hg,hg] at h₁ h₂
      exact hi _ (hU i.property) _ (hU j.property) h₁ h₂
    have inj : Function.Injective (fun i => col (g i)) := by
      intro i j he
      rcases lt_trichotomy (g i) (g j) with hlt | heq | hgt
      · exact (distinct i j hlt he).elim
      · exact Subtype.ext ((hg i).symm.trans ((congrArg f heq).trans (hg j)))
      · exact (distinct j i hgt he.symm).elim
    have hh := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe,hsize] at hh
    exact Nat.not_succ_le_self m hh
  obtain ⟨L,_,il,cl⟩ := sweep edge univ
  obtain ⟨R,_,ir,cr⟩ := sweep (V:=(Fin n)ᵒᵈ) (fun j i => edge i j) univ
  have hl := alpha L il
  have hr := alpha R (fun i hi j hj h => ir j hj i hi h)
  let pairs := L ×ˢ (R : Finset (Fin n))
  let mids (p : Fin n × Fin n) := middle (siteHit G.lang a z q Λ₀) p.1 p.2
  have cover : univ ⊆ (L ∪ (R : Finset (Fin n))) ∪ pairs.biUnion mids := by
    intro j hj
    by_cases h : j∈L ∪ (R : Finset (Fin n))
    · exact mem_union_left _ h
    obtain ⟨i,hi,hij,x,hx,lx,ex⟩ := cl j hj (fun hh => h (mem_union_left _ hh))
    obtain ⟨k,hk,hjk,y,hy,ly,ey⟩ := cr j hj (fun hh => h (mem_union_right _ hh))
    exact mem_union_right _ (mem_biUnion.mpr ⟨(i,k),mem_product.mpr ⟨hi,hk⟩,
      mem_filter.mpr ⟨hj,hij,hjk,x,y,hx,hy,lx,ly,ex,ey⟩⟩)
  have mb (p : Fin n × Fin n) (_ : p∈pairs) : (mids p).card≤B := by
    by_cases h : p.1<p.2
    · exact hmiddle _ _ h
    have he : mids p=∅ := by
      ext j
      exact iff_of_false (fun hj => h (((mem_filter.mp hj).2.1).trans (mem_filter.mp hj).2.2.1)) (by simp)
    simp [he]
  have cnt := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hl hr))
      (card_biUnion_le_card_mul pairs mids B mb)))
  rw [card_univ,Fintype.card_fin] at cnt
  have cp : pairs.card≤m*m := by rw [show pairs=L ×ˢ (R : Finset (Fin n)) from rfl,card_product]; exact Nat.mul_le_mul hl hr
  have cm : m*m≤3*(siteQuota S).choose 3 := by
    have hm : 0<m := Fintype.card_pos
    have h₁ := Nat.succ_mul_choose_eq (2*m) 2
    have h₂ := Nat.choose_succ_right_eq (2*m) 1
    rw [Nat.choose_one_right,show 1+1=2 by rfl] at h₂
    have h₃ := Nat.mul_le_mul_left (2*m) (show 1≤2*m-1 by omega)
    rw [Nat.mul_one] at h₃
    have h₄ := Nat.mul_le_mul (show m≤(2*m).succ by omega) (show m≤(2*m).choose 2 by omega)
    rw [h₁,Nat.mul_comm _ (Nat.succ 2)] at h₄
    exact h₄
  have bound : n≤siteQuota S+3*(siteQuota S).choose 3*B :=
    cnt.trans (Nat.add_le_add (by unfold siteQuota m; omega) (Nat.mul_le_mul_right _ (cp.trans cm)))
  simpa only [B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,show 9=3*3 by decide] using bound


/-- The integer coordinates of the paper can be used without
changing any exponent or the diameter: subtract the first site
before converting to natural coordinates. -/
theorem shift_integer_sites (q : Fin n → ℤ) (hq : StrictMono q) :
    ∃ pos : Fin n→ℕ, StrictMono pos ∧
      ∀ i j, pos j-pos i=(q j-q i).toNat := by
  by_cases hn : 0<n
  · let base := q ⟨0,hn⟩
    let pos (i : Fin n) := (q i-base).toNat
    have hlo (i : Fin n) : base≤q i := hq.monotone (show (⟨0,hn⟩ : Fin n) ≤ i from Nat.zero_le _)
    refine ⟨pos,?_,?_⟩
    · intro i j hij
      have hi := hlo i
      have hj := hlo j
      have he := hq hij
      dsimp only [pos]
      omega
    · intro i j
      have hi := hlo i
      have hj := hlo j
      dsimp only [pos]
      omega
  · have hN : n=0 := by omega
    subst n
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem sites_span (q : Fin n→ℕ) (h : StrictMono q) (hn : 0<n) (i j : Fin n) :
    q j-q i ≤ q ⟨n-1,by omega⟩-q ⟨0,hn⟩ := by
  have hu : q j≤q ⟨n-1,by omega⟩ := h.monotone (show j.val≤n-1 from by have := j.isLt; omega)
  have hl : q ⟨0,hn⟩≤q i := h.monotone (show (⟨0,hn⟩ : Fin n) ≤ i from Nat.zero_le _)
  omega

end P13.OneHole
