import P13.Stage5ExchangeAverage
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
  by_cases hn : siteQuota S≤n
  case neg => omega
  have hr : 3≤siteQuota S := by
    have hS : 0<Fintype.card S := Fintype.card_pos
    unfold siteQuota
    omega
  let hit := siteHit G.lang a z q Λ₀
  have cover (F : Finset (Fin n)) (hF : F.card=siteQuota S) :
      ∃ i∈F, ∃ j∈F, ∃ k∈F, i<j ∧ j<k ∧ hit i j k := by
    let f := F.orderEmbOfFin hF
    obtain ⟨Z⟩ := hDisplay f
    obtain ⟨i,j,k,hij,hjk,hGood⟩ := Z.hits s a z q hSub hMono idem haz
    have hf (i : Fin (siteQuota S)) : f i∈F := by
      change f i ∈ (F : Set (Fin n))
      rw [←F.range_orderEmbOfFin hF]
      exact ⟨i,rfl⟩
    exact ⟨f i,hf i,f j,hf j,f k,hf k,f.strictMono hij,f.strictMono hjk,hGood⟩
  obtain ⟨i,k,hik,hm⟩ := Stage5.endpoint_average hr hn hit cover
  have hb := Nat.mul_le_mul_left (3*(siteQuota S).choose 3) (hmiddle i k hik)
  have hs := hm.trans hb
  have hBound : n≤siteQuota S+3*(siteQuota S).choose 3*B := by omega
  simpa only [B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,show 9=3*3 by decide] using hBound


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
