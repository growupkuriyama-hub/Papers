import P13.OutsideBoundedShape
import P13.PositiveResidue

/-! Complete fixed-base decomposition for a one-hole completion
slot and the positive replacement for any one power. It does
not presume that the original slot is already short. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N S T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]

inductive SlotPart (A : Type*) : Type _
  | small (w : Word A)
  | periodic (u : Word A) (a : PosWord A) (k : ℕ) (v : Word A)

namespace SlotPart

def word : SlotPart A → Word A
  | small w => w
  | periodic u a k v => u*a.val^k*v

def fringe : SlotPart A → ℕ
  | small w => w.length
  | periodic u _ _ v => u.length+v.length

def verified (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (B : Finset (Word A)) :
    SlotPart A → Prop
  | small _ => True
  | periodic _ a k _ => a.val∈B ∧ 0<k ∧ s a*s a=s a ∧ t a*t a=t a

end SlotPart

omit [Fintype S] [Fintype T] in
theorem pieces_of_chunks (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    {C : Tests T} {B : Finset (Word A)} {H D : ℕ}
    (hCast : ∀ w : PosWord A, t w∉safeIdeal C →
      ∃ (b : PosWord A) (k : ℕ) (u v : Word A),
        b.val∈B ∧ s b*s b=s b ∧ t b*t b=t b ∧ w.val=u*b.val^k*v ∧ u.length+v.length≤D)
    (chunks : List (List A)) (h : ∀ w∈chunks, ChunkOK t C H w) :
    ∃ ps : List (SlotPart A), ps.length=chunks.length ∧
      (ps.map SlotPart.word).prod=FreeMonoid.ofList chunks.flatten ∧
      ∀ x∈ps, x.fringe≤max H D ∧ x.verified s t B := by
  classical
  have single (w : List A) (hw : ChunkOK t C H w) :
      ∃ x : SlotPart A, x.word=FreeMonoid.ofList w ∧ x.fringe≤max H D ∧ x.verified s t B := by
    by_cases hn : w=[]
    · subst w
      exact ⟨.small 1,rfl,Nat.zero_le _,True.intro⟩
    rcases hw with hSmall | hOutside
    · exact ⟨.small (FreeMonoid.ofList w),rfl,hSmall.trans (le_max_left _ _),True.intro⟩
    · let x : PosWord A := ⟨FreeMonoid.ofList w,fun h => hn (congrArg FreeMonoid.toList h)⟩
      have hX : t x∉safeIdeal C := fun hx => hOutside ⟨t x,hx,extendTyping_pos t x⟩
      obtain ⟨b,k,u,v,hb,hs,ht,hw,hlen⟩ := hCast x hX
      cases k with
      | zero =>
        have he : x.val=u*v := by simpa only [pow_zero,mul_one] using hw
        exact ⟨.small x.val,rfl,by
          change x.val.length≤max H D
          rw [he,FreeMonoid.length_mul]
          exact hlen.trans (le_max_right _ _),True.intro⟩
      | succ k =>
        exact ⟨.periodic u b (k+1) v,hw.symm,hlen.trans (le_max_right _ _),hb,Nat.succ_pos _,hs,ht⟩
  induction chunks with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons w chunks ih =>
    obtain ⟨x,hx,hlen,hxv⟩ := single w (h w List.mem_cons_self)
    obtain ⟨xs,hxs,hSp,hB⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    refine ⟨x::xs,by simp only [List.length_cons,hxs],?_,?_⟩
    · rw [List.map_cons,List.prod_cons,hx,hSp,List.flatten_cons,FreeMonoid.ofList_append]
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · subst b; exact ⟨hlen,hxv⟩
      · exact hB b h

theorem slot_decomposition (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ B : Finset (Word A), ∃ D : ℕ,
      ∀ {Q : Type*} {J : BinaryCFG Q A} {Y : Q} {τ l r : ℕ} (p : Parse J Y)
        (_short : ShortChoice J τ) (_hlr : l≤r) (_hr : r≤p.yield.length)
        (P : Set T), P∈C →
        extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
          ∈ (fun z : T => (z : WithOne T)) '' P →
        (∀ d : ParseChange p l r,
          extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
          r-l≤d.factor.length) →
        ∃ ps : List (SlotPart A),
          ps.length≤2*homogeneousBudget ((Fintype.card T+1)^2) (2*(Fintype.card T).factorial+2)+1 ∧
          (ps.map SlotPart.word).prod=FreeMonoid.ofList (ParseChange.unchanged p l r).factor ∧
          ∀ x∈ps, x.fringe≤max ((2*p.height+1)*τ) (max D 1) ∧ x.verified s t B := by
  obtain ⟨B,D,hCast⟩ := outside_joint_idempotent_bases s t onto C hFC
  refine ⟨B,D,?_⟩
  intro Q J Y τ l r p short hlr hr P hP hOld hMinimal
  obtain ⟨v⟩ := safe_prefix_chain t C p (H:=(2*p.height+1)*τ) hlr
  have hCount := v.count_bound short hr P hP hOld hMinimal
  obtain ⟨chunks,hFlat,hLen,hOK⟩ := v.literal_chunks hr
  obtain ⟨ps,hps,hs,hVerify⟩ := pieces_of_chunks s t hCast chunks hOK
  refine ⟨ps,by rw [hps,hLen]; omega,hs.trans (congrArg FreeMonoid.ofList hFlat),?_⟩
  intro x hx
  exact ⟨(hVerify x hx).1.trans_eq (by ac_rfl),(hVerify x hx).2⟩

omit [Fintype T] in
/-- For a positive power in the decomposition, neither the
surrounding distribution nor independent slot value changes. -/
theorem replace_slot_power (t : PosWord A →ₙ* T) {L : Set (Word A)} (a : PosWord A)
    (hT : t a*t a=t a) {n : ℕ} (hn : 0<n) (u v : Word A) :
    ∃ j : ℕ, 0<j ∧ (j : WithTop ℕ)≤min (n : WithTop ℕ) (period L a) ∧
      WordDist L (u*a.val^n*v) (u*a.val^j*v) ∧
      extendTyping t (u*a.val^j*v)=extendTyping t (u*a.val^n*v) := by
  have he : extendTyping t a.val*extendTyping t a.val=extendTyping t a.val := by
    rw [extendTyping_pos,←WithOne.coe_mul,hT]
  obtain ⟨j,hj,hb,hd,ht⟩ := positive_residue_keeps_type (extendTyping t) a he hn (L:=L)
  exact ⟨j,hj,hb,(hd.append_left u).append_right v,by simp only [map_mul,ht]⟩

end P13.OneHole
