import P13.ParikhBoundedFrames
import P13.ParikhLinearHistory

/-! Effective finite union of linear codes for a finite binary CFG.
The code's period list denotes its commutative finitely generated
monoid. Enumeration efficiency is not needed for decidability. -/
namespace P13.Parikh
open P11.FixedTyping
variable {N A W : Type*} [DecidableEq N] [Fintype N] [AddCommMonoid W]
variable {G : NullableBinaryCFG N A} (w : A→W)

structure LinearCode (W : Type*) where
  base : W
  periods : List W

def LinearCode.accepts (C : LinearCode W) (v : W) : Prop :=
  ∃ l : List W, (∀ p∈l,p∈C.periods) ∧ C.base+l.sum=v

def allowed : Finset N → List (Pump G)→Bool
  | _, [] => true
  | S, b::l => decide (b.label∈S) && allowed (S∪b.labels) l

theorem allowed_exact (S : Finset N) (l : List (Pump G)) :
    allowed S l=true ↔ ∃ T, History S l T := by
  induction l generalizing S with
  | nil => exact ⟨fun _ => ⟨S,.nil S⟩,fun _ => rfl⟩
  | cons b l ih =>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨hb,T,hT⟩
      exact ⟨T,.cons hb hT⟩
    · rintro ⟨T,hT⟩
      cases hT with
      | cons hb hR => exact ⟨hb,T,hR⟩

def listsAtMost {P : Type*} (ps : List P) : ℕ→List (List P)
  | 0 => [[]]
  | h+1 => [] :: ps.flatMap (fun p => (listsAtMost ps h).map (p::·))

theorem lists_exact {P : Type*} (ps : List P) (h : ℕ) (l : List P) :
    l∈listsAtMost ps h ↔ l.length≤h ∧ ∀ p∈l,p∈ps := by
  induction h generalizing l with
  | zero => cases l <;> simp [listsAtMost]
  | succ h ih =>
    cases l with
    | nil => simp [listsAtMost]
    | cons p l =>
      simp only [listsAtMost,List.mem_cons,reduceCtorEq,false_or,List.mem_flatMap,
        List.mem_map,List.cons.injEq,List.length_cons,Nat.add_le_add_iff_right,List.forall_mem_cons]
      constructor
      · rintro ⟨q,hQ,u,hu,rfl,rfl⟩
        obtain ⟨hL,hsub⟩ := (ih u).mp hu
        exact ⟨hL,fun a ha => ha.elim (fun e => e.symm ▸ hQ) (hsub a)⟩
      · rintro ⟨hL,hAll⟩
        exact ⟨p,hAll p (.inl rfl),l,(ih l).mpr ⟨hL,fun a ha => hAll a (.inr ha)⟩,rfl,rfl⟩

variable (G) (ls : Roster N A)
variable [∀ X, Decidable (G.empty X)] [∀ X a, Decidable (G.terminal X a)]
variable [∀ X Y, Decidable (G.single X Y)] [∀ X Y Z, Decidable (G.pair X Y Z)]

def pumps : List (Pump G) :=
  ls.nts.flatMap fun X =>
    (shortFrames G ls X (Fintype.card N+1) X).attach.map
      (fun c => ⟨X,c.val,shortFrames_sound G ls _ c.property⟩)

theorem pumps_complete (p : Pump G) : p∈pumps G ls := by
  apply List.mem_flatMap.mpr
  refine ⟨p.label,ls.nts_all _,List.mem_map.mpr ?_⟩
  have hm := shortFrames_complete G ls _ p.frame p.short
  exact ⟨⟨p.frame,hm⟩,by simp,by cases p; rfl⟩

def linearCodes (X : N) : List (LinearCode W) :=
  (shortTrees G ls (Fintype.card N) X).flatMap fun seed =>
    ((listsAtMost (pumps G ls) (pumps G ls).length).filter (allowed (support seed))).map
      (fun l => ⟨mass w seed+(l.map (·.weight w)).sum,l.map (·.weight w)⟩)

theorem linear_codes_exact (X : N) (v : W) :
    (∃ p : G.Parse X,mass w p=v) ↔ ∃ c∈linearCodes G w ls X,c.accepts v := by
  classical
  constructor
  · intro h
    obtain ⟨seed,hS,l,T,hist,hN,tail,hTail,hW⟩ := (linear_history w v).mp h
    have hL : l.length ≤ (pumps G ls).length :=
      (hN.subperm (fun p _ => pumps_complete G ls p)).length_le
    have hE : seed∈shortTrees G ls (Fintype.card N) X :=
      shortTrees_complete G ls _ seed ((simple_height seed hS).trans (Finset.card_le_univ _))
    have hM : l∈listsAtMost (pumps G ls) (pumps G ls).length :=
      (lists_exact ..).mpr ⟨hL,fun p _ => pumps_complete G ls p⟩
    let code : LinearCode W := ⟨mass w seed+(l.map (·.weight w)).sum,l.map (·.weight w)⟩
    refine ⟨code,List.mem_flatMap.mpr ⟨seed,hE,List.mem_map.mpr ⟨l,?_,rfl⟩⟩,?_⟩
    · exact List.mem_filter.mpr ⟨hM,(allowed_exact ..).mpr ⟨T,hist⟩⟩
    · refine ⟨tail.map (·.weight w),fun a ha => ?_,hW⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨p,hTail _ hp,rfl⟩
  · rintro ⟨code,hC,hV⟩
    obtain ⟨seed,_,hm⟩ := List.mem_flatMap.mp hC
    obtain ⟨l,hL,rfl⟩ := List.mem_map.mp hm
    obtain ⟨T,hHist⟩ := (allowed_exact ..).mp (List.mem_filter.mp hL).2
    obtain ⟨tail,hTail,hSum⟩ := hV
    have hLift : ∃ t : List (Pump G), t.map (·.weight w)=tail ∧ ∀ p∈t,p∈l := by
      clear hSum
      induction tail with
      | nil => exact ⟨[],rfl,by simp⟩
      | cons a tail ih =>
        obtain ⟨p,hP,hA⟩ := List.mem_map.mp (hTail a List.mem_cons_self)
        obtain ⟨t,he,hT⟩ := ih (fun a ha => hTail a (List.mem_cons_of_mem _ ha))
        refine ⟨p::t,by simp [hA,he],?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact hP
        · exact hT b hb
    obtain ⟨t,hT,hOnly⟩ := hLift
    obtain ⟨U,hU⟩ := hHist.extend (fun p hp => ⟨p,hOnly p hp,rfl⟩)
    obtain ⟨b,hB,hBS⟩ := hHist.realize w seed rfl
    obtain ⟨z,hZ,_⟩ := hU.realize w b hBS
    rw [hB,hT] at hZ
    exact ⟨z,hZ.trans hSum⟩

end P13.Parikh
