import P13.ParikhSmallCut

/-! Pump histories characterize the additive parse outputs.
An admissible history never loses an available nonterminal.
This statement does not yet replace histories by a finite
union of linear sets. -/
namespace P13.Parikh
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

variable {N A W : Type*} {G : NullableBinaryCFG N A} [DecidableEq N] [Fintype N]

structure Pump (G : NullableBinaryCFG N A) [Fintype N] where
  label : N
  frame : Frame G label label
  short : frame.frameHeight≤Fintype.card N+1

def Pump.labels (p : Pump G) : Finset N := p.frame.frameSupport

def Pump.weight [AddCommMonoid W] (p : Pump G) (w : A→W) : W := p.frame.frameMass w

variable [AddCommMonoid W] (w : A→W)

theorem insert_pump {X : N} (t : G.Parse X) (b : Pump G) (h : b.label∈support t) :
    ∃ u : G.Parse X, mass w u=mass w t+b.weight w ∧ support u=support t∪b.labels := by
  obtain ⟨c,p,he⟩ := locate t h
  subst t
  refine ⟨c.fill (b.frame.fill p),?_ ,?_⟩
  · rw [c.mass_fill,c.mass_fill,b.frame.mass_fill,Pump.weight]
    ac_rfl
  · rw [c.support_fill,c.support_fill,b.frame.support_fill,Pump.labels]
    ac_rfl

inductive History : Finset N → List (Pump G) → Finset N → Prop
  | nil (S : Finset N) : History S [] S
  | cons {S T : Finset N} {b : Pump G} {bs : List (Pump G)} :
      b.label∈S → History (S∪b.labels) bs T → History S (b::bs) T

theorem History.snoc {S T : Finset N} {l : List (Pump G)} (hist : History S l T)
    (b : Pump G) (h : b.label∈T) : History S (l++[b]) (T∪b.labels) := by
  induction hist with
  | nil => exact .cons h (.nil _)
  | cons hA hT ih => exact .cons hA (ih h)

theorem History.realize {X : N} {S T : Finset N} {l : List (Pump G)} (hist : History S l T)
    (t : G.Parse X) (hS : support t=S) :
    ∃ u : G.Parse X, mass w u=mass w t+(l.map (·.weight w)).sum ∧ support u=T := by
  induction hist generalizing t with
  | nil => exact ⟨t,by simp,hS⟩
  | @cons S T b bs hL hHist ih =>
    obtain ⟨u,hW,hU⟩ := insert_pump w t b (hS.symm ▸ hL)
    obtain ⟨v,hV,hLast⟩ := ih u (by rw [hU,hS])
    exact ⟨v,by simp [hV,hW,List.map_cons,List.sum_cons,add_assoc],hLast⟩

theorem decomposition {X : N} (t : G.Parse X) :
    ∃ seed : G.Parse X, Simple seed ∧
      ∃ l : List (Pump G), History (support seed) l (support t) ∧
        mass w t=mass w seed+(l.map (·.weight w)).sum := by
  classical
  generalize he : nodes t=m
  induction m using Nat.strong_induction_on generalizing t with
  | h m ih =>
    by_cases hs : Simple t
    · exact ⟨t,hs,[],History.nil _,by simp⟩
    · obtain ⟨Y,c,u,hH,hN,hOcc,hW,hSup⟩ := small_cut w t hs
      let b : Pump G := ⟨Y,c,hH⟩
      obtain ⟨seed,hSeed,l,hL,hSum⟩ := ih (nodes u) (hN.trans_le he.le) u rfl
      refine ⟨seed,hSeed,l++[b],?_,?_⟩
      · rw [hSup]
        exact hL.snoc b hOcc
      · rw [hW,hSum,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,add_assoc]
        rfl

theorem mass_history {X : N} (v : W) :
    (∃ p : G.Parse X,mass w p=v) ↔
      ∃ seed : G.Parse X, Simple seed ∧
        ∃ (l : List (Pump G)) (S : Finset N), History (support seed) l S ∧
          mass w seed+(l.map (·.weight w)).sum=v := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨seed,hSeed,l,hs,hM⟩ := decomposition w p
    exact ⟨seed,hSeed,l,support p,hs,hM.symm⟩
  · rintro ⟨seed,_,l,S,hist,hM⟩
    obtain ⟨u,hU,_⟩ := hist.realize w seed rfl
    exact ⟨u,hU.trans hM⟩

end P13.Parikh
