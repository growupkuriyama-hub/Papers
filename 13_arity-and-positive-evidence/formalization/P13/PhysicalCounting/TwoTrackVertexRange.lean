import P13.PhysicalTableRead.TwoTrackDriverFirstExit
import P13.PhysicalCounting.TwoTrackDeterministicCall

/-! Copy then subtract, with two distinct exit nodes. The candidate and
the vertex count both survive the inspection. A borrow means that the
candidate is strictly smaller than the vertex count; equality fails. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def vertexStop (p : Fin 4) : Bool := decide (2≤p.val)
def vertexResult (ok : Bool) : Fin 4 := if ok then 2 else 3

def vertexDriver {C : ℕ} (sizeCol candidate scratch : Fin C) : Driver C 4 1 where
  entry := 0
  cmd p := if p=0 then ⟨.copy,candidate,scratch,false⟩ else ⟨.subtract,sizeCol,scratch,false⟩
  branch p flag _ _ := .next (if p=0 then 1 else vertexResult flag) .stay

def vertexFlag {C : ℕ} (p : Fin (4*size C)) : Bool :=
  ((finProdFinEquiv (m:=4) (n:=size C)).symm p).1==2

def vertexRows {C : ℕ} (sizeCol candidate scratch : Fin C) (ws : List (Row C)) : List (Row C) :=
  (evaluate .subtract sizeCol scratch false (evaluate .copy candidate scratch false ws).2).2

@[simp] theorem vertexRows_length {C : ℕ} (sizeCol candidate scratch : Fin C) (ws : List (Row C)) :
    (vertexRows sizeCol candidate scratch ws).length=ws.length := by simp [vertexRows]

theorem vertexRows_other {C : ℕ} (sizeCol candidate scratch col : Fin C) (h : col≠scratch)
    (ws : List (Row C)) : column col (vertexRows sizeCol candidate scratch ws)=column col ws := by
  rw [vertexRows,other_column .subtract sizeCol scratch col false _ h,
    other_column .copy candidate scratch col false _ h]

theorem vertex_borrow_iff {C : ℕ} (sizeCol candidate scratch : Fin C) (hne : sizeCol≠scratch)
    (ws : List (Row C)) :
    (evaluate .subtract sizeCol scratch false (evaluate .copy candidate scratch false ws).2).1=true ↔
      value (column candidate ws)<value (column sizeCol ws) := by
  rw [eval_flag,Register.subtract_borrow_iff,left_pair,right_pair,copy_destination,
    other_column .copy candidate scratch sizeCol false ws hne]
  simp [Register.bit]

theorem vertex_range_first_exit {C n : ℕ} (sizeCol candidate scratch : Fin C) (hne : sizeCol≠scratch)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    let D := vertexDriver sizeCol candidate scratch
    let ok := decide (value (column candidate ws)<value (column sizeCol ws))
    ∃ as u, as.length≤2*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) input (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) input (nodeExit vertexStop) (driveStart D 0 i (b+1) t) as
        (driveStart D (vertexResult ok) i (b+1) u) ∧
      Rows u (b+1) (vertexRows sizeCol candidate scratch ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let D := vertexDriver sizeCol candidate scratch
  let ws' := (evaluate .copy candidate scratch false ws).2
  let f := (evaluate .subtract sizeCol scratch false ws').1
  let ok := decide (value (column candidate ws)<value (column sizeCol ws))
  have hflag : f=ok := by
    have hh := vertex_borrow_iff sizeCol candidate scratch hne ws
    cases hf : f <;> by_cases he : value (column candidate ws)<value (column sizeCol ws)
    · exact False.elim (Bool.false_ne_true (hf.symm.trans (hh.mpr he)))
    · simp [ok,he]
    · simp [ok,he]
    · exact False.elim (he (hh.mp hf))
  have h₀ : nextLive D input ⟨0,i,ws⟩ 0=some ⟨1,i,ws'⟩ := by
    simp [nextLive,D,vertexDriver,Command.effect,ws',move]
  have h₁ : nextLive D input ⟨1,i,ws'⟩ 0=some ⟨vertexResult ok,i,vertexRows sizeCol candidate scratch ws⟩ := by
    have hne' : (1 : Fin 4)≠0 := by decide
    simp [nextLive,D,vertexDriver,Command.effect,vertexRows,hne',ws',move,show
      (evaluate .subtract sizeCol scratch false (evaluate .copy candidate scratch false ws).2).1=ok from hflag]
  have h : Until D input vertexStop ⟨0,i,ws⟩ [0,0]
      ⟨vertexResult ok,i,vertexRows sizeCol candidate scratch ws⟩ :=
    .more (by change vertexStop 0=false; decide) h₀ (.more (by change vertexStop 1=false; decide) h₁
      (.done (by change vertexStop (vertexResult ok)=true; cases ok <;> decide)))
  obtain ⟨as,u,ha,hs,he,hu,ho⟩ := h.replay b t hl hw hm
  exact ⟨as,u,ha,hs,he,hu,ho⟩

/-- Exact result-to-continuation interface at the physical binary
level. Neither failed range checks nor spurious choices can enter
the success continuation. -/
theorem compiled_vertex_range_call_iff {C q n k : ℕ} (sizeCol candidate scratch : Fin C)
    (hne : sizeCol≠scratch) (N : Source q 2) (onResult : Bool → Fin q)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) :
    let D := vertexDriver sizeCol candidate scratch
    let L := compile (link (singleChoice (drive D) 2) N (nodeExit vertexStop) (onResult ∘ vertexFlag))
    let p := encode (mapConfig leftPC (driveStart D 0 i (b+1) t))
    let ok := decide (value (column candidate ws)<value (column sizeCol ws))
    ∃ u, Rows u (b+1) (vertexRows sizeCol candidate scratch ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) ∧
      ((∃ w, Within L input (2*k+1) p w ∧ read (unboundedStep L input) p w=none) ↔
        ∃ v, BoundedTrace N input k (some (some (onResult ok,i,b+1,u))) v ∧
          read (step N input) (some (some (onResult ok,i,b+1,u))) v=none) := by
  obtain ⟨as,u,_,hs,h,hu,ho⟩ := vertex_range_first_exit sizeCol candidate scratch hne
    input i b t ws hl hw hm
  refine ⟨u,hu,ho,?_⟩
  have hf (ok : Bool) :
      vertexFlag (drivePC (C:=C) (vertexResult ok)
        ((codec C).symm (ready ((vertexDriver sizeCol candidate scratch).cmd (vertexResult ok)).src false)))=ok := by
    cases ok <;> simp [vertexFlag,drivePC,vertexResult]
  have he := compiled_deterministic_call_iff (drive (vertexDriver sizeCol candidate scratch)) N
    (nodeExit vertexStop) (onResult ∘ vertexFlag) input 0 h (hs.mono hk)
  simpa only [resumeConfig,driveStart,mapConfig,active,Function.comp_apply,
    show ∀ p, ((vertexDriver sizeCol candidate scratch).cmd p).flag=false by
      intro p; by_cases hp : p=0 <;> simp [vertexDriver,hp],hf] using he

end P11.Complexity.WorkTape.TwoTrack.Wide
