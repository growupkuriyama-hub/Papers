import P13.ParikhBinaryFrames

/-! Cut an innermost repeated-label frame. Its side trees are
simple and its height is bounded solely by the nonterminal set. -/
namespace P13.Parikh
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

variable {N A W : Type*} {G : NullableBinaryCFG N A} [DecidableEq N]

def Simple : ∀ {X}, G.Parse X→Prop
  | _, .empty _ | _, .leaf _ => True
  | X, .unit _ p => X∉support p ∧ Simple p
  | X, .fork _ p q => X∉support p ∧ X∉support q ∧ Simple p ∧ Simple q

theorem simple_height {X} (p : G.Parse X) (h : Simple p) : height p≤(support p).card := by
  induction p with
  | empty _ => simp [height,support]
  | leaf _ => simp [height,support]
  | unit _ p ih =>
    obtain ⟨hx,hP⟩ := h
    simp only [height,support,Finset.card_insert_of_not_mem hx]
    exact Nat.add_le_add_right (ih hP) 1
  | fork _ p q ihp ihq =>
    obtain ⟨hl,hr,hP,hQ⟩ := h
    have hn := (Finset.mem_union.not.mpr (not_or.mpr ⟨hl,hr⟩))
    simp only [height,support,Finset.card_insert_of_not_mem hn]
    exact Nat.add_le_add_right
      (max_le ((ihp hP).trans (Finset.card_le_card Finset.subset_union_left))
        ((ihq hQ).trans (Finset.card_le_card Finset.subset_union_right))) 1

theorem locate {X Y} (p : G.Parse X) (h : Y∈support p) :
    ∃ c : Frame G Y X, ∃ t : G.Parse Y, c.fill t=p := by
  induction p with
  | empty r =>
    have he := Finset.mem_singleton.mp h
    subst Y
    exact ⟨.hole,.empty r,rfl⟩
  | leaf r =>
    have he := Finset.mem_singleton.mp h
    subst Y
    exact ⟨.hole,.leaf r,rfl⟩
  | unit r p ih =>
    rcases Finset.mem_insert.mp h with h|h
    · subst Y
      exact ⟨.hole,.unit r p,rfl⟩
    · obtain ⟨c,t,he⟩ := ih h
      exact ⟨.unit r c,t,congrArg (Parse.unit r) he⟩
  | fork r p q ihp ihq =>
    rcases Finset.mem_insert.mp h with h|h
    · subst Y
      exact ⟨.hole,.fork r p q,rfl⟩
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨c,t,he⟩ := ihp h
        exact ⟨.left r c q,t,congrArg (fun u => Parse.fork r u q) he⟩
      · obtain ⟨c,t,he⟩ := ihq h
        exact ⟨.right r p c,t,congrArg (Parse.fork r p) he⟩

variable [Fintype N] [AddCommMonoid W] (w : A→W)

def Cuts {X} (old : G.Parse X) (Y : N) (c : Frame G Y Y) (new : G.Parse X) : Prop :=
  c.frameHeight≤Fintype.card N+1 ∧ nodes new<nodes old ∧ Y∈support new ∧
    mass w old=mass w new+c.frameMass w ∧ support old = support new∪c.frameSupport

theorem pruned_root {X : N} (c : Frame G X X) (t : G.Parse X)
    (hH : height (c.fill t)≤Fintype.card N+1) (hN : 0<c.frameNodes) :
    Cuts w (c.fill t) X c t := by
  refine ⟨(c.height_fill_le t).trans hH,?_,head_in_support t,?_,?_⟩
  · rw [c.nodes_fill]
    omega
  · rw [c.mass_fill,add_comm]
  · rw [c.support_fill,Finset.union_comm]

theorem small_cut {X} (p : G.Parse X) (h : ¬Simple p) :
    ∃ Y, ∃ c : Frame G Y Y, ∃ t : G.Parse X, Cuts w p Y c t := by
  classical
  have bounded {Z} (q : G.Parse Z) (hS : Simple q) : height q≤Fintype.card N :=
    (simple_height q hS).trans (Finset.card_le_univ _)
  induction p with
  | empty r => exact (h trivial).elim
  | leaf r => exact (h trivial).elim
  | @unit X Y r p ih =>
    by_cases hs : Simple p
    · have hx : X∈support p := by
        by_contra hx
        exact h ⟨hx,hs⟩
      obtain ⟨c,t,he⟩ := locate p hx
      have hP : height (.unit r p)≤Fintype.card N+1 := Nat.add_le_add_right (bounded p hs) 1
      have h' := pruned_root w (.unit r c) t (by simpa only [Frame.fill,he] using hP) (by
        simp [Frame.frameNodes])
      exact ⟨X,.unit r c,t,by simpa only [Frame.fill,he] using h'⟩
    · obtain ⟨Z,c,t,hH,hN,hOcc,hWt,hSup⟩ := ih hs
      exact ⟨Z,c,.unit r t,hH,Nat.add_lt_add_right hN 1,
        Finset.mem_insert_of_mem hOcc,hWt,by simp [support,hSup,Finset.insert_union]⟩
  | @fork X Y Z r p q ihp ihq =>
    by_cases hp : Simple p
    · by_cases hq : Simple q
      · have hP : height (.fork r p q)≤Fintype.card N+1 :=
          Nat.add_le_add_right (max_le (bounded p hp) (bounded q hq)) 1
        by_cases hL : X∈support p
        · obtain ⟨c,t,he⟩ := locate p hL
          have h' := pruned_root w (.left r c q) t (by simpa only [Frame.fill,he] using hP)
            (by simp [Frame.frameNodes])
          exact ⟨X,.left r c q,t,by simpa only [Frame.fill,he] using h'⟩
        · have hR : X∈support q := by
            by_contra hR
            exact h ⟨hL,hR,hp,hq⟩
          obtain ⟨c,t,he⟩ := locate q hR
          have h' := pruned_root w (.right r p c) t (by simpa only [Frame.fill,he] using hP)
            (by simp [Frame.frameNodes])
          exact ⟨X,.right r p c,t,by simpa only [Frame.fill,he] using h'⟩
      · obtain ⟨H,c,t,hH,hN,hOcc,hWt,hSup⟩ := ihq hq
        refine ⟨H,c,.fork r p t,hH,?_,?_,?_,?_⟩
        · change nodes p+nodes t+1<nodes p+nodes q+1
          omega
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hOcc)
        · rw [mass_fork,mass_fork,hWt,add_assoc]
        · simp [support,hSup,Finset.insert_union,Finset.union_assoc]
    · obtain ⟨H,c,t,hH,hN,hOcc,hWt,hSup⟩ := ihp hp
      refine ⟨H,c,.fork r t q,hH,?_,?_,?_,?_⟩
      · change nodes t+nodes q+1<nodes p+nodes q+1
        omega
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hOcc)
      · rw [mass_fork,mass_fork,hWt,add_right_comm]
      · simp [support,hSup,Finset.insert_union,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]

end P13.Parikh
