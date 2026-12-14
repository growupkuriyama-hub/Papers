import P13.AppendixRadixLayers
import P13.OriginalRuleUseTools

/-! Exact equality of the finite doubling grammar and the aligned
radix language. -/
namespace P13.AppendixRadix
open P11.FixedTyping P13.OriginalThickness

def denotes {D n : ℕ} : NT D n→List (Letter D)→Prop
  | .inl j,w => Layer (radix n) j.val w
  | .inr (i,j),w => Chunks (radix n) i.val (2^j.val) w

inductive Denotes {D n : ℕ} : List (Letter D⊕NT D n)→List (Letter D)→Prop
  | nil : Denotes [] []
  | letter {a ss w} : Denotes ss w→Denotes (Sum.inl a::ss) (a::w)
  | child {X ss u w} : denotes X u→Denotes ss w→Denotes (Sum.inr X::ss) (u++w)

theorem row_denotes {D n : ℕ} (t : Tag D n) {w : List (Letter D)} (h : Denotes (rule t).2 w) :
    denotes (rule t).1 w := by
  rcases t with (i|(i|(⟨i,j⟩|i)))
  · cases h with
    | letter h => cases h; exact atom_layer i
  · cases h with
    | child hL h =>
      cases h
      change Chunks (radix n) i.val 1 _
      rw [List.append_nil,chunks_single]
      exact hL
  · cases h with
    | child hL h =>
      cases h with
      | child hR h =>
        cases h
        change Chunks (radix n) i.val (2^(j.val+1)) _
        rw [pow_succ,Nat.mul_two,List.append_nil]
        exact chunks_append hL hR
  · cases h with
    | child hL h =>
      cases h with
      | child hR h =>
        cases h
        change Layer (radix n) (i.val+1) _
        rw [List.append_nil]
        apply chunks_give_next (positive_radix n)
        have hE : radix n = 2^n+2^n := by simp [radix,pow_succ,Nat.mul_two]
        have hc : Chunks (radix n) i.val (2^n+2^n) _ := chunks_append hL hR
        exact hE.symm ▸ hc

theorem parse_denotes {D n : ℕ} {ss w} (p : (grammar D n).Parse ss w) : Denotes ss w := by
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter ih
  | @step X rhs ss u v h _ _ ihL ihR =>
    obtain ⟨t,he⟩ := rule_cases h
    have hX : (rule t).1=X := congrArg Prod.fst he
    have hR : (rule t).2=rhs := congrArg Prod.snd he
    exact .child (hX ▸ row_denotes t (hR.symm ▸ ihL)) ihR

theorem denotes_singleton {D n : ℕ} {X : NT D n} {w : List (Letter D)}
    (h : (grammar D n).Parse [.inr X] w) : denotes X w := by
  have hD := parse_denotes h
  cases hD with
  | child hx hr => cases hr; simpa using hx

theorem parse_stage {D n : ℕ} (i : Fin (D+1))
    (base : ∀ u,Layer (radix n) i.val u → (grammar D n).Parse [.inr (.inl i.castSucc)] u)
    (j : ℕ) (hj : j≤n) {w : List (Letter D)} (h : Chunks (radix n) i.val (2^j) w) :
    (grammar D n).Parse [.inr (.inr (i,⟨j,Nat.lt_succ_of_le hj⟩))] w := by
  induction j generalizing w with
  | zero => exact parse_singleton (legal (.inr (.inl i))) (base w (chunks_single.mp h))
  | succ j ih =>
    rw [pow_succ,Nat.mul_two] at h
    obtain ⟨u,v,rfl,hu,hv⟩ := chunks_split h
    let q : Fin n := ⟨j,hj⟩
    exact parse_singleton (legal (.inr (.inr (.inl (i,q)))))
      ((ih (Nat.le_of_succ_le hj) hu).append (ih (Nat.le_of_succ_le hj) hv))

theorem parse_base {D n : ℕ} (i : ℕ) (hi : i≤D+1) {w : List (Letter D)}
    (h : Layer (radix n) i w) : (grammar D n).Parse [.inr (.inl ⟨i,Nat.lt_succ_of_le hi⟩)] w := by
  induction i generalizing w with
  | zero =>
    have he := base_layer (positive_radix n) h
    subst w
    exact parse_singleton (legal (.inl 0)) (.letter .nil)
  | succ i ih =>
    rcases next_gives_chunks (positive_radix n) h with hAtom|hChunks
    · obtain ⟨a,ha,rfl⟩ := hAtom
      have he : a.castSucc=(⟨i+1,Nat.lt_succ_of_le hi⟩ : Fin (D+2)) := Fin.ext ha
      rw [←he]
      exact parse_singleton (legal (.inl a)) (.letter .nil)
    · have hE : radix n = 2^n+2^n := by simp [radix,pow_succ,Nat.mul_two]
      have hs : Chunks (radix n) i (2^n+2^n) w := hE ▸ hChunks
      obtain ⟨u,v,rfl,hu,hv⟩ := chunks_split hs
      let j : Fin (D+1) := ⟨i,hi⟩
      have hPrev : ∀ x,Layer (radix n) j.val x → (grammar D n).Parse [.inr (.inl j.castSucc)] x :=
        fun _ hx => ih (Nat.le_of_succ_le hi) hx
      exact parse_singleton (legal (.inr (.inr (.inr j))))
        ((parse_stage j hPrev n le_rfl hu).append (parse_stage j hPrev n le_rfl hv))

theorem grammar_exact (D n : ℕ) : (grammar D n).lang=language D (radix n) := by
  ext w
  constructor
  · rintro ⟨X,hX,z,hZ,rfl⟩
    have he : X=.inl (last (D+1)) := Finset.mem_singleton.mp hX
    subst X
    obtain ⟨hL,hW⟩ := denotes_singleton hZ
    exact ⟨hW,hL⟩
  · intro h
    exact ⟨_,Finset.mem_singleton_self _,w.toList,
      parse_base (D+1) le_rfl ⟨h.2,h.1⟩,FreeMonoid.ofList_toList _⟩

end P13.AppendixRadix
