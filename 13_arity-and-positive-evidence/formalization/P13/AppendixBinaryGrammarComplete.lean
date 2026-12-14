import P13.AppendixBinaryGrammar

namespace P13.AppendixBinary
open P11.FixedTyping P13.OriginalThickness

theorem parseC (m n j : ℕ) (hj : j≤m) :
    (grammar m n).Parse [.inr (.inr ⟨j,Nat.lt_succ_of_le hj⟩)] (List.replicate (2^j) false) := by
  induction j with
  | zero => exact parse_singleton (legal (.inr (.inr (.inr (.inr ()))))) (.letter .nil)
  | succ j ih =>
    let jj : Fin m := ⟨j,hj⟩
    have p := ih (Nat.le_of_succ_le hj)
    have hp := parse_singleton (legal (m:=m) (n:=n) (.inr (.inr (.inr (.inl jj))))) (p.append p)
    simpa only [←List.replicate_add,pow_succ,Nat.mul_two] using hp

theorem parseA (m n i : ℕ) (hi : i≤n) {w : List Bool} (h : Shapes (2^m) (2^i) w) :
    (grammar m n).Parse [.inr (.inl ⟨i,Nat.lt_succ_of_le hi⟩)] w := by
  induction i generalizing w with
  | zero =>
    obtain ⟨bs,he,hLen,hS⟩ := h
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have he' : bs=[] := (by simpa using hLen)
      subst bs
      have hb := hS b List.mem_cons_self
      have hB : b=w := by simpa using he
      subst w
      rcases hb with rfl|rfl
      · exact parse_singleton (legal (.inr (.inl ()))) (.letter .nil)
      · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
          parse_singleton (legal (.inr (.inr (.inl ())))) (parseC m n m le_rfl)
  | succ i ih =>
    rw [pow_succ,Nat.mul_two] at h
    obtain ⟨u,v,rfl,hu,hv⟩ := shapes_split h
    let j : Fin n := ⟨i,hi⟩
    exact parse_singleton (legal (.inl j))
      ((ih (Nat.le_of_succ_le hi) hu).append (ih (Nat.le_of_succ_le hi) hv))

theorem grammar_exact (m n : ℕ) : (grammar m n).lang=language (2^m) (2^n) := by
  ext w
  constructor
  · rintro ⟨X,hX,z,hZ,rfl⟩
    have he : X=.inl (last n) := Finset.mem_singleton.mp hX
    subst X
    exact singleton_meaning hZ
  · intro hw
    exact ⟨.inl (last n),Finset.mem_singleton_self _,w.toList,
      parseA m n n le_rfl hw,FreeMonoid.ofList_toList _⟩

theorem parse_short (m n i : ℕ) (hi : i≤n) :
    (grammar m n).Parse [.inr (.inl ⟨i,Nat.lt_succ_of_le hi⟩)] (List.replicate (2^i) true) := by
  induction i with
  | zero => exact parse_singleton (legal (.inr (.inl ()))) (.letter .nil)
  | succ i ih =>
    let j : Fin n := ⟨i,hi⟩
    have hp := ih (Nat.le_of_succ_le hi)
    simpa only [←List.replicate_add,pow_succ,Nat.mul_two] using
      parse_singleton (legal (m:=m) (.inl j)) (hp.append hp)

theorem all_productive (m n : ℕ) : Productive (grammar m n) := by
  rintro (i|j)
  · exact ⟨_,parse_short m n i.val (Nat.le_of_lt_succ i.isLt)⟩
  · exact ⟨_,parseC m n j.val (Nat.le_of_lt_succ j.isLt)⟩

end P13.AppendixBinary
